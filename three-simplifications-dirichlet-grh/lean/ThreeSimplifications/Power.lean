module

public import ThreeSimplifications.Mellin
public import ThreeSimplifications.Modulation

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open MeasureTheory Set

theorem mellin_congr {f g : ℝ → ℂ} {s v : ℂ} (hf : HasMellin f s v) (he : EqOn f g (Ioi 1)) :
    HasMellin g s v := by
  have h : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * f x)
      (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * g x) (Ioi 1) :=
    fun x hx ↦ congrArg ((x : ℂ) ^ (-s - 1) * ·) (he hx)
  exact ⟨(integrableOn_congr_fun h measurableSet_Ioi).mp hf.1,
    (setIntegral_congr_fun measurableSet_Ioi h).symm.trans hf.2⟩

theorem pole_mellin (z c : ℂ) {s : ℂ} (hs : z.re < s.re) :
    HasMellin (fun x : ℝ ↦ c * (x : ℂ) ^ z) s (poleTerm z c s) := by
  have he : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * (x : ℂ) ^ z)
      (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1 + z)) (Ioi 1) := by
    intro x hx
    exact (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
      (zero_lt_one.trans (mem_Ioi.mp hx)).ne')).symm
  have h : (-s - 1 + z).re < -1 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have ht : HasMellin (fun x : ℝ ↦ (x : ℂ) ^ z) s (1 / (s - z)) := by
    refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr
      (integrableOn_Ioi_cpow_of_lt h zero_lt_one), ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_cpow_of_lt h zero_lt_one]
    rw [Complex.ofReal_one, Complex.one_cpow, show -s - 1 + z + 1 = -(s - z) by ring,
      div_neg, neg_div, neg_neg]
  simpa only [poleTerm, ← mul_div_assoc, mul_one] using ht.scale c

theorem cosine_mellin (β u r : ℝ) {s : ℂ} (hs : β < s.re) :
    HasMellin (fun x : ℝ ↦ ↑(r * x ^ β * Real.cos (u * Real.log x))) s (pair β u r s) := by
  refine mellin_congr ((pole_mellin ⟨β, u⟩ (r / 2) hs).add
    (pole_mellin ⟨β, -u⟩ (r / 2) hs)) ?_
  intro x hx
  have hx₀ := zero_lt_one.trans (mem_Ioi.mp hx)
  have hn := Complex.ofReal_ne_zero.mpr hx₀.ne'
  dsimp only
  rw [Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I, Complex.ofReal_neg,
    Complex.cpow_add _ _ hn, Complex.cpow_add _ _ hn,
    Complex.cpow_def_of_ne_zero hn (↑u * Complex.I),
    Complex.cpow_def_of_ne_zero hn (-↑u * Complex.I), ← mul_assoc _ _ Complex.I, ← mul_assoc _ _ Complex.I,
    Complex.exp_mul_I, Complex.exp_mul_I, mul_neg, Complex.sin_neg, Complex.cos_neg,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hx₀.le,
    Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_log hx₀.le,
    mul_comm (u : ℂ) (Complex.log x)]
  ring

end ThreeSimplifications
