module

public import ThreeSimplifications.Mellin
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open MeasureTheory Set Filter

/-- The backwards average stays supported above one. -/
def dyadic (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v : ℝ in Ioi 1, (Ioc v (((2 : ℕ) : ℝ) * v)).indicator (fun _ ↦ g v / v) x

def dyadicFactor (s : ℂ) : ℂ := (1 - ((2 : ℕ) : ℂ) ^ (-s)) / s

def dyadicKernel (g : ℝ → ℝ) (s : ℂ) (x v : ℝ) : ℂ :=
  (Ioc v (((2 : ℕ) : ℝ) * v)).indicator (fun t ↦ (t : ℂ) ^ (-s - 1) * ↑(g v / v)) x

theorem dyadic_inner (g : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    (∫ v : ℝ in Ioi 1, dyadicKernel g s x v) = (x : ℂ) ^ (-s - 1) * dyadic g x := by
  unfold dyadic
  rw [← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  by_cases h : x ∈ Ioc v (2 * v) <;> simp [dyadicKernel, h]

theorem dyadic_outer (g : ℝ → ℝ) {s : ℂ} (hs : 0 < s.re) {v : ℝ} (hv : 1 < v) :
    (∫ x : ℝ in Ioi 1, dyadicKernel g s x v) =
      dyadicFactor s * ((v : ℂ) ^ (-s - 1) * ↑(g v)) := by
  have hv₀ := zero_lt_one.trans hv
  have hv₂ : v ≤ 2 * v := by linarith
  have hsub : Ioc v (2 * v) ⊆ Ioi (1 : ℝ) := fun _ h ↦ hv.trans h.1
  have he : -s - 1 ≠ -1 := by
    intro h
    have ht := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re] at ht
    linarith
  have hn : (0 : ℝ) ∉ uIcc v (2 * v) := by
    rw [uIcc_of_le hv₂]
    exact fun h ↦ hv₀.not_ge h.1
  unfold dyadicKernel dyadicFactor
  simp only [Nat.cast_ofNat]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub,
    integral_mul_const, ← intervalIntegral.integral_of_le hv₂, integral_cpow (.inr ⟨he, hn⟩),
    sub_add_cancel, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hv₀.le,
    Complex.ofReal_ofNat, Complex.ofReal_div, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hv₀.ne'),
    Complex.cpow_one]
  ring

theorem dyadic_norm (g : ℝ → ℝ) {s : ℂ} (hs : 0 < s.re) {v : ℝ} (hv : 1 < v) :
    (∫ x : ℝ in Ioi 1, ‖dyadicKernel g s x v‖) =
      ‖dyadicFactor s.re‖ * ‖(v : ℂ) ^ (-s - 1) * ↑(g v)‖ := by
  have hv₀ := zero_lt_one.trans hv
  have ht : Complex.ofReal (∫ x : ℝ in Ioi 1, ‖dyadicKernel g s x v‖) =
      ∫ x : ℝ in Ioi 1, dyadicKernel (fun y ↦ |g y|) (s.re : ℂ) x v := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx₀ := zero_lt_one.trans (mem_Ioi.mp hx)
    by_cases h : x ∈ Ioc v (2 * v)
    · simp only [dyadicKernel, Nat.cast_ofNat, indicator_of_mem h, norm_mul, Complex.ofReal_div, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀,
        Complex.norm_cpow_eq_rpow_re_of_pos hx₀, Complex.sub_re, Complex.neg_re, Complex.one_re,
        Complex.ofReal_mul, Complex.ofReal_cpow hx₀.le, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_neg]
    simp [dyadicKernel, h]
  rw [dyadic_outer _ (s := s.re) hs hv] at ht
  have h₀ : 0 ≤ ∫ x : ℝ in Ioi 1, ‖dyadicKernel g s x v‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have ht' := congrArg norm ht
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv₀,
    Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re, abs_abs] at ht' ⊢
  exact ht'

end ThreeSimplifications
