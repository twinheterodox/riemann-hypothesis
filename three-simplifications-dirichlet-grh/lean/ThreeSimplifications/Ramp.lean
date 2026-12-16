module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open MeasureTheory Set

def ramp (n : ℕ) (x : ℝ) : ℂ := ↑(max (x / n - 1) 0 : ℝ)

def rampKernel (n : ℕ) (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s - 1) * ramp n x

theorem ramp_zero (s : ℂ) : rampKernel 0 s = 0 := by
  ext1 x
  simp [rampKernel, ramp]

theorem ramp_indicator (n : ℕ) (s : ℂ) (hn : 0 < n) :
    rampKernel n s = (Ioi (n : ℝ)).indicator
      (fun x : ℝ ↦ (x : ℂ) ^ (-s) / n - (x : ℂ) ^ (-s - 1)) := by
  ext1 x
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hx : (n : ℝ) < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx), rampKernel, ramp,
      max_eq_left (sub_nonneg.mpr ((one_le_div h).mpr hx.le))]
    push_cast
    have he : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      simpa only [sub_add_cancel, Complex.cpow_one] using Complex.cpow_add (-s - 1) 1
        (Complex.ofReal_ne_zero.mpr (h.trans hx).ne')
    rw [he]
    ring
  · rw [indicator_of_notMem (show x ∉ Ioi (n : ℝ) from hx), rampKernel, ramp,
      max_eq_right (sub_nonpos.mpr ((div_le_one h).mpr (le_of_not_gt hx)))]
    simp

theorem ramp_integrable (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (rampKernel n s) (Ioi 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [ramp_zero]; exact integrable_zero _ _ _
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le h
  rw [ramp_indicator n s hn, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_eq_left.mpr (Ioi_subset_Ioi h)]
  have hs₁ : (-s).re < -1 := by simpa using hs
  have hs₂ : (-s - 1).re < -1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  exact ((integrableOn_Ioi_cpow_of_lt hs₁ hp).div_const _).sub
    (integrableOn_Ioi_cpow_of_lt hs₂ hp)

/-- The Mellin integral of one truncated linear term. -/
theorem ramp_integral {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ioi 1, rampKernel n s x) = 1 / (n : ℂ) ^ s / (s * (s - 1)) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le h
  have hs₁ : (-s).re < -1 := by simpa using hs
  have hs₂ : (-s - 1).re < -1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₀ : s ≠ 0 := by rintro rfl; norm_num at hs
  have h₁ : s ≠ 1 := by rintro rfl; norm_num at hs
  have hd := sub_ne_zero.mpr h₁
  rw [ramp_indicator n s hn, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi h),
    integral_sub ((integrableOn_Ioi_cpow_of_lt hs₁ hp).div_const _)
      (integrableOn_Ioi_cpow_of_lt hs₂ hp), integral_div,
    integral_Ioi_cpow_of_lt hs₁ hp, integral_Ioi_cpow_of_lt hs₂ hp, sub_add_cancel]
  push_cast
  rw [Complex.cpow_add _ _ hn', Complex.cpow_one, Complex.cpow_neg, show -s + 1 = -(s - 1) by ring]
  have ht : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn')
  field_simp
  ring

end ThreeSimplifications
