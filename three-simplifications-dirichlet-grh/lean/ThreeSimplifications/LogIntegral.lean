module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace ThreeSimplifications

open Filter Topology MeasureTheory Set Asymptotics

private def unitTail : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun _ ↦ 1)

private theorem unit_mellin {z : ℂ} (hz : z.re < 0) : mellin unitTail z = -z⁻¹ := by
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • unitTail x) =
      (Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) := by
    funext x
    by_cases hx : 1 < x <;> simp [unitTail, hx]
  have h : (z - 1).re < -1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  rw [mellin, he, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), integral_Ioi_cpow_of_lt h zero_lt_one]
  simp [neg_div]

theorem log_integral {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * Real.log x) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (z - 1) * Real.log x) = 1 / z ^ 2 := by
  have hl : LocallyIntegrableOn unitTail (Ioi 0) :=
    ((locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ioi).locallyIntegrableOn _
  have ht : unitTail =O[atTop] (fun x : ℝ ↦ x ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp [unitTail, hx]
  have hb : unitTail =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-(z.re - 1))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with x hx
    simp [unitTail, not_lt.mpr (mem_Iio.mp hx).le]
  obtain ⟨hi, hd⟩ := mellin_hasDerivAt_of_isBigO_rpow hl ht hz hb (by linarith)
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hder : HasDerivAt (mellin unitTail) (1 / z ^ 2) z := by
    have h : HasDerivAt (fun w : ℂ ↦ -w⁻¹) (1 / z ^ 2) z := by
      simpa only [neg_div, neg_neg, Pi.neg_def, Pi.inv_def] using! ((hasDerivAt_id' z).inv hn).neg
    exact h.congr_of_eventuallyEq ((Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds hz)).mono fun _ hlt ↦ unit_mellin hlt)
  have hv := hd.unique hder
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • (Real.log x • unitTail x)) =
      (Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * Real.log x) := by
    ext1 x
    by_cases hx : 1 < x <;> simp [unitTail, hx, Complex.real_smul]
  rw [MellinConvergent, he, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)] at hi
  rw [mellin, he, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)] at hv
  exact ⟨hi, hv⟩

end ThreeSimplifications
