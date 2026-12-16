module

public import ThreeSimplifications.Slopes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace ThreeSimplifications

theorem loss_mono {U H V B : ℝ} (hu : 0 ≤ U) (hh : 0 ≤ H) (hv : U ≤ V) (hb : H ≤ B) :
    loss U H ≤ loss V B := by
  unfold loss
  have hv' := hu.trans hv
  have hb' := hh.trans hb
  by_cases he : U + H = 0
  · rw [he, div_zero]
    positivity
  have hp : 0 < U + H := lt_of_le_of_ne (add_nonneg hu hh) (Ne.symm he)
  have hp' : 0 < V + B := hp.trans_le (add_le_add hv hb)
  rw [div_le_div_iff₀ hp hp']
  linarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hh hb'),
    mul_le_mul_of_nonneg_left hb (mul_nonneg hu hv')]

theorem loss_allowance {U H V B b d D : ℝ} (hu : 0 ≤ U) (hh : 0 ≤ H)
    (hv : U ≤ V) (hb : H ≤ B) (hp : 0 < b) (hd : d ≤ D) (hd' : D < 1) :
    4 * loss U H / (1 - d) ≤ 4 * V / (1 - D) ∧
    4 * loss U H / (1 - d) ≤ 4 * (V + b) * Real.log (1 + B / b) / (1 - D) := by
  have hv' := hu.trans hv
  have hb' := hh.trans hb
  have h₀ : 0 ≤ loss V B := by unfold loss; positivity
  have h₁ : loss V B ≤ V := by
    unfold loss
    by_cases he : V + B = 0
    · rwa [he, div_zero]
    rw [div_le_iff₀ (lt_of_le_of_ne (add_nonneg hv' hb') (Ne.symm he))]
    nlinarith
  have h₂ : loss V B ≤ (V + b) * (B / (b + B)) := by
    unfold loss
    by_cases he : V + B = 0
    · rw [he, div_zero]
      positivity
    rw [← mul_div_assoc, div_le_div_iff₀ (lt_of_le_of_ne (add_nonneg hv' hb') (Ne.symm he))
      (by positivity)]
    linarith [show 0 ≤ V ^ 2 * B by positivity, show 0 ≤ b * B ^ 2 by positivity]
  have h₃ : B / (b + B) ≤ Real.log (1 + B / b) := by
    have he : B / (b + B) = 1 - (1 + B / b)⁻¹ := by field_simp; ring
    rw [he]
    exact Real.one_sub_inv_le_log_of_pos (by positivity)
  have h₄ : 4 * loss U H / (1 - d) ≤ 4 * loss V B / (1 - D) := by
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left (loss_mono hu hh hv hb) (by norm_num)
  constructor
  · exact h₄.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
  apply h₄.trans
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ V + b by positivity)]

end ThreeSimplifications
