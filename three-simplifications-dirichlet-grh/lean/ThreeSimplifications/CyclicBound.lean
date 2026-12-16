module

public import ThreeSimplifications.CyclicHost

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter DirichletCharacter

variable {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n)

open Classical in
/-- A single threshold works for every host at the given level. The
discarded bound is absorbed at exponent C + 3, which also gives C + 4. -/
theorem cyclic_bound {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (Dₕ : ℝ) :
    ∀ᶠ x : ℝ in atTop, CyclicHost ψ C ε Dₕ x →
      realFamilySum (powerLevel ψ) (powerCharacter ψ) (powerWeight ψ) 1 x ≤
        x ^ (1 / 2 + (C + 3) * ε) := by
  let L₀ := max 1 (max Dₕ (4 * (orderOf ψ : ℝ)))
  let L := familyBudget (powerLevel ψ) (powerCharacter ψ) 1 L₀
  have hl : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hw : powerWeight ψ 1 = 1 := by simp [powerWeight]
  have hp := tendsto_rpow_atTop (by linarith : 0 < 3 / 8 * ε)
  filter_upwards [eventually_ge_atTop 1, hp.eventually
    (eventually_ge_atTop (33 + 6 * L ^ 2 * (L + 1) + (L + 2) * L + L))] with x hx hlarge h
  have hi := source_host_at _ _ _ _ hw (cyclic_host_reduction ψ h)
  have hx' := zero_lt_one.trans_le hx
  apply (at_host hc he hl hi).trans
  apply (mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hx'.le _)).trans
  rw [← Real.rpow_add hx', show 3 / 8 * ε + (1 / 2 + (C + 21 / 8) * ε) =
    1 / 2 + (C + 3) * ε by ring]

end ThreeSimplifications
