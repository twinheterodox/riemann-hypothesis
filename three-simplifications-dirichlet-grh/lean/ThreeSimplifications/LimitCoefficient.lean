module

public import ThreeSimplifications.DiscardedExact

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology

theorem limiting_coefficient {I : Type*} {l : Filter I} {x ρ L : I → ℝ} {o : ℝ}
    (ho : 1 ≤ o) (hx : Tendsto x l atTop) (hr : Tendsto ρ l (𝓝 0))
    (h₀ : ∀ᶠ i in l, 0 ≤ L i)
    (hL : ∀ᶠ i in l, L i ≤ o * ρ i + 1 / (x i - 1)) :
    Tendsto (fun i ↦ 3 + 3 * (o - 1) * min 1 (1 / (3 * o + 1) + L i)) l
      (𝓝 (12 * o / (3 * o + 1))) ∧ 12 * o / (3 * o + 1) < 4 := by
  have h₁ : Tendsto (fun i ↦ 1 / (x i - 1)) l (𝓝 0) := by
    simp only [one_div]
    have h : Tendsto (fun i ↦ x i - 1) l atTop := by
      refine tendsto_atTop.mpr fun b ↦ ?_
      filter_upwards [hx.eventually (eventually_ge_atTop (b + 1))] with i hi
      exact le_sub_iff_add_le.mpr hi
    exact tendsto_inv_atTop_zero.comp h
  have h₂ : Tendsto L l (𝓝 0) := by
    apply squeeze_zero' h₀ hL
    simpa using (hr.const_mul o).add h₁
  have hd : 0 < 3 * o + 1 := by linarith
  have hc : 1 / (3 * o + 1) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).min
    (h₂.const_add (1 / (3 * o + 1)))).const_mul (3 * (o - 1))
  have ht' := ht.const_add 3
  rw [add_zero, min_eq_right hc, show 3 + 3 * (o - 1) * (1 / (3 * o + 1)) =
    12 * o / (3 * o + 1) by field_simp; ring] at ht'
  exact ⟨ht', (div_lt_iff₀ hd).mpr (by linarith)⟩

end ThreeSimplifications
