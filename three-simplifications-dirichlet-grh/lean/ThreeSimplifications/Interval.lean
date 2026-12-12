module

public import ThreeSimplifications.Host

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter

theorem intervals (g : ℝ → ℝ) (C ε : ℝ) (hc : 0 ≤ C) (he : 0 < ε)
    (har : Arithmetic g C ε) : Windows g (1/2+(C+3)*ε) 1 (3/2) := by
  obtain ⟨L,hl,h⟩ := har
  have hpow := tendsto_rpow_atTop (by linarith : 0 < 3/8*ε)
  obtain ⟨M,hm⟩ := eventually_atTop.1 (hpow.eventually
    (eventually_ge_atTop (33+6*L^2*(L+1)+(L+2)*L+L)))
  intro N
  obtain ⟨Y,hY,hy⟩ := h (max N (max M 1))
  obtain ⟨hN, hM⟩ := max_le_iff.mp hY
  refine ⟨Y,hN,fun x hx ↦ ?_⟩
  obtain ⟨hxM,hx1⟩ := max_le_iff.mp (hM.trans hx.1)
  have hx' : 0 < x := by linarith
  apply (at_host hc he hl (hy x hx)).trans
  apply (mul_le_mul_of_nonneg_right (hm x hxM) (Real.rpow_nonneg hx'.le _)).trans
  rw [one_mul,← Real.rpow_add hx',show 3/8*ε+(1/2+(C+21/8)*ε) = 1/2+(C+3)*ε by ring]

theorem from_hosts (A : Family) (g : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (har : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Arithmetic g C ε)
    (han : ∀ θ : ℝ, 1/2 < θ → θ < 1 → PoleData A g θ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ha : A q χ)
    (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) :
    DirichletCharacter.LFunction χ z ≠ 0 := by
  apply zero_free A g C hc _ han q χ ha z hz hz'
  obtain ⟨δ,hδ,h⟩ := har
  refine ⟨δ,hδ,fun ε he hd N ↦ ?_⟩
  obtain ⟨Y,hy,ht⟩ := intervals g C ε hc he (h ε he hd) (max N 1)
  obtain ⟨hN,h1⟩ := max_le_iff.mp hy
  exact ⟨Y,hN,fun x hx ↦ (ht x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (h1.trans hx.1) (by linarith)) zero_le_one)⟩

end ThreeSimplifications
