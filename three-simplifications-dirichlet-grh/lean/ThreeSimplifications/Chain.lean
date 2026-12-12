module

public import ThreeSimplifications.Criterion
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section
noncomputable section
namespace ThreeSimplifications

/-- A family of characters whose conductors may differ. -/
abbrev Family := ∀ q : ℕ, DirichletCharacter ℂ q → Prop

/-- Explicit analytic inputs for the fixed Dirichlet family. F is the regular
remainder after removing the real principal parts above θ. The final implication
is the zero-to-pole input, including coincident zeros. -/
def PoleData (A : Family) (g : ℝ → ℝ) (θ : ℝ) :=
  ∃ (F : ℂ → ℂ) (P : Finset ℝ) (r : ℝ → ℝ),
    (∀ β ∈ P, θ < β) ∧ (∀ β ∈ P, 0 < r β) ∧
    (∃ b : ℝ, ∀ z : ℂ, b < z.re → AnalyticAt ℂ F z) ∧
    (∀ y : ℝ, θ < y → AnalyticAt ℂ F y) ∧
    (∀ u : ℝ, 0 < u → SignChange θ (perturbed g P r θ 1 u) (shifted F P r θ 1 u)) ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), A q χ →
      ∀ z : ℂ, θ < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
        z.re ∈ P ∨ ¬AnalyticAt ℂ F z

theorem zero_free (A : Family) (g : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (har : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      Windows g (1/2+(C+4)*ε) 1 (3/2))
    (han : ∀ θ : ℝ, 1/2 < θ → θ < 1 → PoleData A g θ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ha : A q χ)
    (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) : DirichletCharacter.LFunction χ z ≠ 0 := by
  obtain ⟨δ,hδ,h⟩ := har
  have hC : 0 < C+4 := by linarith
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min hδ (div_pos (sub_pos.mpr hz) hC))
  obtain ⟨hd,ht⟩ := lt_min_iff.mp hε'
  let θ := 1/2+(C+4)*ε
  have hb : θ < z.re := by unfold θ;linarith [(lt_div_iff₀ hC).mp ht]
  have hθ : 1/2 < θ := lt_add_of_pos_right _ (mul_pos hC hε)
  obtain ⟨F,P,r,hp,hr,hb',hre,kp,hf⟩ := han θ hθ (hb.trans hz')
  obtain ⟨he,hu⟩ := upper_window g F P r θ 1 (3/2) (by norm_num) (h ε hε hd) hp hr hb' hre kp
  intro hzero
  rcases hf q χ ha z hb hz' hzero with hm|hn
  · simp [he] at hm
  exact hn (hu z hb)

end ThreeSimplifications
