module

public import ThreeSimplifications.Retained
public import ThreeSimplifications.DiscardedExact

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

open Classical in
/-- The exact retained bound in terms of the actual grouped L1 discrepancy. -/
theorem retained_cosets (z : Inputs D H ι T S R m v w x b h θ p E)
    (A : Finset (AddChar Γ ℂ)) (q : Γ → Q) (ω : AddChar Γ ℂ → AddChar Q ℂ)
    (ha : A ⊆ univ.filter (fixed H)) (hi : ∀ χ ∈ A, χ ι = 1)
    (hf : ∀ χ ∈ A, ∀ t ∈ T, χ t = ω χ (q t)) :
    let B := A.filter (fun χ ↦ ω χ ≠ 0)
    let κ := fun χ ↦ idealWeight (ω χ)
    let η := ∑ a, |assigned T q v a - idealMass a|
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2 * (S.card:ℝ) / R.card
    let o := (R.card:ℝ) / (2 * Fintype.card H)
    (∑ χ ∈ A, κ χ * (G D χ x).re) ≤
      2 * E / (T.card * m * V * δ) + 4 * o * p * (h + b / x) * psi D x / V + x * Real.log (1 + 1 / x) +
        4 * ((R.card:ℝ) - S.card) * x * θ / δ +
      (∑ χ ∈ univ.filter (fixed H) \ A, ‖share T v χ‖ * ‖G D χ x‖) +
      η * ∑ χ ∈ B, ‖G D χ x‖ := by
  classical
  intro B κ η
  apply retained_actual z A B κ η ha hi (filter_subset _ _)
  · intro χ hχ
    rw [← assigned_transform T q v χ _ (hf χ (mem_filter.mp hχ).1)]
    unfold κ
    rw [← ideal_transform]
    exact fourier_error _ _ _
  intro χ hχ
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hχ
  have h₀ : ω χ = 0 := by
    by_contra he
    exact h₂ (mem_filter.mpr ⟨h₁, he⟩)
  have htr (t : Γ) (ht : t ∈ T) : χ t = 1 := by rw [hf χ h₁ t ht, h₀]; simp
  have hv : (↑(∑ i ∈ T, v i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_pos (fun i hi ↦ z.vpos hi) z.ht).ne'
  unfold share κ idealWeight
  rw [h₀, ite_eq_left rfl, Complex.ofReal_one]
  apply (div_eq_iff hv).mpr
  rw [one_mul, Complex.ofReal_sum]
  exact sum_congr rfl fun i hi ↦ by rw [htr i hi, one_mul]

end ThreeSimplifications
