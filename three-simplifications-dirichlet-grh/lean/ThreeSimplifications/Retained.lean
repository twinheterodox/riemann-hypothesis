module

public import ThreeSimplifications.Shares

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

open Classical in
/-- The error on the discarded characters keeps its actual Fourier coefficients.
Here η bounds the actual Fourier discrepancy on the nontrivial retained set. -/
theorem retained_actual (z : Inputs D H ι T S R m v w x b h θ p E)
    (A B : Finset (AddChar Γ ℂ)) (κ : AddChar Γ ℂ → ℝ) (η : ℝ)
    (ha : A ⊆ univ.filter (fixed H)) (hi : ∀ χ ∈ A, χ ι = 1)
    (hb : B ⊆ A) (he : ∀ χ ∈ B, ‖share T v χ - (κ χ : ℂ)‖ ≤ η)
    (ht : ∀ χ ∈ A \ B, share T v χ = (κ χ : ℂ)) :
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2 * (S.card:ℝ) / R.card
    let o := (R.card:ℝ) / (2 * Fintype.card H)
    (∑ χ ∈ A, κ χ * (G D χ x).re) ≤
      2 * E / (T.card * m * V * δ) + 4 * o * p * (h + b / x) * psi D x / V + x * Real.log (1 + 1 / x) +
        4 * ((R.card:ℝ) - S.card) * x * θ / δ +
      (∑ χ ∈ univ.filter (fixed H) \ A, ‖share T v χ‖ * ‖G D χ x‖) +
      η * ∑ χ ∈ B, ‖G D χ x‖ := by
  let C := univ.filter (fixed H)
  let f (χ : AddChar Γ ℂ) := (χ ι * share T v χ * G D χ x).re
  let a (χ : AddChar Γ ℂ) := κ χ * (G D χ x).re
  have hsum : average D H ι T v x = ∑ χ ∈ C, f χ := by
    unfold C average f
    rw [sum_filter,Complex.re_sum]
    exact sum_congr rfl fun χ _ ↦ by split <;> simp
  have htail : -(∑ χ ∈ C \ A, f χ) ≤
      ∑ χ ∈ C \ A, ‖share T v χ‖ * ‖G D χ x‖ := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro χ _
    simpa only [f,Complex.neg_re,norm_neg,norm_mul,AddChar.norm_apply,one_mul] using
      Complex.re_le_norm (-(χ ι * share T v χ * G D χ x))
  have hzero : (∑ χ ∈ A \ B, a χ) = ∑ χ ∈ A \ B, f χ := by
    refine sum_congr rfl fun χ hχ ↦ ?_
    simp [f,a,hi χ (mem_sdiff.mp hχ).1,ht χ hχ]
  have herr : (∑ χ ∈ B, a χ) - ∑ χ ∈ B, f χ ≤
      η * ∑ χ ∈ B, ‖G D χ x‖ := by
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun χ hχ ↦ ?_
    have he' : ‖(κ χ : ℂ) - share T v χ‖ ≤ η := by
      rw [norm_sub_rev]
      exact he χ hχ
    have h := Complex.re_le_norm (((κ χ:ℂ) - share T v χ)*G D χ x)
    rw [norm_mul] at h
    have hh := h.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
    simpa [a,f,hi χ (hb hχ),sub_mul] using hh
  have h := common_scale z
  rw [hsum] at h
  change (∑ χ ∈ A, a χ) ≤ _ + (∑ χ ∈ C \ A, ‖share T v χ‖ * ‖G D χ x‖) + _
  linarith only [hsum,h,herr,htail,hzero,sum_sdiff (f := f) ha,sum_sdiff (f := a) hb,sum_sdiff (f := f) hb]

open Classical in
/-- The error on the discarded characters keeps its actual Fourier coefficients.
The parameter η bounds the unweighted Fourier error on the nontrivial retained set. -/
theorem retained (z : Inputs D H ι T S R m v w x b h θ p E)
    (A B : Finset (AddChar Γ ℂ)) (κ : AddChar Γ ℂ → ℝ) (η : ℝ)
    (ha : A ⊆ univ.filter (fixed H)) (hi : ∀ χ ∈ A, χ ι = 1)
    (hb : B ⊆ A) (he : ∀ χ ∈ B, ‖uniformShare T χ - (κ χ : ℂ)‖ ≤ η)
    (ht : ∀ χ ∈ A \ B, share T v χ = (κ χ : ℂ)) :
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2 * (S.card:ℝ) / R.card
    let o := (R.card:ℝ) / (2 * Fintype.card H)
    (∑ χ ∈ A, κ χ * (G D χ x).re) ≤
      2 * E / (T.card * m * V * δ) + 4 * o * p * (h + b / x) * psi D x / V + x * Real.log (1 + 1 / x) +
        4 * ((R.card:ℝ) - S.card) * x * θ / δ +
      (∑ χ ∈ univ.filter (fixed H) \ A, ‖share T v χ‖ * ‖G D χ x‖) +
      (η + 1 / (x - 1)) * ∑ χ ∈ B, ‖G D χ x‖ := by
  apply retained_actual z A B κ (η + 1 / (x - 1)) ha hi hb _ ht
  intro χ hχ
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (uniformShare T χ) _).trans
    (add_le_add (share_error z.ht z.hx z.hb z.order χ) (he χ hχ))

end ThreeSimplifications
