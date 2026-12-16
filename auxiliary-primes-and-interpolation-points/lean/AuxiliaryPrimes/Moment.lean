module

public import AuxiliaryPrimes.Pairings
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset ComplexConjugate
variable {α ι : Type*} [Fintype α]

theorem expansion (T : Finset ι) (χ : α → ι → ℝ) (k : ℕ) (b : α → ℂ) :
    ∃ c : Fin (2 * k) → α → ℂ, (∀ i a, ‖c i a‖ = ‖b a‖) ∧
      ((∑ t ∈ T, ‖∑ a, b a * (χ a t : ℂ)‖ ^ (2 * k) : ℝ) : ℂ) =
        ∑ f : Fin (2 * k) → α, (∏ i, c i (f i)) *
          ∑ t ∈ T, ∏ i, (χ (f i) t : ℂ) := by
  rw [two_mul]
  let c : Fin (k+k) → α → ℂ :=
    Fin.append (fun _ : Fin k ↦ b) (fun _ : Fin k ↦ fun a ↦ conj (b a))
  refine ⟨c,?_,?_⟩
  · intro i a
    refine Fin.addCases (motive := fun j ↦ ‖c j a‖ = ‖b a‖) ?_ ?_ i
    · intro j; simp [c]
    · intro j; simp only [c,Fin.append_right,Complex.norm_conj]
  simp only [mul_sum,← prod_mul_distrib]
  rw [sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  have he := Fintype.prod_sum (κ := fun _ : Fin (k+k) ↦ α)
    (fun i a ↦ c i a * (χ a t : ℂ))
  rw [← he,Fin.prod_univ_add]
  have hc : ∑ a, conj (b a) * (χ a t : ℂ) = conj (∑ a, b a * (χ a t : ℂ)) := by simp
  simp only [c,Fin.append_left,Fin.append_right,prod_const,card_univ,Fintype.card_fin,hc]
  rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,
    ← pow_mul,two_mul]

theorem moment (T : Finset ι) (χ : α → ι → ℝ) (k : ℕ) (b : α → ℂ) (R : ℝ)
    (hr : 0 ≤ R) (hχ : ∀ a t, |χ a t| ≤ 1)
    (hoff : ∀ f : Fin (2 * k) → α, ¬Balanced f →
      ‖∑ t ∈ T, ∏ i, (χ (f i) t : ℂ)‖ ≤ R) :
    ∑ t ∈ T, ‖∑ a, b a * (χ a t : ℂ)‖ ^ (2 * k) ≤
      T.card * (Nat.doubleFactorial (2 * k - 1) : ℝ) * (∑ a, ‖b a‖ ^ 2) ^ k +
      R * (∑ a, ‖b a‖) ^ (2 * k) := by
  classical
  let w := fun a ↦ ‖b a‖
  obtain ⟨c,hc,he⟩ := expansion T χ k b
  have ht (f : Fin (2*k) → α) :
      ‖∑ t ∈ T, ∏ i, (χ (f i) t : ℂ)‖ ≤ T.card := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ T, (1 : ℝ) := by
        refine sum_le_sum fun t _ ↦ ?_
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ by simpa using hχ (f i) t)
      _ = _ := by simp
  have hb (f : Fin (2*k) → α) :
      ‖(∏ i, c i (f i)) * ∑ t ∈ T, ∏ i, (χ (f i) t : ℂ)‖ ≤
        T.card * diagonal w f + R * ∏ i, w (f i) := by
    have h0 : 0 ≤ ∏ i, w (f i) := prod_nonneg fun i _ ↦ norm_nonneg _
    rw [norm_mul,norm_prod,mul_comm]
    simp only [hc]
    unfold diagonal
    split
    · exact (mul_le_mul_of_nonneg_right (ht f) h0).trans (le_add_of_nonneg_right (mul_nonneg hr h0))
    · rename_i ha
      rw [mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (hoff f ha) h0
  have h := (norm_sum_le univ _).trans (sum_le_sum fun f _ ↦ hb f)
  rw [← he,Complex.norm_real,Real.norm_eq_abs,sum_add_distrib,← mul_sum,← mul_sum,
    ← Fintype.sum_pow] at h
  apply (le_trans (le_abs_self _) h).trans
  rw [mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (pairings w (fun i ↦ norm_nonneg _) k)
    (Nat.cast_nonneg _)) _

end AuxiliaryPrimes
