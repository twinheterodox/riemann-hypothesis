module

public import AuxiliaryPrimes.Obstructions
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α Ω : Type*} [DecidableEq α] [Fintype Ω]

open Classical in
def mass (μ : Ω → ℝ) (A : Ω → Prop) := ∑ ω, if A ω then μ ω else 0

open Classical in
/-- Only joint upper bounds on inclusion probabilities are needed to
control obstructions. They are equalities for independent sites of rate δ. -/
def Dominated (μ : Ω → ℝ) (P : Ω → Finset α) (δ : ℝ) :=
  ∀ U : Finset α, mass μ (fun ω ↦ U ⊆ P ω) ≤ δ ^ U.card

open Classical in
theorem average_count {μ : Ω → ℝ} {P : Ω → Finset α} {δ : ℝ}
    (h : Dominated μ P δ) (C : Finset (Finset α)) (n : ℕ)
    (hc : ∀ U ∈ C, U.card = n) :
    (∑ ω, μ ω * (inside C (P ω)).card) ≤ C.card * δ ^ n := by
  have he (ω : Ω) : μ ω * (inside C (P ω)).card =
      ∑ U ∈ C, if U ⊆ P ω then μ ω else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp_rw [he]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun U hu ↦ ?_
  rw [← hc U hu]
  apply le_trans _ (h U)
  unfold mass; apply le_of_eq; apply sum_congr rfl
  intro ω _; split <;> simp_all

open Classical in
theorem simultaneous (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (A : Ω → Prop) (a b c : Ω → ℕ) (m : ℕ)
    (h : mass μ (fun ω ↦ ¬A ω) + (∑ ω, μ ω * a ω) / (m + 1 : ℝ) +
      (∑ ω, μ ω * b ω) + (∑ ω, μ ω * c ω) < 1) :
    ∃ ω, A ω ∧ a ω ≤ m ∧ b ω = 0 ∧ c ω = 0 := by
  by_contra hn
  apply h.not_ge
  rw [mass,sum_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply hm.ge.trans
  apply sum_le_sum
  intro ω _
  have hw := hμ ω
  have ha : 0 ≤ μ ω * a ω / (m+1 : ℝ) := by positivity
  have hb : 0 ≤ μ ω * b ω := by positivity
  have hc : 0 ≤ μ ω * c ω := by positivity
  by_cases hA : A ω
  · rw [ite_eq_right (not_not.mpr hA)]
    by_cases h1 : a ω ≤ m
    · by_cases h2 : b ω = 0
      · have h3 : 1 ≤ c ω := Nat.one_le_iff_ne_zero.mpr fun hc ↦ hn ⟨ω,hA,h1,h2,hc⟩
        linarith [le_mul_of_one_le_right hw (show (1 : ℝ) ≤ c ω by exact_mod_cast h3)]
      · have h3 : 1 ≤ b ω := Nat.one_le_iff_ne_zero.mpr h2
        linarith [le_mul_of_one_le_right hw (show (1 : ℝ) ≤ b ω by exact_mod_cast h3)]
    have he : μ ω ≤ μ ω * a ω / (m+1 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show m+1 ≤ a ω from Nat.lt_of_not_ge h1)) hw
    linarith
  rw [ite_eq_left hA]
  linarith

end AuxiliaryPrimes
