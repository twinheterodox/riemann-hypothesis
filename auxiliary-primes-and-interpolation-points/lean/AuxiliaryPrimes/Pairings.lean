module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α : Type*} {n : ℕ}

/-- A word is balanced when the product is unchanged by any independent
choice of signs on the letters. -/
def Balanced (f : Fin n → α) :=
  ∀ σ : α → ℝ, (∀ i, σ i ^ 2 = 1) → ∏ j, σ (f j) = 1

open Classical in
def diagonal (b : α → ℝ) (f : Fin n → α) :=
  if Balanced f then ∏ j, b (f j) else 0

theorem split_pair (f : Fin (n + 2) → α) (hf : Balanced f) :
    ∃ j : Fin (n + 1), f 0 = f j.succ ∧
      Balanced (fun i ↦ f (j.succAbove i).succ) := by
  classical
  have h : ∃ j : Fin (n + 1), f 0 = f j.succ := by
    by_contra! hn
    let σ := fun i ↦ if f 0 = i then (-1 : ℝ) else 1
    have ht := hf σ (by intro i; unfold σ; split <;> norm_num)
    rw [Fin.prod_univ_succ] at ht
    have he : ∏ j : Fin (n + 1), σ (f j.succ) = 1 :=
      prod_eq_one fun j _ ↦ ite_eq_right (hn j)
    rw [he] at ht
    norm_num [σ] at ht
  obtain ⟨j,hj⟩ := h
  refine ⟨j,hj,fun σ hσ ↦ ?_⟩
  have ht := hf σ hσ
  rw [Fin.prod_univ_succ,Fin.prod_univ_succAbove _ j,← mul_assoc,← hj,
    ← sq,hσ,one_mul] at ht
  exact ht

open Classical in
theorem diagonal_bound (b : α → ℝ) (hb : ∀ i, 0 ≤ b i) (f : Fin (n + 2) → α) :
    diagonal b f ≤
      ∑ j : Fin (n + 1), (if f j.succ = f 0 then b (f 0) ^ 2 else 0) *
        diagonal b (fun i ↦ f (j.succAbove i).succ) := by
  classical
  have hn {m : ℕ} (p : Fin m → α) : 0 ≤ diagonal b p := by
    unfold diagonal
    split
    · exact prod_nonneg fun _ _ ↦ hb _
    · exact le_rfl
  have hnn (j : Fin (n + 1)) (_ : j ∈ univ) :
      0 ≤ (if f j.succ = f 0 then b (f 0) ^ 2 else 0) *
        diagonal b (fun i ↦ f (j.succAbove i).succ) :=
    mul_nonneg (by split <;> positivity) (hn _)
  by_cases hf : Balanced f
  · obtain ⟨j,hj,hd⟩ := split_pair f hf
    apply le_trans _ (single_le_sum hnn (mem_univ j))
    rw [ite_eq_left hj.symm,diagonal,diagonal,ite_eq_left hf,ite_eq_left hd,
      Fin.prod_univ_succ,Fin.prod_univ_succAbove _ j,← mul_assoc,← hj,← sq]
  rw [diagonal,ite_eq_right hf]
  exact sum_nonneg hnn


variable [Fintype α]

theorem at_index (j : Fin (n + 1)) (g : α → (Fin n → α) → ℝ) :
    (∑ f : Fin (n + 1) → α, g (f j) (fun i ↦ f (j.succAbove i))) =
      ∑ a : α, ∑ h : Fin n → α, g a h := by
  rw [← Fintype.sum_prod_type' g]
  symm
  apply Fintype.sum_equiv (Fin.insertNthEquiv (fun _ ↦ α) j)
  rintro ⟨a,h⟩
  simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem pairing_step (b : α → ℝ) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    (∑ f : Fin (n + 2) → α, diagonal b f) ≤
      (n + 1 : ℝ) * (∑ a, b a ^ 2) * (∑ h : Fin n → α, diagonal b h) := by
  classical
  refine (sum_le_sum (fun f _ ↦ diagonal_bound b hb f)).trans ?_
  rw [sum_comm]
  have one (j : Fin (n + 1)) :
      (∑ f : Fin (n + 2) → α, (if f j.succ = f 0 then b (f 0) ^ 2 else 0) *
        diagonal b (fun i ↦ f (j.succAbove i).succ)) =
        (∑ a, b a ^ 2) * (∑ h : Fin n → α, diagonal b h) := by
    have h := at_index (0 : Fin (n + 2))
      (fun a f ↦ (if f j = a then b a ^ 2 else 0) * diagonal b (fun i ↦ f (j.succAbove i)))
    simp only [Fin.succAbove_zero] at h
    refine h.trans ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [at_index j (fun c f ↦ (if c = a then b a ^ 2 else 0) * diagonal b f)]
    simp_rw [← mul_sum]
    simp
  simp_rw [one]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem pairings (b : α → ℝ) (hb : ∀ i, 0 ≤ b i) (k : ℕ) :
    (∑ f : Fin (2 * k) → α, diagonal b f) ≤
      (Nat.doubleFactorial (2 * k - 1) : ℝ) * (∑ a, b a ^ 2) ^ k := by
  classical
  induction k with
  | zero =>
    simp [diagonal,Balanced,Nat.doubleFactorial]
  | succ k ih =>
    rw [Nat.mul_succ]
    have hd : Nat.doubleFactorial (2 * k + 2 - 1) =
        (2 * k + 1) * Nat.doubleFactorial (2 * k - 1) := by
      cases k with
      | zero => rfl
      | succ k => rw [show 2 * (k + 1) + 2 - 1 = (2 * (k + 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two,show 2 * (k + 1) - 1 + 2 = 2 * (k + 1) + 1 by omega]
    apply (pairing_step b hb (2 * k)).trans
    apply (mul_le_mul_of_nonneg_left ih (mul_nonneg (by positivity) (sum_nonneg (fun i _ ↦ sq_nonneg (b i))))).trans
    rw [hd,pow_succ];push_cast
    exact le_of_eq (by ring)

end AuxiliaryPrimes
