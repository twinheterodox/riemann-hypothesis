module

public import AuxiliaryPrimes.Events

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {ρ : β → ℝ}

lemma flag_centered (hρ : ∑ b, ρ b = 1) (p : β → Prop) :
    mean ρ (fun b ↦ flag (p b) - mass ρ p) = 0 := by
  rw [mass_flag]
  simp only [mean, mul_sub, sum_sub_distrib, ← sum_mul, hρ, one_mul, sub_self]

lemma flag_variance (hρ : ∑ b, ρ b = 1) (p : β → Prop) :
    mean ρ (fun b ↦ (flag (p b) - mass ρ p) ^ 2) ≤ 1 := by
  let q := mass ρ p
  have hsq : mean ρ (fun b ↦ (flag (p b) - q) ^ 2) = q - 2 * q * q + q ^ 2 := by
    have h (b : β) : ρ b * (flag (p b) - q) ^ 2 =
        ρ b * flag (p b) - 2 * q * (ρ b * flag (p b)) + ρ b * q ^ 2 := by
      by_cases hb : p b <;> simp [hb]; ring
    have hq : ∑ b, ρ b * flag (p b) = q := (mass_flag ρ p).symm
    simp only [mean, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hρ, hq, one_mul]
  rw [hsq]
  nlinarith [sq_nonneg (q - 1 / 2)]

lemma independent_square (hρ : ∑ b, ρ b = 1) (S : Finset α)
    (g : β → ℝ) (hg : mean ρ g = 0) :
    mean (productLaw ρ) (fun ω ↦ (∑ i ∈ S, g (ω i)) ^ 2) =
      S.card * mean ρ (fun b ↦ g b ^ 2) := by
  have hterm (i j : α) (h : j ≠ i) :
      mean (productLaw ρ) (fun ω ↦ g (ω i) * g (ω j)) = 0 := by
    rw [independent_mean hρ (disjoint_singleton.mpr h.symm)
      (f := fun ω ↦ g (ω i)) (g := fun ω ↦ g (ω j))
      (fun _ _ he ↦ congrArg g (he i (mem_singleton_self _)))
      (fun _ _ he ↦ congrArg g (he j (mem_singleton_self _))), mean_coordinate hρ, hg, zero_mul]
  simp only [pow_two, sum_mul_sum]
  rw [mean_sum (productLaw (α := α) ρ) S (fun i ω ↦ ∑ j ∈ S, g (ω i) * g (ω j)), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mean_sum (productLaw (α := α) ρ) S (fun j ω ↦ g (ω i) * g (ω j)), sum_eq_single_of_mem i hi]
  · exact mean_coordinate hρ (fun b ↦ g b * g b) i
  · exact fun j _ hj ↦ hterm i j hj

open Classical in
def selected (p : β → Prop) (ω : α → β) := univ.filter fun i ↦ p (ω i)

omit [DecidableEq α] [Fintype β] in
lemma mem_selected {p : β → Prop} {ω : α → β} {i : α} :
    i ∈ selected p ω ↔ p (ω i) := by simp [selected]

omit [Fintype β] in
lemma selected_card (p : β → Prop) (ω : α → β) (S : Finset α) :
    ((selected p ω ∩ S).card : ℝ) = ∑ i ∈ S, flag (p (ω i)) := by
  classical
  have h : selected p ω ∩ S = S.filter fun i ↦ p (ω i) := by
    ext i
    simp [mem_selected, and_comm]
  rw [h]
  unfold flag
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma occupancy (hρ : ∑ b, ρ b = 1) (hn : ∀ b, 0 ≤ ρ b) (p : β → Prop)
    (S : Finset α) {t : ℝ} (ht : 0 < t) :
    mass (productLaw ρ) (fun ω ↦ t ≤ |((selected p ω ∩ S).card : ℝ) - S.card * mass ρ p|) ≤
      S.card / t ^ 2 := by
  let g (b : β) := flag (p b) - mass ρ p
  rw [le_div_iff₀ (by positivity), mass_flag, mean, sum_mul]
  have h := independent_square hρ S g (flag_centered hρ p)
  refine le_trans ?_ (h.le.trans (mul_le_of_le_one_right (by positivity) (flag_variance hρ p)))
  refine sum_le_sum fun ω _ ↦ ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ ↦ hn _)
  simp only [selected_card, g, sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold flag
  split
  · rename_i h'
    rw [one_mul]
    exact (pow_le_pow_left₀ ht.le h' 2).trans_eq (sq_abs _)
  · rw [zero_mul]; exact sq_nonneg _

end AuxiliaryPrimes
