module

public import AuxiliaryPrimes.ProductLaw

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
@[simp] lemma flag_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]
lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp
lemma flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> simp

variable {Ω ι : Type*} [Fintype Ω] {μ : Ω → ℝ}

lemma flag_all (S : Finset ι) (p : ι → Prop) :
    flag (∀ i ∈ S, p i) = ∏ i ∈ S, flag (p i) := by
  classical
  by_cases h : ∀ i ∈ S, p i
  · rw [flag_true h]
    exact (prod_eq_one fun i hi ↦ flag_true (h i hi)).symm
  rw [flag_false h]
  push Not at h
  obtain ⟨i, hi, hp⟩ := h
  exact (prod_eq_zero hi (flag_false hp)).symm

lemma mass_flag (μ : Ω → ℝ) (p : Ω → Prop) :
    mass μ p = mean μ (fun ω ↦ flag (p ω)) := by
  unfold mass mean
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases h : p ω <;> simp [h]

lemma mean_mono (hμ : ∀ ω, 0 ≤ μ ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    mean μ f ≤ mean μ g := sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (hμ ω)

lemma mean_sum (μ : Ω → ℝ) (I : Finset ι) (f : ι → Ω → ℝ) :
    mean μ (fun ω ↦ ∑ i ∈ I, f i ω) = ∑ i ∈ I, mean μ (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

lemma mass_le_union (hμ : ∀ ω, 0 ≤ μ ω) (p : Ω → Prop) (I : Finset ι) (q : ι → Ω → Prop)
    (h : ∀ ω, p ω → ∃ i ∈ I, q i ω) :
    mass μ p ≤ ∑ i ∈ I, mass μ (q i) := by
  simp only [mass_flag]
  rw [← mean_sum μ I (fun i ω ↦ flag (q i ω))]
  apply mean_mono hμ
  intro ω
  by_cases hp : p ω
  · obtain ⟨i, hi, hq⟩ := h ω hp
    exact (show flag (p ω) ≤ flag (q i ω) by simp [hp, hq]).trans
      (single_le_sum (f := fun i ↦ flag (q i ω)) (fun _ _ ↦ flag_nn _) hi)
  rw [flag_false hp]
  exact sum_nonneg (fun _ _ ↦ flag_nn _)

lemma mass_split_le (hμ : ∀ ω, 0 ≤ μ ω) (p q r : Ω → Prop)
    (h : ∀ ω, p ω → q ω ∨ r ω) : mass μ p ≤ mass μ q + mass μ r := by
  rw [mass_flag, mass_flag, mass_flag]
  unfold mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ ↦ ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ ω)
  change flag (p ω) ≤ flag (q ω) + flag (r ω)
  by_cases hp : p ω
  · rw [flag_true hp]
    rcases h ω hp with hq | hr
    · rw [flag_true hq]; exact le_add_of_nonneg_right (flag_nn _)
    rw [flag_true hr]; exact le_add_of_nonneg_left (flag_nn _)
  rw [flag_false hp]
  exact add_nonneg (flag_nn _) (flag_nn _)

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] {ρ : β → ℝ}

lemma mean_coordinate (hρ : ∑ b, ρ b = 1) (g : β → ℝ) (x : α) :
    mean (productLaw ρ) (fun ω ↦ g (ω x)) = mean ρ g := by
  let F (i : α) (b : β) := ρ b * (if i = x then g b else 1)
  calc
    _ = ∑ ω : α → β, ∏ i, F i (ω i) := by
      unfold mean
      refine sum_congr rfl fun ω _ ↦ ?_
      unfold F productLaw
      rw [prod_mul_distrib]
      congr 1
      simp
    _ = ∏ i, ∑ b, F i b := (Fintype.prod_sum F).symm
    _ = _ := by
      rw [prod_eq_single x]
      · simp [F, mean]
      · intro i _ hi; simp [F, hi, hρ]
      · simp

lemma mass_all (hρ : ∑ b, ρ b = 1) (I : Finset ι) (S : ι → Finset α)
    (p : ι → (α → β) → Prop) (hd : (I : Set ι).PairwiseDisjoint S)
    (hf : ∀ i ∈ I, DependsOn (p i) (S i)) :
    mass (productLaw ρ) (fun ω ↦ ∀ i ∈ I, p i ω) =
      ∏ i ∈ I, mass (productLaw ρ) (p i) := by
  simp only [mass_flag, flag_all]
  exact independent_product hρ I S (fun i ω ↦ flag (p i ω)) hd fun i hi _ _ he ↦
    congrArg flag (hf i hi he)

lemma mass_sites (hρ : ∑ b, ρ b = 1) (S : Finset α) (p : α → β → Prop) :
    mass (productLaw ρ) (fun ω ↦ ∀ i ∈ S, p i (ω i)) = ∏ i ∈ S, mass ρ (p i) := by
  rw [mass_all hρ S (fun i ↦ {i}) (fun i ω ↦ p i (ω i))]
  · exact prod_congr rfl fun i _ ↦ by
      rw [mass_flag, mass_flag]
      exact mean_coordinate hρ (fun b ↦ flag (p i b)) i
  · exact fun _ _ _ _ h ↦ disjoint_singleton.mpr h
  · exact fun i _ _ _ h ↦ congrArg (p i) (h i (mem_singleton_self _))

end AuxiliaryPrimes
