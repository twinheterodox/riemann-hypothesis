module

public import AuxiliaryPrimes.Reserve
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

variable {α β ι : Type*} [Fintype α] [Fintype β]

def mean {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) := ∑ ω, μ ω * f ω

def productLaw (ρ : β → ℝ) (ω : α → β) := ∏ x, ρ (ω x)

variable [DecidableEq α]

lemma productLaw_total {ρ : β → ℝ} (hρ : ∑ b, ρ b = 1) :
    ∑ ω : α → β, productLaw ρ ω = 1 := by
  rw [show (∑ ω : α → β, productLaw ρ ω) = ∏ _ : α, ∑ b, ρ b from
    (Fintype.prod_sum (κ := fun _ : α ↦ β) (fun _ ↦ ρ)).symm]
  simp [hρ]


def exchange (S : Finset α) (u : (α → β) × (α → β)) : (α → β) × (α → β) :=
  (fun x ↦ if x ∈ S then u.1 x else u.2 x, fun x ↦ if x ∈ S then u.2 x else u.1 x)

omit [Fintype α] [Fintype β] in
lemma exchange_involution (S : Finset α) : Function.Involutive (exchange (β := β) S) := by
  intro u
  ext x <;> by_cases h : x ∈ S <;> simp [exchange, h]

omit [Fintype β] in
lemma exchange_law (ρ : β → ℝ) (S : Finset α) (u : (α → β) × (α → β)) :
    productLaw ρ (exchange S u).1 * productLaw ρ (exchange S u).2 =
      productLaw ρ u.1 * productLaw ρ u.2 := by
  unfold productLaw
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ S <;> simp [exchange, h, mul_comm]

lemma independent_mean {ρ : β → ℝ} (hρ : ∑ b, ρ b = 1)
    {f g : (α → β) → ℝ} {S T : Finset α} (hd : Disjoint S T)
    (hf : DependsOn f S) (hg : DependsOn g T) :
    mean (productLaw ρ) (fun ω ↦ f ω * g ω) =
      mean (productLaw ρ) f * mean (productLaw ρ) g := by
  classical
  let e := (exchange_involution (β := β) S).toPerm
  let μ : (α → β) → ℝ := productLaw ρ
  have hm : ∑ ω, μ ω = 1 := productLaw_total hρ
  unfold mean
  symm
  conv_rhs => rw [← mul_one (∑ ω : α → β, μ ω * (f ω * g ω)), ← hm]
  rw [sum_mul_sum, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun u ↦ ?_
  change μ u.1 * f u.1 * (μ u.2 * g u.2) =
    μ (exchange S u).1 * (f (exchange S u).1 * g (exchange S u).1) * μ (exchange S u).2
  have hf' : f (exchange S u).1 = f u.1 := hf fun x hx ↦ by
    simp [exchange, show x ∈ S from hx]
  have hg' : g (exchange S u).1 = g u.2 := hg fun x hx ↦ by
    simp [exchange, disjoint_right.mp hd (show x ∈ T from hx)]
  rw [hf', hg']
  change productLaw ρ u.1 * _ * (productLaw ρ u.2 * _) =
    productLaw ρ (exchange S u).1 * _ * productLaw ρ (exchange S u).2
  linear_combination -f u.1 * g u.2 * exchange_law ρ S u

lemma independent_product {ρ : β → ℝ} (hρ : ∑ b, ρ b = 1)
    (I : Finset ι) (S : ι → Finset α) (f : ι → (α → β) → ℝ)
    (hd : (I : Set ι).PairwiseDisjoint S) (hf : ∀ i ∈ I, DependsOn (f i) (S i)) :
    mean (productLaw ρ) (fun ω ↦ ∏ i ∈ I, f i ω) =
      ∏ i ∈ I, mean (productLaw ρ) (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [mean, productLaw_total (α := α) hρ]
  | @insert i I hi ih =>
    have hsub : I ⊆ insert i I := subset_insert _ _
    have hd' : Disjoint (S i) (I.biUnion S) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd (mem_insert_self _ _) (hsub hj) (by rintro rfl; contradiction)
    have hg : DependsOn (fun ω ↦ ∏ j ∈ I, f j ω) (I.biUnion S) := by
      intro x y h
      exact prod_congr rfl fun j hj ↦ hf j (hsub hj) fun a ha ↦ h a (mem_biUnion.mpr ⟨j, hj, ha⟩)
    simp only [prod_insert hi]
    rw [independent_mean hρ hd' (hf i (mem_insert_self _ _)) hg,
      ih (fun _ hj _ hk ↦ hd (hsub hj) (hsub hk)) (fun j hj ↦ hf j (hsub hj))]

end AuxiliaryPrimes
