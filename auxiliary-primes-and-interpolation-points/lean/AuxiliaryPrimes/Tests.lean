module

public import AuxiliaryPrimes.Cancellation

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α : Type*} [Fintype α] (D : Moduli α)

def polynomial (b : α → ℂ) (t : ℕ) := ∑ i, b i * (symbol D i t : ℂ)

/-- A test consists of one choice of coefficients and a positive threshold. -/
structure Test (α : Type*) where
  b : α → ℂ
  H : ℝ
  hpos : 0 < H

def budget (U k : ℕ) (Z : ℝ) (A : Test α) :=
  (U * (Nat.doubleFactorial (2*k-1) : ℝ) * (∑ i, ‖A.b i‖ ^ 2) ^ k +
    Z ^ (2*k) * (∑ i, ‖A.b i‖) ^ (2*k)) / A.H ^ (2*k)

def bad (U : ℕ) (A : Test α) :=
  ((range U).filter fun t ↦ A.H < ‖polynomial D A.b (t+1)‖).image Nat.succ

theorem bad_count (U k : ℕ) (Z : ℝ) (hz : 0 ≤ Z)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z) (A : Test α) :
    ((bad D U A).card : ℝ) ≤ budget U k Z A := by
  let B := (range U).filter fun t ↦ A.H < ‖polynomial D A.b (t+1)‖
  have hh := A.hpos
  unfold budget bad
  rw [le_div_iff₀ (by positivity),card_image_of_injective _ Nat.succ_injective]
  refine le_trans ?_ (quadratic_moment D U k Z hz hp A.b)
  rw [← nsmul_eq_mul,← sum_const]
  have hs : B ⊆ range U := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ by positivity))
  exact sum_le_sum fun t ht ↦ pow_le_pow_left₀ hh.le (mem_filter.mp ht).2.le _

variable {ι : Type*}

/-- Count the union over the two residue classes, the height grid, and
all prescribed twists. The finite set of tests need not be independent. -/
theorem exceptional (U k : ℕ) (Z : ℝ) (hz : 0 ≤ Z)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z) (I : Finset ι) (A : ι → Test α) :
    ((I.biUnion fun i ↦ bad D U (A i)).card : ℝ) ≤ ∑ i ∈ I, budget U k Z (A i) := by
  have h := card_biUnion_le (s := I) (t := fun i ↦ bad D U (A i))
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_sum] at hc
  exact hc.trans (sum_le_sum (fun i _ ↦ bad_count D U k Z hz hp (A i)))

def passes (I : Finset ι) (A : ι → Test α) (t : ℕ) :=
  ∀ i ∈ I, ‖polynomial D (A i).b t‖ ≤ (A i).H

theorem choose_stage (U k : ℕ) (Z : ℝ) (hz : 0 ≤ Z)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z) (I : Finset ι) (A : ι → Test α)
    (Q E : Finset ℕ) (hq : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ U)
    (hb : (E.card : ℝ) + (∑ i ∈ I, budget U k Z (A i)) < Q.card) :
    ∃ q ∈ Q, q ∉ E ∧ passes D I A q := by
  let X := I.biUnion fun i ↦ bad D U (A i)
  have hx := exceptional D U k Z hz hp I A
  have h : ¬Q ⊆ E ∪ X := by
    intro hsub
    have ht := (card_le_card hsub).trans (card_union_le E X)
    have hc : (Q.card : ℝ) ≤ E.card + (X.card : ℝ) := by exact_mod_cast ht
    exact hb.not_ge (hc.trans (add_le_add le_rfl hx))
  obtain ⟨q,hQ,hout⟩ := not_subset.mp h
  rw [mem_union,not_or] at hout
  refine ⟨q,hQ,hout.1,fun i hi ↦ le_of_not_gt fun hbig ↦ hout.2 ?_⟩
  obtain ⟨h1,h2⟩ := hq q hQ
  apply mem_biUnion.mpr
  refine ⟨i,hi,mem_image.mpr ⟨q-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩⟩
  rwa [Nat.sub_add_cancel h1]

end AuxiliaryPrimes
