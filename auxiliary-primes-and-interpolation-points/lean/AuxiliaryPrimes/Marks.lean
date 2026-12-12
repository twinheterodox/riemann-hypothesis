module

public import AuxiliaryPrimes.Fill
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α : Type*} [DecidableEq α]

/-- Each tile in a run is a finite set of sites. The predicate on its trace
can encode the cell constraints and the parity relative to the chosen origin. -/
def Protected (L P : Finset α) (mark : Finset α → Finset α → Prop) (V : Finset α) :=
  P ∩ V = L ∩ V ∧ mark V (L ∩ V)

/-- A deletion can damage at most one of a disjoint family of tiles. -/
theorem surviving_tile (R : Finset (Finset α)) (E : Finset α)
    (hd : (R : Set (Finset α)).PairwiseDisjoint id)
    (h : (E ∩ R.biUnion id).card < R.card) :
    ∃ V ∈ R, Disjoint V E := by
  classical
  by_contra! hnone
  have he (V : Finset α) (hv : V ∈ R) : ∃ a, a ∈ V ∧ a ∈ E :=
    not_disjoint_iff.mp (hnone V hv)
  have hi : ∑ V ∈ R, 1 ≤ (E ∩ R.biUnion id).card := by
    calc
      _ ≤ ∑ V ∈ R, (E ∩ V).card := by
        apply sum_le_sum
        intro V hv
        obtain ⟨a,ha,hE⟩ := he V hv
        exact card_pos.mpr ⟨a,mem_inter.mpr ⟨hE,ha⟩⟩
      _ = _ := by
        have hpair : (R : Set (Finset α)).PairwiseDisjoint fun V ↦ E ∩ V :=
          fun _ ha _ hb hab ↦ (hd ha hb hab).mono inter_subset_right inter_subset_right
        rw [← card_biUnion hpair]
        apply congrArg card
        ext a
        simp only [mem_biUnion,mem_inter,id_eq]
        exact ⟨fun ⟨V,hv,hE,ha⟩ ↦ ⟨hE,V,hv,ha⟩,fun ⟨hE,V,hv,ha⟩ ↦ ⟨V,hv,hE,ha⟩⟩
  exact h.not_ge (by simpa using hi)

theorem protected_run {L P E T : Finset α} (R : Finset (Finset α))
    (mark : Finset α → Finset α → Prop)
    (hlo : L \ E ⊆ T) (hhi : T ⊆ P \ E)
    (hd : (R : Set (Finset α)).PairwiseDisjoint id)
    (hp : ∀ V ∈ R, Protected L P mark V)
    (h : (E ∩ R.biUnion id).card < R.card) :
    ∃ V ∈ R, mark V (T ∩ V) := by
  obtain ⟨V,hv,hdis⟩ := surviving_tile R E hd h
  obtain ⟨he,hm⟩ := hp V hv
  have ht : T ∩ V = L ∩ V := by
    refine Subset.antisymm ?_ ?_
    · rw [← he]
      exact inter_subset_inter_right (hhi.trans sdiff_subset)
    intro a ha
    obtain ⟨ha,hv'⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨hlo (mem_sdiff.mpr ⟨ha,disjoint_left.mp hdis hv'⟩),hv'⟩
  exact ⟨V,hv,ht.symm ▸ hm⟩

end AuxiliaryPrimes
