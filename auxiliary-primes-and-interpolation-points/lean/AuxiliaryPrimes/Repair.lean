module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α : Type*} [DecidableEq α]

/-- Eligible obstructions contained in a short window. -/
def obstructions (S : Finset (Finset α)) (P : Finset α) (K : ℕ) :=
  S.biUnion fun W ↦ (P ∩ W).powersetCard (K + 1)

theorem packing (O : Finset (Finset α)) (hne : ∀ U ∈ O, U.Nonempty) :
    ∃ F ⊆ O, (F : Set (Finset α)).PairwiseDisjoint id ∧
      ∀ U ∈ O, ¬Disjoint U (F.biUnion id) := by
  classical
  let G := O.powerset.filter fun F : Finset (Finset α) ↦ (F : Set (Finset α)).PairwiseDisjoint id
  have hG : G.Nonempty := ⟨∅, by simp [G]⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image G card hG
  obtain ⟨hsub,hpair⟩ := mem_filter.mp hF
  have hf := mem_powerset.mp hsub
  refine ⟨F,hf,hpair,?_⟩
  intro U hu hd
  have hall (V : Finset α) (hv : V ∈ F) : Disjoint U V :=
    hd.mono_right (subset_biUnion_of_mem id hv)
  have hnot : U ∉ F := by
    intro hh
    obtain ⟨a,ha⟩ := hne U hu
    exact disjoint_left.mp (hall U hh) ha ha
  have hg : insert U F ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu hf),?_⟩
    rw [coe_insert]
    exact hpair.insert (fun V hv _ ↦ hall V hv)
  have h := hmax _ hg
  rw [card_insert_of_notMem hnot] at h
  exact Nat.not_succ_le_self _ h

theorem local_deletions {F : Finset (Finset α)} {K j : ℕ} (W : Finset α)
    (hsize : ∀ U ∈ F, U.card = K + 1)
    (hlocal : (F.filter fun U ↦ ¬Disjoint U W).card ≤ j) :
    (F.biUnion id ∩ W).card ≤ j * (K + 1) := by
  let G := F.filter fun U ↦ ¬Disjoint U W
  have hsub : F.biUnion id ∩ W ⊆ G.biUnion id := by
    intro a ha
    obtain ⟨hf,hw⟩ := mem_inter.mp ha
    obtain ⟨U,hu,ha⟩ := mem_biUnion.mp hf
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,not_disjoint_iff.mpr ⟨a,ha,hw⟩⟩,ha⟩
  calc
    _ ≤ ∑ U ∈ G, U.card := (card_le_card hsub).trans card_biUnion_le
    _ = ∑ _U ∈ G, (K + 1) := sum_congr rfl fun U h ↦ hsize U (mem_filter.mp h).1
    _ = G.card * (K + 1) := by rw [sum_const]; rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hlocal

theorem repaired_cap {S : Finset (Finset α)} {P E : Finset α} {K : ℕ}
    (hit : ∀ U ∈ obstructions S P K, ¬Disjoint U E)
    {T : Finset α} (ht : T ⊆ P \ E) (W : Finset α) (hw : W ∈ S) :
    (T ∩ W).card ≤ K := by
  by_contra! h
  obtain ⟨U,hu,hn⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  apply hit U (mem_biUnion.mpr ⟨W,hw,mem_powersetCard.mpr
    ⟨hu.trans (inter_subset_inter_right (ht.trans sdiff_subset)),hn⟩⟩)
  exact disjoint_left.mpr fun _ ha ↦ (mem_sdiff.mp (ht (mem_inter.mp (hu ha)).1)).2

end AuxiliaryPrimes
