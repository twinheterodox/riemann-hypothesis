module

public import AuxiliaryPrimes.Interpolation

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α ι : Type*} [DecidableEq α]

open Classical in
def candidates (S : Finset (Finset α)) (K : ℕ) :=
  S.biUnion fun W ↦ W.powersetCard (K + 1)

open Classical in
def inside (C : Finset (Finset α)) (P : Finset α) :=
  C.filter fun U ↦ U ⊆ P

open Classical in
theorem eligible (S : Finset (Finset α)) (K : ℕ) (P : Finset α) :
    obstructions S P K = inside (candidates S K) P := by
  ext U
  simp only [obstructions,inside,candidates,mem_filter,mem_biUnion,mem_powersetCard,
    subset_inter_iff]
  grind

open Classical in
theorem size_candidate {S : Finset (Finset α)} {K : ℕ} {U : Finset α}
    (hu : U ∈ candidates S K) : U.card = K + 1 := by
  obtain ⟨W,_,h⟩ := mem_biUnion.mp hu
  exact (mem_powersetCard.mp h).2

open Classical in
/-- Unions of triples of disjoint obstructions meeting one run. Counting
each union once suffices, even if it has several witnesses. -/
def triples (S : Finset (Finset α)) (K : ℕ) (run : ι → Finset (Finset α)) :=
  (((candidates S K).powersetCard 3).filter fun F : Finset (Finset α) ↦
    (F : Set (Finset α)).PairwiseDisjoint id ∧
      ∃ i, ∀ U ∈ F, ¬Disjoint U ((run i).biUnion id)).image fun F ↦ F.biUnion id

open Classical in
theorem size_triple {S : Finset (Finset α)} {K : ℕ} {run : ι → Finset (Finset α)}
    {U : Finset α} (hu : U ∈ triples S K run) : U.card = 3 * (K + 1) := by
  classical
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hu
  obtain ⟨hf,hd,_⟩ := mem_filter.mp hf
  obtain ⟨hs,hn⟩ := mem_powersetCard.mp hf
  rw [card_biUnion hd]
  calc
    _ = ∑ _V ∈ F, (K + 1) := sum_congr rfl fun V hv ↦ size_candidate (hs hv)
    _ = _ := by rw [sum_const,hn];rfl

open Classical in
theorem no_triple {S : Finset (Finset α)} {K : ℕ} {run : ι → Finset (Finset α)}
    {P : Finset α} (hn : (inside (triples S K run) P).card = 0)
    (F : Finset (Finset α)) (hf : F ⊆ obstructions S P K)
    (hd : (F : Set (Finset α)).PairwiseDisjoint id) (i : ι) :
    (F.filter fun U ↦ ¬Disjoint U ((run i).biUnion id)).card ≤ 2 := by
  classical
  rw [eligible] at hf
  by_contra! h
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have htf := ht.trans (filter_subset _ F)
  have he (U : Finset α) (hu : U ∈ T) := mem_filter.mp (hf (htf hu))
  have hm : T.biUnion id ∈ triples S K run := by
    refine mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,?_,
      i,fun U hu ↦ (mem_filter.mp (ht hu)).2⟩,rfl⟩
    · exact fun U hu ↦ (he U hu).1
    · exact fun U hu V hv huv ↦ hd (htf hu) (htf hv) huv
  have hs : T.biUnion id ⊆ P := by
    intro a ha
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp ha
    exact (he U hu).2 h
  exact (card_pos.mpr (show (inside (triples S K run) P).Nonempty from
    ⟨_,mem_filter.mpr ⟨hm,hs⟩⟩)).ne' hn

open Classical in
theorem no_large {B : Finset (Finset α)} {N : ℕ} {P : Finset α}
    (hn : (inside (candidates B N) P).card = 0) (W : Finset α) (hw : W ∈ B) :
    (P ∩ W).card ≤ N := by
  rw [← eligible,card_eq_zero] at hn
  by_contra! h
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hm : U ∈ obstructions B P N :=
    mem_biUnion.mpr ⟨W,hw,mem_powersetCard.mpr ⟨hu,hc⟩⟩
  simp [hn] at hm

end AuxiliaryPrimes
