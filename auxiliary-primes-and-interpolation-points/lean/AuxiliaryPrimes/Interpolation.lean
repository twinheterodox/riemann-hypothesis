module

public import AuxiliaryPrimes.Marks

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

/-- Each index is a run at a specified origin and direction. The hypotheses
allow obstructions from any direction to meet that run. -/
theorem interpolation (f : α → β) (e : β) (a K N : ℕ)
    (S B : Finset (Finset α)) (run : ι → Finset (Finset α))
    (mark : ι → Finset α → Finset α → Prop) (L P : Finset α)
    (hl : L ⊆ P) (hlo : ∀ b, (fibre f L b).card ≤ quota e b a)
    (hhi : ∀ b, quota e b a + (obstructions S P K).card * (K + 1) ≤ (fibre f P b).card)
    (hbig : ∀ W ∈ B, (P ∩ W).card ≤ N)
    (hmarks : ∀ i, ∃ R ⊆ run i, (R : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ R, Protected L P (mark i) V) ∧ 2 * (K + 1) < R.card)
    (hlocal : ∀ F ⊆ obstructions S P K, (F : Set (Finset α)).PairwiseDisjoint id →
      ∀ i, (F.filter fun U ↦ ¬Disjoint U ((run i).biUnion id)).card ≤ 2) :
    ∃ T : Finset α, (∀ b, (fibre f T b).card = quota e b a) ∧
      T.card = (3 * Fintype.card β + 1) * a ∧
      (∀ W ∈ S, (T ∩ W).card ≤ K) ∧ (∀ W ∈ B, (T ∩ W).card ≤ N) ∧
      ∀ i, ∃ V ∈ run i, mark i V (T ∩ V) := by
  let O := obstructions S P K
  have hcard (U : Finset α) (hu : U ∈ O) : U.card = K + 1 := by
    obtain ⟨W,_,hw⟩ := mem_biUnion.mp hu
    exact (mem_powersetCard.mp hw).2
  obtain ⟨F,hf,hpair,hit⟩ := packing O (fun U hu ↦ card_pos.mp (by rw [hcard U hu];omega))
  let E := F.biUnion id
  have he : E.card ≤ O.card * (K + 1) := by
    calc
      _ ≤ ∑ U ∈ F, U.card := card_biUnion_le
      _ = ∑ _U ∈ F, (K + 1) := sum_congr rfl fun U hu ↦ hcard U (hf hu)
      _ = F.card * (K + 1) := by rw [sum_const];rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hf)
  have hl' : L \ E ⊆ P \ E := sdiff_subset_sdiff hl (Subset.refl _)
  have hm (b : β) : quota e b a ≤ (fibre f (P \ E) b).card := by
    have ht : fibre f P b \ E ⊆ fibre f (P \ E) b := by
      intro t h
      obtain ⟨ht,hE⟩ := mem_sdiff.mp h
      obtain ⟨hP,hb⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hP,hE⟩,hb⟩
    apply le_trans _ (card_le_card ht)
    have hx := card_sdiff_add_card_inter (fibre f P b) E
    have hy := card_le_card (inter_subset_right : fibre f P b ∩ E ⊆ E)
    have hz : quota e b a + O.card * (K + 1) ≤ (fibre f P b).card := hhi b
    omega
  obtain ⟨T,hT,ht,hn,hs⟩ := fill f _ _ (fun b ↦ quota e b a) hl'
    (fun b ↦ (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hlo b)) hm
  refine ⟨T,hn,hs.trans (total_quota e a),repaired_cap hit ht,?_,?_⟩
  · exact fun W hw ↦ (card_le_card (inter_subset_inter_right (ht.trans sdiff_subset))).trans
      (hbig W hw)
  intro i
  obtain ⟨R,hr,hdis,hpr,hcount⟩ := hmarks i
  have hdel := local_deletions ((run i).biUnion id) (fun U hu ↦ hcard U (hf hu))
    (hlocal F hf hpair i)
  have hsub : R.biUnion id ⊆ (run i).biUnion id := by
    intro t h
    obtain ⟨V,hv,ht⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨V,hr hv,ht⟩
  have hb : (E ∩ R.biUnion id).card < R.card :=
    lt_of_le_of_lt ((card_le_card (inter_subset_inter_left hsub)).trans hdel) hcount
  obtain ⟨V,hv,hgood⟩ := protected_run R (mark i) hT ht hdis hpr hb
  exact ⟨V,hr hv,hgood⟩

end AuxiliaryPrimes
