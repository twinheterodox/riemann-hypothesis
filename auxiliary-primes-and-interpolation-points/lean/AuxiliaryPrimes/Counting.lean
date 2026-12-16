module

public import AuxiliaryPrimes.Obstructions
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

variable {α ι : Type*} [DecidableEq α]

lemma union_count (S : Finset ι) (f : ι → Finset α) {n : ℕ} (h : ∀ i ∈ S, (f i).card ≤ n) :
    (S.biUnion f).card ≤ S.card * n := by
  apply card_biUnion_le.trans
  exact (sum_le_sum h).trans_eq (by simp)

lemma candidates_count {S : Finset (Finset α)} {G : ℕ} (h : ∀ W ∈ S, W.card ≤ G) (K : ℕ) :
    (candidates S K).card ≤ S.card * G.choose (K + 1) := by
  unfold candidates
  exact union_count S _ fun W hw ↦ (card_powersetCard _ _).le.trans (Nat.choose_le_choose _ (h W hw))

def meeting (S : Finset (Finset α)) (K : ℕ) (W : Finset α) :=
  (candidates S K).filter fun U ↦ ¬Disjoint U W

lemma triples_count {S B : Finset (Finset α)} {K : ℕ} (run : ι → Finset (Finset α))
    (hc : ∀ i, ∃ W ∈ B, (run i).biUnion id ⊆ W)
    {t : ℕ} (ht : ∀ W ∈ B, (meeting S K W).card ≤ t) :
    (triples S K run).card ≤ B.card * t ^ 3 := by
  classical
  let F (W : Finset α) := ((meeting S K W).powersetCard 3).image fun A ↦ A.biUnion id
  have sub : triples S K run ⊆ B.biUnion F := by
    intro U hu
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨ha', _, i, hi⟩ := mem_filter.mp ha
    obtain ⟨W, hw, hW⟩ := hc i
    obtain ⟨has, hsize⟩ := mem_powersetCard.mp ha'
    refine mem_biUnion.mpr ⟨W, hw, mem_image.mpr ⟨A, mem_powersetCard.mpr ⟨?_, hsize⟩, rfl⟩⟩
    intro V hv
    exact mem_filter.mpr ⟨has hv, fun hd ↦ hi V hv (hd.mono_right hW)⟩
  refine (card_le_card sub).trans (union_count B F fun W hw ↦ ?_)
  unfold F
  apply card_image_le.trans
  rw [card_powersetCard]
  exact (Nat.choose_le_choose _ (ht W hw)).trans (Nat.choose_le_pow _ _)

variable [AddCommGroup α]

def window (a v : α) (L : ℕ) := (range L).image fun j ↦ a + j • v

lemma window_card (a v : α) (L : ℕ) : (window a v L).card ≤ L :=
  card_image_le.trans_eq (card_range _)

variable (α) [Fintype α]

def windows (L : ℕ) := (univ : Finset (α × α)).image fun p ↦ window p.1 p.2 L

lemma windows_card (L : ℕ) : (windows α L).card ≤ Fintype.card α ^ 2 := by
  apply card_image_le.trans
  rw [card_univ, Fintype.card_prod, sq]

variable {α}

lemma window_size {L : ℕ} {W : Finset α} (hw : W ∈ windows α L) : W.card ≤ L := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp hw
  exact window_card _ _ _

lemma windows_count (L K : ℕ) :
    (candidates (windows α L) K).card ≤ Fintype.card α ^ 2 * L.choose (K + 1) :=
  (candidates_count (fun _ ↦ window_size) K).trans (Nat.mul_le_mul_right _ (windows_card _ _))

lemma meeting_bound (W : Finset α) (L K : ℕ) :
    (meeting (windows α L) K W).card ≤ W.card * Fintype.card α * L * 2 ^ L := by
  let I := (W ×ˢ (univ : Finset α)) ×ˢ range L
  let F (p : (α × α) × ℕ) := (window (p.1.1 - p.2 • p.1.2) p.1.2 L).powerset
  have h : meeting (windows α L) K W ⊆ I.biUnion F := by
    intro U hu
    obtain ⟨hc, hm⟩ := mem_filter.mp hu
    obtain ⟨x, hx, hw⟩ := not_disjoint_iff.mp hm
    obtain ⟨V, hV, hU⟩ := mem_biUnion.mp hc
    obtain ⟨⟨a, v⟩, _, rfl⟩ := mem_image.mp hV
    have hs := (mem_powersetCard.mp hU).1
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (hs hx)
    refine mem_biUnion.mpr ⟨((a + j • v, v), j), mem_product.mpr
      ⟨mem_product.mpr ⟨hw, mem_univ _⟩, hj⟩, ?_⟩
    simpa [F] using hs
  have hI : I.card = W.card * Fintype.card α * L := by simp [I]
  rw [← hI]
  refine (card_le_card h).trans (union_count I F (fun i _ ↦ ?_))
  unfold F
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (window_card _ _ _)

end AuxiliaryPrimes
