module

public import AuxiliaryPrimes.Repair

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

def fibre (f : α → β) (T : Finset α) (b : β) := T.filter fun a ↦ f a = b

omit [DecidableEq α] in
theorem fill (f : α → β) (L P : Finset α) (n : β → ℕ) (hsub : L ⊆ P)
    (hlo : ∀ b, (fibre f L b).card ≤ n b)
    (hhi : ∀ b, n b ≤ (fibre f P b).card) :
    ∃ T : Finset α, L ⊆ T ∧ T ⊆ P ∧ (∀ b, (fibre f T b).card = n b) ∧
      T.card = ∑ b, n b := by
  classical
  have h (b : β) := exists_subsuperset_card_eq (filter_subset_filter _ hsub) (hlo b) (hhi b)
  choose V hv hv' hsize using h
  let T := univ.biUnion V
  have ht (b : β) : fibre f T b = V b := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp ha
      have he := (mem_filter.mp (hv' c hc)).2
      rwa [← hb,he]
    · intro ha
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,mem_univ b,ha⟩,(mem_filter.mp (hv' b ha)).2⟩
  refine ⟨T,?_,?_,fun b ↦ (congrArg card (ht b)).trans (hsize b),?_⟩
  · intro a ha
    exact mem_biUnion.mpr ⟨f a,mem_univ _,hv _ (mem_filter.mpr ⟨ha,rfl⟩)⟩
  · intro a ha
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp (hv' b hb)).1
  · have hf : Set.MapsTo f (T : Set α) (univ : Finset β) := fun _ _ ↦ mem_univ _
    exact (card_eq_sum_card_fiberwise hf).trans (sum_congr rfl fun b _ ↦
      (congrArg card (ht b)).trans (hsize b))

/-- In the quotient group the identity label is distinguished. -/
def quota (e b : β) (a : ℕ) := if b = e then 4 * a else 3 * a

theorem total_quota (e : β) (a : ℕ) :
    ∑ b, quota e b a = (3 * Fintype.card β + 1) * a := by
  have h (b : β) : quota e b a = 3 * a + if b = e then a else 0 := by
    unfold quota; split <;> omega
  simp_rw [h]
  rw [sum_add_distrib,sum_const,card_univ,sum_eq_single e,ite_eq_left rfl]
  · change Fintype.card β * (3 * a) + a = _
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm 3 (Fintype.card β),Nat.mul_assoc]
  · exact fun b _ h ↦ ite_eq_right h
  · exact fun h ↦ (h (mem_univ e)).elim

end AuxiliaryPrimes
