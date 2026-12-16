module

public import AuxiliaryPrimes.Sampling

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset
variable {α β ι Ω : Type*} [DecidableEq α] [DecidableEq β] [Fintype β] [Fintype Ω]

open Classical in
/-- The reserves before deletion. The exceptional probability for this
predicate covers the coset margins and the occurrence of protected marks. -/
def Reserves (f : α → β) (e : β) (a K m : ℕ) (run : ι → Finset (Finset α))
    (mark : ι → Finset α → Finset α → Prop) (L P : Finset α) :=
  L ⊆ P ∧ (∀ b, (fibre f L b).card ≤ quota e b a) ∧
    (∀ b, quota e b a + m * (K+1) ≤ (fibre f P b).card) ∧
    (∀ i, ∃ R ⊆ run i, (R : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ R, Protected L P (mark i) V) ∧ 2 * (K + 1) < R.card)

open Classical in
/-- Quantitative sample-and-delete criterion. The distinct triples, unlike
pairs, have exponent 3(K+1) in the probability bound. -/
theorem sampling (f : α → β) (e : β) (a K N m : ℕ)
    (S B : Finset (Finset α)) (run : ι → Finset (Finset α))
    (mark : ι → Finset α → Finset α → Prop) (L P : Ω → Finset α)
    (μ : Ω → ℝ) (δ : ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1)
    (hδ : Dominated μ P δ)
    (h : mass μ (fun ω ↦ ¬Reserves f e a K m run mark (L ω) (P ω)) +
      (candidates S K).card * δ ^ (K + 1) / (m + 1 : ℝ) +
      (candidates B N).card * δ ^ (N + 1) +
      (triples S K run).card * δ ^ (3 * (K + 1)) < 1) :
    ∃ T : Finset α, (∀ b, (fibre f T b).card = quota e b a) ∧
      T.card = (3 * Fintype.card β + 1) * a ∧
      (∀ W ∈ S, (T ∩ W).card ≤ K) ∧ (∀ W ∈ B, (T ∩ W).card ≤ N) ∧
      ∀ i, ∃ V ∈ run i, mark i V (T ∩ V) := by
  have hs := average_count hδ (candidates S K) (K+1) (fun _ hu ↦ size_candidate hu)
  have hl := average_count hδ (candidates B N) (N+1) (fun _ hu ↦ size_candidate hu)
  have ht := average_count hδ (triples S K run) (3*(K+1)) (fun _ hu ↦ size_triple hu)
  have hd := div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ m+1)
  obtain ⟨ω,⟨hlp,hlo,hhi,hmarks⟩,hsmall,hbig,htr⟩ :=
    simultaneous μ hμ hm (fun ω ↦ Reserves f e a K m run mark (L ω) (P ω))
      (fun ω ↦ (inside (candidates S K) (P ω)).card)
      (fun ω ↦ (inside (candidates B N) (P ω)).card)
      (fun ω ↦ (inside (triples S K run) (P ω)).card) m
      (lt_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl hd) hl) ht) h)
  refine interpolation f e a K N S B run mark (L ω) (P ω) hlp hlo ?_
    (no_large hbig) hmarks (no_triple htr)
  intro b
  rw [eligible]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsmall) _).trans (hhi b)

end AuxiliaryPrimes
