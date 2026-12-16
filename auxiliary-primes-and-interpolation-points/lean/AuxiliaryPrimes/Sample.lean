module

public import AuxiliaryPrimes.Failure

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]

def sampleCost (δ : ℝ) (n g r s m K N a b t : ℕ) : ℝ :=
  reserveCost δ n g r s m K +
    a * δ ^ (K + 1) / (maxDeletions δ n K + 1 : ℝ) +
    b * δ ^ (N + 1) + t * δ ^ (3 * (K + 1))

/-- Sample sites independently, protect many tiles in every run, then delete
short-window obstructions and fill the remaining quotas. -/
theorem sample_layouts {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100) {n s m : ℕ}
    (h : 300 ≤ δ * n) (f : α → β) (e : β) (K N : ℕ) (hf : ∀ b, (groupSet f b).card = n)
    (S B : Finset (Finset α)) (V : ι → Layout α)
    (hv : ∀ i, RunLayout ⌈δ⁻¹⌉₊ s m (V i)) (hs : 0 < s)
    (hc : sampleCost δ n (Fintype.card β) (Fintype.card ι) s m K N
      (candidates S K).card (candidates B N).card
      (triples S K (fun i ↦ tileSet s m (V i))).card < 1) :
    ∃ T : Finset α, ∃ a : ℕ, 0 < a ∧
      (∀ b, (fibre f T b).card = quota e b a) ∧
      δ * (Fintype.card β * (n : ℝ)) / 2 ≤ T.card ∧
      (T.card : ℝ) ≤ δ * (Fintype.card β * (n : ℝ)) ∧
      (∀ W ∈ S, (T ∩ W).card ≤ K) ∧ (∀ W ∈ B, (T ∩ W).card ≤ N) ∧
      ∀ i, ∃ j < m, tileMark s (V i j) T := by
  have hcost := reserve_cost hl hu h f e K hf V hv hs
  unfold sampleCost at hc
  obtain ⟨T, hq, hc', hS, hB, hr⟩ :=
    sampling f e (allocation δ n) K N (maxDeletions δ n K) S B
      (fun i ↦ tileSet s m (V i)) (fun i ↦ traceMark s m (V i)) required possible
      (draw δ) δ (draw_nn hl.le (by linarith)) (draw_total δ) (draw_dominated δ)
      (lt_of_le_of_lt (add_le_add_left (add_le_add_left (add_le_add_left hcost _) _) _) hc)
  have hg := Fintype.card_pos_iff.mpr (show Nonempty β from ⟨e⟩)
  have hsize := allocation_total hg h
  refine ⟨T, _, (allocation_bounds h).1, hq, ?_, ?_, hS, hB, ?_⟩
  · rw [hc', Nat.cast_mul]; exact hsize.1
  · rw [hc', Nat.cast_mul]; exact hsize.2
  · intro i
    obtain ⟨W, _, hW⟩ := hr i
    exact recover_mark hW

end AuxiliaryPrimes
