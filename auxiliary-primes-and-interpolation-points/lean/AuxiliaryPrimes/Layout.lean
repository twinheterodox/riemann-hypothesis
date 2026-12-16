module

public import AuxiliaryPrimes.Tile

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

variable {α : Type*} [DecidableEq α]

abbrev Layout (α : Type*) := ℕ → ℕ → Cell α

def tileSet (s m : ℕ) (V : Layout α) := (range m).image fun j ↦ tileSites s (V j)

def traceMark (s m : ℕ) (V : Layout α) (W T : Finset α) : Prop :=
  ∃ j ∈ range m, W = tileSites s (V j) ∧ tileMark s (V j) T

def RunLayout (u s m : ℕ) (V : Layout α) : Prop :=
  (↑(range m) : Set ℕ).PairwiseDisjoint (fun j ↦ tileSites s (V j)) ∧
    ∀ j ∈ range m, TileLayout u s (V j)

def tileHits (s m : ℕ) (V : Layout α) (ω : α → Fin 3) :=
  hits (range m) (fun j ↦ tileEvent s (V j)) ω

lemma tile_inj {s m u : ℕ} {V : Layout α} (hv : RunLayout u s m V) (hs : 0 < s) (hu : 0 < u) :
    Set.InjOn (fun j ↦ tileSites s (V j)) ↑(range m) := by
  intro i hi j hj he
  by_contra hn
  have h : Disjoint (tileSites s (V i)) (tileSites s (V j)) := hv.1 hi hj hn
  dsimp only at he
  rw [← he, disjoint_self_iff_empty] at h
  have hcard := tile_size (hv.2 i hi)
  rw [h, card_empty] at hcard
  exact (Nat.mul_pos hs hu).ne hcard

lemma tile_mono {s : ℕ} {V : ℕ → Cell α} {T : Finset α}
    (h : tileMark s V (T ∩ tileSites s V)) : tileMark s V T := by
  intro i hi
  have hs : (V i).sites ⊆ tileSites s V := fun _ hx ↦ mem_biUnion.mpr ⟨i, hi, hx⟩
  have hm := h i hi
  unfold Cell.mark at hm
  rw [inter_assoc, inter_eq_right.mpr hs] at hm
  exact hm

lemma recover_mark {s m : ℕ} {V : Layout α} {T W : Finset α}
    (h : traceMark s m V W (T ∩ W)) : ∃ j < m, tileMark s (V j) T := by
  obtain ⟨j, hj, rfl, hh⟩ := h
  exact ⟨j, mem_range.mp hj, tile_mono hh⟩

variable [Fintype α]

lemma protected_subfamily {s m u J : ℕ} {V : Layout α} (hv : RunLayout u s m V)
    (hs : 0 < s) (hu : 0 < u) {ω : α → Fin 3} (hh : J < (tileHits s m V ω).card) :
    ∃ R ⊆ tileSet s m V, (R : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ W ∈ R, Protected (required ω) (possible ω) (traceMark s m V) W) ∧ J < R.card := by
  classical
  let S := tileHits s m V ω
  have hsub : S ⊆ range m := filter_subset _ _
  refine ⟨S.image fun j ↦ tileSites s (V j), image_mono _ hsub, ?_, ?_, ?_⟩
  · intro W hW T hT hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hW
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
    exact hv.1 (hsub hi) (hsub hj) (fun e ↦ hne (by rw [e]))
  · intro W hW
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hW
    have h : tileEvent s (V i) ω := (mem_filter.mp hi).2
    obtain ⟨he, hp⟩ := tile_protected (hv.2 i (hsub hi)) h
    exact ⟨he, i, hsub hi, rfl, hp⟩
  rw [card_image_of_injOn ((tile_inj hv hs hu).mono (show (S : Set ℕ) ⊆ ↑(range m) from hsub))]
  exact hh

lemma run_failure {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100) {s m : ℕ} {V : Layout α}
    (hv : RunLayout ⌈δ⁻¹⌉₊ s m V) (J : ℕ) :
    mass (draw δ) (fun ω ↦ (tileHits s m V ω).card ≤ J) ≤
      2 ^ J * exp (m * (-((1 / 9 : ℝ) ^ s / 2))) := by
  have h := run_bound hl.le (by linarith : δ ≤ 1) (range m)
    (fun j ↦ tileSites s (V j)) (fun j ↦ tileEvent s (V j)) J hv.1
    (fun j _ ↦ tile_local _ _) (fun j hj ↦ tile_probability hl hu (hv.2 j hj))
  rw [card_range] at h
  exact h

end AuxiliaryPrimes
