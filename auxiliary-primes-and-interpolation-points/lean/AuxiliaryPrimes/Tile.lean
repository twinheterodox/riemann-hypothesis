module

public import AuxiliaryPrimes.Runs

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

/-- A cell and the sites permitted to carry its single mark.
An empty set of permitted sites specifies an empty cell. -/
structure Cell (α : Type*) where
  sites : Finset α
  allowed : Finset α

variable {α : Type*} [DecidableEq α]

def Cell.mark (C : Cell α) (T : Finset α) : Prop :=
  if C.allowed = ∅ then T ∩ C.sites = ∅ else ∃ a ∈ C.allowed, T ∩ C.sites = {a}

def tileSites (s : ℕ) (V : ℕ → Cell α) := (range s).biUnion fun i ↦ (V i).sites

def tileMark (s : ℕ) (V : ℕ → Cell α) (T : Finset α) : Prop :=
  ∀ i ∈ range s, (V i).mark T

def tileEvent (s : ℕ) (V : ℕ → Cell α) (ω : α → Fin 3) : Prop :=
  ∀ i ∈ range s, cellOK (V i).sites (V i).allowed ω

def TileLayout (u s : ℕ) (V : ℕ → Cell α) : Prop :=
  (↑(range s) : Set ℕ).PairwiseDisjoint (fun i ↦ (V i).sites) ∧
    ∀ i ∈ range s, (V i).allowed ⊆ (V i).sites ∧ (V i).sites.card = u ∧
      ((V i).allowed = ∅ ∨ (V i).sites.card / 2 ≤ (V i).allowed.card)

lemma tile_local (s : ℕ) (V : ℕ → Cell α) : DependsOn (tileEvent s V) (tileSites s V) := by
  intro ω ω' h
  exact propext (forall_congr' fun i ↦ forall_congr' fun hi ↦
    Iff.of_eq (cell_local _ _ fun x hx ↦ h x (mem_biUnion.mpr ⟨i, hi, hx⟩)))

lemma tile_size {s u : ℕ} {V : ℕ → Cell α} (hv : TileLayout u s V) :
    (tileSites s V).card = s * u := by
  rw [tileSites, card_biUnion hv.1]
  exact (sum_congr rfl (g := fun _ ↦ u) fun i hi ↦ (hv.2 i hi).2.1).trans
    (by simp)

variable [Fintype α]

lemma tile_probability {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100)
    {s : ℕ} {V : ℕ → Cell α} (hv : TileLayout ⌈δ⁻¹⌉₊ s V) :
    (1 / 9 : ℝ) ^ s ≤ mass (draw δ) (tileEvent s V) := by
  unfold draw tileEvent
  rw [mass_all (label_total δ) (range s) (fun i ↦ (V i).sites)
    (fun i ↦ cellOK (V i).sites (V i).allowed) hv.1 (fun i _ ↦ cell_local _ _)]
  calc
    _ = ∏ _i ∈ range s, (1 / 9 : ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i hi ↦
      cell_probability hl hu (hv.2 i hi).1 (hv.2 i hi).2.1 (hv.2 i hi).2.2

lemma cell_protected {C : Cell α} (hA : C.allowed ⊆ C.sites)
    {ω : α → Fin 3} (h : cellOK C.sites C.allowed ω) : C.mark (required ω) := by
  unfold Cell.mark
  unfold cellOK at h
  split at h <;> rename_i he
  · rw [ite_eq_left he]
    ext x
    simp only [mem_inter, required, mem_selected, notMem_empty, iff_false]
    exact fun hx ↦ (by decide : (0 : Fin 3) ≠ 2) ((h x hx.2).symm.trans hx.1)
  rw [ite_eq_right he]
  obtain ⟨a, ha, hi⟩ := h
  refine ⟨a, ha, ?_⟩
  ext x
  simp only [mem_inter, required, mem_selected, mem_singleton]
  constructor
  · rintro ⟨hx, hm⟩
    by_contra hne
    have hh := hi x hm
    rw [ite_eq_right hne] at hh
    exact (by decide : (2 : Fin 3) ≠ 0) (hx.symm.trans hh)
  rintro rfl
  exact ⟨by simpa using hi x (hA ha), hA ha⟩

lemma tile_protected {s u : ℕ} {V : ℕ → Cell α} (hv : TileLayout u s V)
    {ω : α → Fin 3} (h : tileEvent s V ω) :
    possible ω ∩ tileSites s V = required ω ∩ tileSites s V ∧
    tileMark s V (required ω ∩ tileSites s V) := by
  constructor
  · ext x
    simp only [mem_inter, possible, required, mem_selected]
    by_cases hx : x ∈ tileSites s V
    · obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp hx
      rw [cell_trace (h i hi) x hi']
    simp [hx]
  intro i hi
  have hs : (V i).sites ⊆ tileSites s V := fun _ hx ↦ mem_biUnion.mpr ⟨i, hi, hx⟩
  unfold Cell.mark
  rw [inter_assoc, inter_eq_right.mpr hs]
  exact cell_protected (hv.2 i hi).1 (h i hi)

end AuxiliaryPrimes
