module

public import AuxiliaryPrimes.Wrap
public import AuxiliaryPrimes.Sample

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

def geometryCost (δ : ℝ) (n g M s m K N L G : ℕ) : ℝ :=
  reserveCost δ n g (M ^ 3) s m K +
    (M : ℝ) ^ 2 * (1 + 1 : ℝ) ^ L * δ ^ (K + 1) / (maxDeletions δ n K + 1 : ℝ) +
    (M : ℝ) ^ 2 * G.choose (N + 1) * δ ^ (N + 1) +
    (M : ℝ) ^ 2 * ((G : ℝ) * M * L * (1 + 1 : ℝ) ^ L) ^ 3 * δ ^ (3 * (K + 1))

variable {α β : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]

lemma indexed_triples (K L : ℕ) {u s m d : ℕ} (hl : 0 < s * u) (hm : m * (s * u) ≤ d) :
    let G := (m + 4) * (s * u)
    (triples (windows α L) K (fun i ↦ tileSet s m (indexedRun d u s i))).card ≤
      Fintype.card α ^ 2 * (G * Fintype.card α * L * 2 ^ L) ^ 3 := by
  intro G
  refine (triples_count _ (indexed_window hl hm)
    (t := G * Fintype.card α * L * 2 ^ L) ?_).trans (Nat.mul_le_mul_right _ (windows_card _ G))
  intro W hw
  apply (meeting_bound W L K).trans
  have h : W.card ≤ G := window_size hw
  gcongr

lemma geometry_bound {δ : ℝ} (hδ : 0 < δ) (n g K N L : ℕ) {u s m d : ℕ}
    (hl : 0 < s * u) (hm : m * (s * u) ≤ d) :
    let G := (m + 4) * (s * u)
    sampleCost δ n g (Fintype.card ↥(runIndices α d (s * u))) s m K N
      (candidates (windows α L) K).card (candidates (windows α G) N).card
      (triples (windows α L) K (fun i ↦ tileSet s m (indexedRun d u s i))).card ≤
      geometryCost δ n g (Fintype.card α) s m K N L G := by
  intro G
  have h1 : ((candidates (windows α L) K).card : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 * 2 ^ L := by
    exact_mod_cast (windows_count (α := α) L K).trans
      (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow L (K + 1)))
  have h2 : ((candidates (windows α G) N).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ 2 * G.choose (N + 1) := by exact_mod_cast windows_count (α := α) G N
  have h3 : ((triples (windows α L) K (fun i ↦ tileSet s m (indexedRun d u s i))).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ 2 * ((G : ℝ) * Fintype.card α * L * 2 ^ L) ^ 3 := by
    exact_mod_cast indexed_triples (α := α) K L hl hm
  have h4 := run_count α d (s * u)
  unfold sampleCost geometryCost reserveCost
  rw [one_add_one_eq_two]
  gcongr

def Spaced (T : Finset α) (d u s m K N L : ℕ) : Prop :=
  ∀ a v : α, d ≤ addOrderOf v →
    (T ∩ window a v L).card ≤ K ∧
    (T ∩ window a v ((m + 4) * (s * u))).card ≤ N ∧
    ∀ k < addOrderOf v / (s * u), ∃ j < m, tileMark s (orbitRun a v u s k j) T

variable [Fintype β] [DecidableEq β]

theorem finite_orbits {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100) {n s m d : ℕ}
    (h : 300 ≤ δ * n) (f : α → β) (e : β) (K N L : ℕ) (hf : ∀ b, (groupSet f b).card = n)
    (hs : 0 < s) (hm : m * (s * ⌈δ⁻¹⌉₊) ≤ d)
    (hc : geometryCost δ n (Fintype.card β) (Fintype.card α) s m K N L
      ((m + 4) * (s * ⌈δ⁻¹⌉₊)) < 1) :
    ∃ T : Finset α, ∃ a : ℕ, 0 < a ∧
      (∀ b, (fibre f T b).card = quota e b a) ∧
      δ * (Fintype.card β * (n : ℝ)) / 2 ≤ T.card ∧
      (T.card : ℝ) ≤ δ * (Fintype.card β * (n : ℝ)) ∧
      Spaced T d ⌈δ⁻¹⌉₊ s m K N L := by
  let u := ⌈δ⁻¹⌉₊
  have hsu : 0 < s * u := Nat.mul_pos hs (Nat.ceil_pos.mpr (inv_pos.mpr hl))
  obtain ⟨T, a, ha, hq, ht, ht', hS, hB, hr⟩ :=
    sample_layouts hl hu h f e K N hf (windows α L) (windows α ((m + 4) * (s * u)))
      (indexedRun d u s) (indexed_layout hsu hm) hs
      ((geometry_bound (α := α) hl n _ K N L hsu hm).trans_lt hc)
  refine ⟨T, a, ha, hq, ht, ht', fun b v hv ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hS _ (mem_image.mpr ⟨(b, v), mem_univ _, rfl⟩)
  · exact hB _ (mem_image.mpr ⟨(b, v), mem_univ _, rfl⟩)
  · exact fun k hk ↦ hr ⟨(b, v, k), mem_run hv hk⟩

end AuxiliaryPrimes
