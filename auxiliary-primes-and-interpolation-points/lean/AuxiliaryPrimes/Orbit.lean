module

public import AuxiliaryPrimes.Counting
public import AuxiliaryPrimes.Layout

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

variable {α : Type*} [DecidableEq α] [AddCommGroup α]

def stepAt (a v : α) (b j : ℕ) := a + (b + j) • v

def orbitCell (a v : α) (u b i : ℕ) : Cell α where
  sites := (range u).image (stepAt a v (b + i * u))
  allowed := if i % 2 = 0 then ∅ else
    ((range u).filter fun j ↦ (b + i * u + j) % 2 = 0).image (stepAt a v (b + i * u))

def orbitRun (a v : α) (u s k : ℕ) : Layout α :=
  fun j ↦ orbitCell a v u ((k + j) % (addOrderOf v / (s * u)) * (s * u))

omit [DecidableEq α] in
lemma orbit_unique (a v : α) {i j : ℕ} (hi : i < addOrderOf v) (hj : j < addOrderOf v)
    (h : a + i • v = a + j • v) : i = j :=
  nsmul_injOn_Iio_addOrderOf hi hj (add_left_cancel h)

lemma block_lt {i j u m : ℕ} (hi : i < m) (hj : j < u) : i * u + j < m * u := by
  exact (Nat.add_lt_add_left hj (i * u)).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right u hi)

lemma block_eq {i j b c u : ℕ} (hb : b < u) (hc : c < u)
    (h : i * u + b = j * u + c) : i = j := by
  rcases lt_trichotomy i j with hl | he | hg
  · have := block_lt hl hb; omega
  · exact he
  · have := block_lt hg hc; omega

lemma parity_sites (u b : ℕ) :
    u / 2 ≤ ((range u).filter fun j ↦ (b + j) % 2 = 0).card := by
  let f (j : ℕ) := 2 * j + b % 2
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  have hs : (range (u / 2)).image f ⊆ (range u).filter fun j ↦ (b + j) % 2 = 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_filter, mem_range]
    unfold f
    omega
  have hh := card_le_card hs
  rw [card_image_of_injective _ hf, card_range] at hh
  exact hh

lemma orbit_layout (a v : α) (s u b : ℕ) (h : b + s * u ≤ addOrderOf v) :
    TileLayout u s (orbitCell a v u b) := by
  have hb (i j : ℕ) (hi : i ∈ range s) (hj : j ∈ range u) :
      b + i * u + j < addOrderOf v := by
    rw [add_assoc]
    exact (Nat.add_lt_add_left (block_lt (mem_range.mp hi) (mem_range.mp hj)) _).trans_le h
  constructor
  · intro i hi k hk hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨l, hl, he⟩ := mem_image.mp hx'
    have hh := orbit_unique a v (hb _ _ hk hl) (hb _ _ hi hj) he
    exact hne (block_eq (mem_range.mp hj) (mem_range.mp hl) (by omega))
  intro i hi
  have hinj : Set.InjOn (stepAt a v (b + i * u)) ↑(range u) := by
    intro j hj l hl he
    exact Nat.add_left_cancel (orbit_unique a v (hb _ _ hi hj) (hb _ _ hi hl) he)
  simp only [orbitCell, card_image_of_injOn hinj, card_range]
  split
  · exact ⟨empty_subset _, trivial, .inl rfl⟩
  · refine ⟨image_mono _ (filter_subset _ _), trivial, .inr ?_⟩
    rw [card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))]
    exact parity_sites _ _

lemma tile_within {a v x : α} {s u b : ℕ} (h : x ∈ tileSites s (orbitCell a v u b)) :
    ∃ j < s * u, stepAt a v b j = x := by
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  exact ⟨i * u + j, block_lt (mem_range.mp hi) (mem_range.mp hj), by simp [stepAt, add_assoc]⟩

lemma orbit_run_layout (a v : α) {s u k m : ℕ} (hm : m ≤ addOrderOf v / (s * u)) :
    RunLayout u s m (orbitRun a v u s k) := by
  let l := s * u
  let q := addOrderOf v / l
  let t (j : ℕ) := (k + j) % q
  have hend (j : ℕ) (hj : j ∈ range m) : t j * l + l ≤ addOrderOf v := by
    have hq : 0 < q := (Nat.zero_le _).trans_lt ((mem_range.mp hj).trans_le hm)
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right l (Nat.mod_lt (k + j) hq)).trans (Nat.div_mul_le_self _ _)
  refine ⟨?_, fun j hj ↦ orbit_layout _ _ _ _ _ (hend j hj)⟩
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨b, hb, rfl⟩ := tile_within hx
  obtain ⟨c, hc, he⟩ := tile_within hx'
  have h1 : t i * l + b < addOrderOf v := (Nat.add_lt_add_left hb _).trans_le (hend i hi)
  have h2 : t j * l + c < addOrderOf v := (Nat.add_lt_add_left hc _).trans_le (hend j hj)
  have he' : t i = t j := block_eq hb hc (orbit_unique a v h1 h2 he.symm)
  have he'' : i ≡ j [MOD q] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl k) he'
  exact hne (he''.eq_of_lt_of_lt ((mem_range.mp hi).trans_le hm) ((mem_range.mp hj).trans_le hm))

end AuxiliaryPrimes
