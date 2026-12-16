module

public import AuxiliaryPrimes.Orbit

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

lemma wrap_index {d l k m j x : ℕ} (hl : 0 < l) (hk : k < d / l)
    (hm : m ≤ d / l) (hj : j < m) (hx : x < l) :
    ∃ b < (m + 4) * l, k * l + b = (k + j) % (d / l) * l + x ∨
      k * l + b = (k + j) % (d / l) * l + x + d := by
  let q := d / l
  have h0 := block_lt hj hx
  have h1 : d % l < l := Nat.mod_lt _ hl
  have h2 := Nat.mod_add_div d l
  rw [Nat.mul_comm l (d / l)] at h2
  rw [Nat.add_mul, Nat.add_mod_eq_sub, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (hj.trans_le hm)]
  split
  · refine ⟨j * l + x, by omega, .inl ?_⟩
    rw [Nat.sub_zero, Nat.add_mul, add_assoc]
  · rename_i h
    refine ⟨j * l + x + d % l, by omega, .inr ?_⟩
    have ha : (k + j - q) * l + q * l = k * l + j * l := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_not_gt h), Nat.add_mul]
    unfold q at ha
    omega

variable {α : Type*} [DecidableEq α] [AddCommGroup α]

lemma run_window (a v : α) {s u m k : ℕ} (hl : 0 < s * u)
    (hk : k < addOrderOf v / (s * u)) (hm : m ≤ addOrderOf v / (s * u)) :
    (tileSet s m (orbitRun a v u s k)).biUnion id ⊆
      window (a + (k * (s * u)) • v) v ((m + 4) * (s * u)) := by
  intro x hx
  obtain ⟨W, hw, hx⟩ := mem_biUnion.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
  obtain ⟨y, hy, rfl⟩ := tile_within hx
  obtain ⟨b, hb, he⟩ := wrap_index hl hk hm (mem_range.mp hj) hy
  refine mem_image.mpr ⟨b, mem_range.mpr hb, ?_⟩
  unfold stepAt
  rw [add_assoc, ← add_nsmul]
  rcases he with h | h
  · rw [h]
  rw [h, add_nsmul, addOrderOf_nsmul_eq_zero, add_zero]

variable (α) [Fintype α]

def runIndices (d l : ℕ) : Finset (α × α × ℕ) :=
  ((univ : Finset α) ×ˢ (univ : Finset α) ×ˢ range (Fintype.card α)).filter
    fun p ↦ d ≤ addOrderOf p.2.1 ∧ p.2.2 < addOrderOf p.2.1 / l

omit [DecidableEq α] in
lemma run_count (d l : ℕ) : Fintype.card ↥(runIndices α d l) ≤ Fintype.card α ^ 3 := by
  rw [Fintype.card_coe]
  apply (card_filter_le _ _).trans
  simp [pow_succ, mul_assoc]

variable {α}

omit [DecidableEq α] in
lemma mem_run {a v : α} {k d l : ℕ} (hv : d ≤ addOrderOf v) (hk : k < addOrderOf v / l) :
    (a, v, k) ∈ runIndices α d l :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr
    ⟨mem_univ _, mem_range.mpr (hk.trans_le ((Nat.div_le_self _ _).trans addOrderOf_le_card_univ))⟩⟩, hv, hk⟩

def indexedRun (d u s : ℕ) (i : ↥(runIndices α d (s * u))) :=
  orbitRun i.val.1 i.val.2.1 u s i.val.2.2

lemma indexed_layout {d u s m : ℕ} (hl : 0 < s * u) (hm : m * (s * u) ≤ d)
    (i : ↥(runIndices α d (s * u))) : RunLayout u s m (indexedRun d u s i) :=
  orbit_run_layout _ _ ((Nat.le_div_iff_mul_le hl).mpr (hm.trans (mem_filter.mp i.property).2.1))

lemma indexed_window {d u s m : ℕ} (hl : 0 < s * u) (hm : m * (s * u) ≤ d)
    (i : ↥(runIndices α d (s * u))) :
    ∃ W ∈ windows α ((m + 4) * (s * u)), (tileSet s m (indexedRun d u s i)).biUnion id ⊆ W := by
  obtain ⟨h, hk⟩ := (mem_filter.mp i.property).2
  let a := i.val.1
  let v := i.val.2.1
  let k := i.val.2.2
  refine ⟨_, mem_image.mpr ⟨(a + (k * (s * u)) • v, v), mem_univ _, rfl⟩, ?_⟩
  exact run_window a v hl hk ((Nat.le_div_iff_mul_le hl).mpr (hm.trans h))

end AuxiliaryPrimes
