module

public import AuxiliaryPrimes.Uniform
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

def oddPrimes (Z : ℝ) : Finset ℕ := (Icc 1 ⌊Z⌋₊).filter fun p ↦ p.Prime ∧ p ≠ 2

def primeModuli (Z : ℝ) : Moduli ↥(oddPrimes Z) where
  p := Subtype.val
  prime i := (mem_filter.mp i.property).2.1
  odd i := (mem_filter.mp i.property).2.2
  inj := Subtype.val_injective

lemma oddPrimes_le {Z : ℝ} (hz : 0 ≤ Z) (i : ↥(oddPrimes Z)) : ((primeModuli Z).p i : ℝ) ≤ Z := by
  have h := (mem_Icc.mp (mem_filter.mp i.property).1).2
  exact le_trans (Nat.cast_le.mpr h) (Nat.floor_le hz)

lemma harmonic_sum {Z : ℝ} (hZ : 1 ≤ Z) :
    ∑ n ∈ Icc 1 ⌊Z⌋₊, (n : ℝ)⁻¹ ≤ 1 + log Z := by
  have h := harmonic_floor_le_one_add_log Z hZ
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simpa only [Rat.cast_inv, Rat.cast_natCast] using h

lemma weight_sq {x : ℝ} (hx : 0 ≤ x) : min 1 x ^ 2 ≤ x := by
  have hm : 0 ≤ min 1 x := by positivity
  exact (pow_two _).le.trans <| (mul_le_of_le_one_left hm (min_le_left _ _)).trans
    (min_le_right _ _)

variable {α : Type*} [Fintype α] (D : Moduli α) {Z : ℝ}

lemma primes_subset (hp : ∀ i, (D.p i : ℝ) ≤ Z) :
    univ.image D.p ⊆ Icc 1 ⌊Z⌋₊ := by
  rintro _ hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact mem_Icc.mpr ⟨(D.prime i).pos, Nat.le_floor (hp i)⟩

lemma moduli_card (hp : ∀ i, (D.p i : ℝ) ≤ Z) (hz : 0 ≤ Z) :
    (Fintype.card α : ℝ) ≤ Z := by
  have h := card_le_card (primes_subset D hp)
  rw [card_image_of_injective _ D.inj, card_univ, Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hz)

lemma grid_card (hp : ∀ i, (D.p i : ℝ) ≤ Z) (hz : 0 ≤ Z) (Y X : ℝ) :
    ((grid D Y X).card : ℝ) ≤ Z + 2 := by
  have h : (grid D Y X).card ≤ Fintype.card α + 1 + 1 := by
    unfold grid
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_filter_le _ _).trans (card_image_le.trans card_univ.le)
  exact (Nat.cast_le.mpr h).trans (by push_cast; linarith [moduli_card D hp hz])

lemma grid_lower {Y X y : ℝ} (hYX : Y ≤ X) (hy : y ∈ grid D Y X) : Y ≤ y := by
  simp only [grid, mem_insert, mem_filter] at hy
  rcases hy with rfl | rfl | h
  · exact le_rfl
  · exact hYX
  · exact h.2.1

omit [Fintype α] in
lemma norm_testAt (w : α → ℂ) (s y : ℝ) (hy : 0 ≤ y) (i : α) :
    ‖(testAt D w s y).b i‖ = ‖w i‖ * min 1 (y / D.p i) := by
  simp only [testAt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ min 1 (y / D.p i) by positivity)]

lemma coeff_one (w : α → ℂ) (s y : ℝ) (hy : 0 ≤ y) (hp : ∀ i, (D.p i : ℝ) ≤ Z)
    (hZ : 1 ≤ Z) (hw : ∀ i, ‖w i‖ ≤ log Z) :
    ∑ i, ‖(testAt D w s y).b i‖ ≤ Z ^ 2 := by
  have hz : 0 ≤ Z := by linarith
  calc
    _ ≤ ∑ _i : α, Z := sum_le_sum fun i _ ↦ by
      rw [norm_testAt D w s y hy i]
      exact (mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)).trans
        ((hw i).trans (by linarith [log_le_sub_one_of_pos (show 0 < Z by linarith)]))
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (moduli_card D hp hz) hz

lemma coeff_two (w : α → ℂ) (s y : ℝ) (hy : 0 ≤ y) (hp : ∀ i, (D.p i : ℝ) ≤ Z)
    (hZ : 1 ≤ Z) (hw : ∀ i, ‖w i‖ ≤ log Z) :
    ∑ i, ‖(testAt D w s y).b i‖ ^ 2 ≤ (log Z) ^ 2 * y * (1 + log Z) := by
  calc
    _ ≤ ∑ i, (log Z) ^ 2 * y * (D.p i : ℝ)⁻¹ := sum_le_sum fun i _ ↦ by
      rw [norm_testAt D w s y hy i, mul_pow, mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2)
        (weight_sq (by positivity)) (by positivity) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, ← sum_image (f := fun n : ℕ ↦ (n : ℝ)⁻¹) D.inj.injOn]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (primes_subset D hp)
          (fun _ _ _ ↦ by positivity)).trans (harmonic_sum hZ)) (by positivity)

end AuxiliaryPrimes
