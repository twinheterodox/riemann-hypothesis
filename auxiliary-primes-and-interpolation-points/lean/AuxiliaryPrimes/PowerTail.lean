module

public import AuxiliaryPrimes.PrimeGrid

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

open scoped ArithmeticFunction

def higherPairs (Z : ℝ) : Finset (ℕ × ℕ) :=
  Icc 1 ⌊Z⌋₊ ×ˢ Icc 2 ⌊log Z / log 2⌋₊

def remainderSet (Z : ℝ) := (Icc 1 ⌊Z⌋₊).filter fun n ↦ ¬(n.Prime ∧ n ≠ 2)

lemma higher_cover {Z : ℝ} (hz : 0 ≤ Z) :
    (remainderSet Z).filter (fun n ↦ Λ n ≠ 0) ⊆
      insert 2 ((higherPairs Z).image fun a ↦ a.1 ^ a.2) := by
  intro n hn
  obtain ⟨hn', hΛ⟩ := mem_filter.mp hn
  obtain ⟨hn'', ho⟩ := mem_filter.mp hn'
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  by_cases hk1 : k = 1
  · simp only [hk1, pow_one] at ho ⊢
    exact mem_insert.mpr (.inl (by by_contra h; exact ho ⟨hp, h⟩))
  have hz' := (mem_Icc.mp hn'').2
  refine mem_insert.mpr (.inr (mem_image.mpr ⟨(p, k), mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp.pos, (Nat.le_self_pow hk.ne' p).trans hz'⟩,
      mem_Icc.mpr ⟨by dsimp; omega, Nat.le_floor ?_⟩⟩, rfl⟩))
  have ht : 0 < log 2 := log_pos (by norm_num)
  apply (le_div_iff₀ ht).mpr
  change (k : ℝ) * log 2 ≤ log Z
  rw [← log_pow]
  apply log_le_log (by positivity)
  have ha : (2 : ℕ) ^ k ≤ ⌊Z⌋₊ := (Nat.pow_le_pow_left hp.two_le k).trans hz'
  exact le_trans (by exact_mod_cast ha : (2 : ℝ) ^ k ≤ (⌊Z⌋₊ : ℝ)) (Nat.floor_le hz)

lemma higher_weight {y : ℝ} (hy : 0 ≤ y) (p k : ℕ) (hk : 2 ≤ k) :
    min 1 (y / (↑(p ^ k) : ℝ)) ≤ √y * (p : ℝ)⁻¹ := by
  by_cases hp : p = 0
  · simp [hp, show k ≠ 0 by omega]
  have hp' : (0 : ℝ) < p := by positivity
  have ha : (p : ℝ) ^ 2 ≤ ↑(p ^ k) := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < p) hk
  rw [← div_eq_mul_inv]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, sq_sqrt hy]
  exact (weight_sq (by positivity)).trans (div_le_div_of_nonneg_left hy (by positivity) ha)

lemma sum_higher {Z y : ℝ} (hZ : 1 ≤ Z) (hy : 0 ≤ y) :
    ∑ n ∈ (remainderSet Z).filter (fun n ↦ Λ n ≠ 0), min 1 (y / n) ≤
      1 + log Z / log 2 * √y * (1 + log Z) := by
  have hz : 0 ≤ Z := by linarith
  let f (n : ℕ) := min 1 (y / n)
  have hf (n) : 0 ≤ f n := by unfold f; positivity
  let S := (higherPairs Z).image fun a ↦ a.1 ^ a.2
  calc
    _ ≤ ∑ n ∈ insert 2 S, f n :=
      sum_le_sum_of_subset_of_nonneg (higher_cover hz) fun n _ _ ↦ hf n
    _ ≤ 1 + ∑ n ∈ S, f n := by
      by_cases h : 2 ∈ S
      · rw [insert_eq_of_mem h]; linarith
      rw [sum_insert h]
      exact add_le_add_left (min_le_left _ _) _
    _ ≤ 1 + ∑ a ∈ higherPairs Z, f (a.1 ^ a.2) := by
      exact add_le_add_right (sum_image_le_of_nonneg fun n _ ↦ hf n) _
    _ ≤ 1 + ∑ a ∈ higherPairs Z, √y * (a.1 : ℝ)⁻¹ := by
      refine add_le_add_right (sum_le_sum fun a ha ↦ ?_) _
      exact higher_weight hy _ _ (mem_Icc.mp (mem_product.mp ha).2).1
    _ ≤ _ := by
      rw [higherPairs, sum_product]
      simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← mul_assoc]
      have hL : 0 ≤ log Z := log_nonneg hZ
      have hK : ((Icc 2 ⌊log Z / log 2⌋₊).card : ℝ) ≤ log Z / log 2 := by
        rw [Nat.card_Icc]
        exact (Nat.cast_le.mpr (show ⌊log Z / log 2⌋₊ + 1 - 2 ≤ ⌊log Z / log 2⌋₊ by omega)).trans
          (Nat.floor_le (by positivity))
      have hsum := harmonic_sum hZ
      gcongr

end AuxiliaryPrimes
