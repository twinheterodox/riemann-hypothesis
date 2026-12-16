module

public import AuxiliaryPrimes.PowerTail

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

open scoped ArithmeticFunction

def summand (κ : ℕ → ℂ) (r : ℕ) [Fact r.Prime] (y : ℝ) (n : ℕ) : ℂ :=
  (Λ n : ℂ) * κ n * (legendreSym r n : ℂ) * ((min 1 (y / n) : ℝ) : ℂ)

def mangoldtSum (Z : ℝ) (κ : ℕ → ℂ) (r : ℕ) [Fact r.Prime] (y : ℝ) :=
  ∑ n ∈ Icc 1 ⌊Z⌋₊, summand κ r y n

lemma norm_legendre (r : ℕ) [Fact r.Prime] (n : ℕ) : ‖(legendreSym r n : ℂ)‖ ≤ 1 := by
  by_cases h : ((n : ℤ) : ZMod r) = 0
  · rw [(legendreSym.eq_zero_iff _ _).mpr h]; simp
  rcases legendreSym.eq_one_or_neg_one r h with hh | hh <;> simp [hh]

lemma norm_term {κ : ℕ → ℂ} (hw : ∀ n, ‖κ n‖ ≤ 1) {y Z : ℝ} (hy : 0 ≤ y)
    (hZ : 1 ≤ Z) (r : ℕ) [Fact r.Prime] {n : ℕ} (hn : n ∈ Icc 1 ⌊Z⌋₊) :
    ‖summand κ r y n‖ ≤ log Z * min 1 (y / n) := by
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hh : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  have hnZ := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith : 0 ≤ Z))
  simp only [summand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ,
    abs_of_nonneg (show 0 ≤ min 1 (y / n) by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (norm_legendre r n)).trans
    ((mul_le_of_le_one_right hΛ (hw n)).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log hh hnZ)))

lemma tail_bound {κ : ℕ → ℂ} (hw : ∀ n, ‖κ n‖ ≤ 1) {y Z : ℝ} (hy : 0 ≤ y)
    (hZ : 1 ≤ Z) (r : ℕ) [Fact r.Prime] :
    ‖∑ n ∈ remainderSet Z, summand κ r y n‖ ≤
      log Z * (1 + log Z / log 2 * √y * (1 + log Z)) := by
  have he : ∑ n ∈ remainderSet Z, summand κ r y n =
      ∑ n ∈ (remainderSet Z).filter (fun n ↦ Λ n ≠ 0), summand κ r y n := by
    symm
    refine sum_subset (filter_subset _ _) fun n hn hn' ↦ ?_
    have hn0 : Λ n = 0 := by by_contra h; exact hn' (mem_filter.mpr ⟨hn, h⟩)
    simp [summand, hn0]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun n hn ↦
    norm_term hw hy hZ r (mem_filter.mp (mem_filter.mp hn).1).1) ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_higher hZ hy) (log_nonneg hZ)

def weights (Z : ℝ) (κ : ℕ → ℂ) (a : ℕ) (i : ↥(oddPrimes Z)) : ℂ :=
  (Λ i.val : ℂ) * κ i.val * (-1 : ℂ) ^ (i.val / 2 * a)

lemma weights_bound {Z : ℝ} (hZ : 1 ≤ Z) {κ : ℕ → ℂ} (hw : ∀ n, ‖κ n‖ ≤ 1)
    (a : ℕ) (i : ↥(oddPrimes Z)) : ‖weights Z κ a i‖ ≤ log Z := by
  have hΛ : 0 ≤ Λ i.val := ArithmeticFunction.vonMangoldt_nonneg
  have hh : 0 < (i.val : ℝ) := Nat.cast_pos.mpr ((primeModuli Z).prime i).pos
  simp only [weights, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ,
    norm_pow, norm_neg, norm_one, one_pow, mul_one]
  exact (mul_le_of_le_one_right hΛ (hw _)).trans
    (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log hh (oddPrimes_le (by linarith) i)))

lemma split_mangoldt (Z : ℝ) (κ : ℕ → ℂ) (r : ℕ) [Fact r.Prime] (hr : r ≠ 2) (y : ℝ) :
    mangoldtSum Z κ r y =
      smooth (primeModuli Z) (weights Z κ (r / 2 % 2)) r y +
        ∑ n ∈ remainderSet Z, summand κ r y n := by
  have he : (∑ p ∈ oddPrimes Z, summand κ r y p) =
      smooth (primeModuli Z) (weights Z κ (r / 2 % 2)) r y := by
    rw [← sum_attach, smooth, polynomial]
    refine sum_congr rfl fun i _ ↦ ?_
    let : Fact i.val.Prime := ⟨(primeModuli Z).prime i⟩
    have h := legendreSym.quadratic_reciprocity' (p := i.val) ((primeModuli Z).odd i) hr
    rw [Nat.mul_comm, pow_mul, neg_one_pow_eq_pow_mod_two (R := ℤ) (r / 2), ← pow_mul,
      Nat.mul_comm] at h
    simp only [summand, h, weights, symbol, primeModuli, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Complex.ofReal_intCast]
    ring
  rw [← he, oddPrimes, remainderSet, sum_filter_add_sum_filter_not]
  rfl

end AuxiliaryPrimes
