module

public import ThreeSimplifications.Primes
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset

variable {Γ : Type*} [AddCommGroup Γ] (D : PrimeData Γ)

/-- Chebyshev's bound applies even if the finite cutoff omits primes. -/
theorem psi_upper {x : ℝ} (hx : 0 ≤ x) : psi D x ≤ (Real.log 4 + 4) * x := by
  apply le_trans _ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi_eq_sum_Icc, psi, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (mem_filter.mp hn).2⟩
  exact fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

theorem ramp_le_multiples {x : ℝ} (n : ℕ) (hn : 0 < n) :
    max (x / n - 1) 0 ≤ (((Icc 1 ⌊x⌋₊).filter (n ∣ ·)).card : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (Icc 1 ⌊x / n⌋₊).card ≤ ((Icc 1 ⌊x⌋₊).filter (n ∣ ·)).card := by
    apply card_le_card_of_injOn (fun i ↦ i * n)
    · intro i hi
      obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hi₁ hn, Nat.le_floor ?_⟩, dvd_mul_left n i⟩
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hn').mp (Nat.le_floor_iff (by
        by_contra! hneg
        rw [Nat.floor_of_nonpos hneg.le] at hi₂
        omega) |>.mp hi₂)
    exact fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_right hn he
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  apply max_le _ (by positivity)
  have h' : (⌊x / n⌋₊ : ℝ) ≤ (((Icc 1 ⌊x⌋₊).filter (n ∣ ·)).card : ℝ) := by exact_mod_cast h
  exact le_trans (by linarith [Nat.lt_floor_add_one (x / n)]) h'

/-- Double counting divisors gives a uniform bound on the smoothed
Mangoldt sum using the exact identity for the logarithm. -/
theorem smoothed_upper {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ D.P, Λ n * max (x / n - 1) 0 ≤ x * Real.log x := by
  let S := Icc 1 ⌊x⌋₊
  have hΛ (n : ℕ) : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  calc
    _ ≤ ∑ n ∈ D.P, ∑ i ∈ S, if n ∣ i then Λ n else 0 := by
      apply sum_le_sum
      intro n hn
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ramp_le_multiples _ (D.positive n hn)) (hΛ n)
    _ ≤ ∑ _i ∈ S, Real.log x := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
      have hi₀ : 0 < i := hi₁
      have hi' : (0 : ℝ) < i := by exact_mod_cast hi₀
      apply le_trans _ (Real.log_le_log hi' ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hi₂))
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun n hn ↦ Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2, hi₀.ne'⟩
      exact fun n _ _ ↦ hΛ n
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, show S.card = ⌊x⌋₊ by simp [S]]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hx)

end ThreeSimplifications
