module

public import ThreeSimplifications.PrimeBound

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset

variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (D : PrimeData Γ)

theorem local_norm_le (χ : AddChar Γ ℂ) {n : ℕ} (hn : n ∈ D.P) : ‖A D χ n‖ ≤ 1 := by
  have hc : 0 < ((D.localSet n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (D.nonempty n hn)
  rw [A, norm_div, Complex.norm_natCast, div_le_iff₀ hc, one_mul]
  apply le_trans (norm_sum_le _ _)
  simp [AddChar.norm_apply]

theorem character_log_bound (χ : AddChar Γ ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖G D χ x‖ ≤ x * (2 * Real.log x + ‖D.center χ‖) := by
  have hx₀ := zero_le_one.trans hx
  have hs : ‖∑ n ∈ D.P, A D χ n * ((Λ n * max (x / n - 1) 0 : ℝ) : ℂ)‖ ≤
      x * Real.log x := by
    apply le_trans (norm_sum_le _ _)
    apply le_trans _ (smoothed_upper D hx)
    apply sum_le_sum
    intro n hn
    have h : 0 ≤ Λ n * max (x / n - 1) 0 :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
    exact mul_le_of_le_one_left h (local_norm_le D χ hn)
  classical
  have ht : ‖if χ = 0 then ((x * Real.log x : ℝ) : ℂ) else 0‖ ≤ x * Real.log x := by
    have h := mul_nonneg hx₀ (Real.log_nonneg hx)
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
    · simpa using h
  rw [G]
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (norm_add_le _ _) ht)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀]
  linarith

theorem retained_sum_bound (B : Finset (AddChar Γ ℂ)) {x : ℝ} (hx : 1 ≤ x) :
    ∑ χ ∈ B, ‖G D χ x‖ ≤
      (4 * B.card + ∑ χ ∈ B, ‖D.center χ‖) * x * Real.sqrt x := by
  have hx₀ := zero_lt_one.trans_le hx
  have ht : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hlog : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx₀)
    rw [Real.log_sqrt hx₀.le] at h
    linarith
  have hs : ∀ χ, ‖G D χ x‖ ≤ (4 + ‖D.center χ‖) * x * Real.sqrt x := by
    intro χ
    apply (character_log_bound D χ hx).trans
    rw [mul_comm _ x, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx₀.le
    linarith [le_mul_of_one_le_right (norm_nonneg (D.center χ)) ht]
  apply le_trans (sum_le_sum fun χ (_ : χ ∈ B) ↦ hs χ)
  rw [← sum_mul, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm _ (4 : ℝ)]

end ThreeSimplifications
