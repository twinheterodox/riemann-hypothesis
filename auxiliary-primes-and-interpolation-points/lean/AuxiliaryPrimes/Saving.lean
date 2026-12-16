module

public import AuxiliaryPrimes.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real
variable {α : Type*} [Fintype α]

theorem double_le (k : ℕ) : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * (k : ℝ)) ^ k := by
  induction k with
  | zero => simp [Nat.doubleFactorial]
  | succ k ih =>
    rw [Nat.mul_succ,show 2 * k + 2 - 1 = 2 * k + 1 by omega,Nat.doubleFactorial_add_one,
      Nat.cast_mul,pow_succ']
    push_cast
    exact mul_le_mul (by linarith) (ih.trans (pow_le_pow_left₀ (by positivity)
      (by linarith) _)) (by positivity) (by positivity)

/-- The power saving uses separate bounds on the diagonal base and on the
period length. The lower and upper logarithmic constraints are on the same k. -/
theorem saving (U k : ℕ) (Z Y c γ : ℝ) (A : Test α) (hu : 1 ≤ (U : ℝ))
    (hz : 0 < Z) (hy : 0 < Y) (hγ : γ ≤ 1 / 8) (hh : 1 ≤ A.H)
    (hb : (∑ i, ‖A.b i‖) ≤ Z ^ 2)
    (hs : 2 * k * (∑ i, ‖A.b i‖ ^ 2) / A.H ^ 2 ≤ Y ^ (-c))
    (hl : 2 * γ * log U ≤ c * k * log Y) (hr : 6 * k * log Z ≤ 3 / 8 * log U) :
    budget U k Z A ≤ 2 * (U : ℝ) ^ (1 - 2 * γ) := by
  have hu' : 0 < (U : ℝ) := by linarith
  have hh' := A.hpos
  have hD : (U : ℝ)*(Y^(-c))^k ≤ (U : ℝ)^(1-2*γ) := by
    rw [← rpow_mul_natCast hy.le,rpow_def_of_pos hy,rpow_def_of_pos hu',
      show (U : ℝ)*exp (log Y * (-c * k)) = exp (log U + log Y * (-c * k)) by
        rw [exp_add,exp_log hu'],exp_le_exp]
    linarith
  have hR : Z^(6*k) ≤ (U : ℝ)^(1-2*γ) := by
    apply le_trans _ (rpow_le_rpow_of_exponent_le hu (by linarith : (3 : ℝ)/8 ≤ 1-2*γ))
    rw [← rpow_natCast,rpow_def_of_pos hz,rpow_def_of_pos hu',exp_le_exp]
    push_cast
    linarith
  unfold budget
  rw [add_div,two_mul ((U : ℝ)^(1-2*γ))]
  apply add_le_add
  · apply le_trans _ hD
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs k) hu'.le)
    calc
      _ ≤ U * (2*(k : ℝ))^k * (∑ i, ‖A.b i‖ ^ 2) ^ k / A.H ^ (2*k) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (double_le k) hu'.le)
            (by positivity)) (by positivity)
      _ = _ := by rw [div_pow,mul_pow,pow_mul];ring
  · apply le_trans _ hR
    apply le_trans (div_le_self (by positivity) (one_le_pow₀ hh))
    calc
      _ ≤ Z^(2*k) * (Z^2)^(2*k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
      _ = _ := by rw [← pow_mul,← pow_add];congr 1;omega

theorem power_exceptions (D : Moduli α) {ι : Type*} (U k : ℕ) (Z Y c γ : ℝ)
    (I : Finset ι) (A : ι → Test α) (hp : ∀ i, (D.p i : ℝ) ≤ Z)
    (hu : 1 ≤ (U : ℝ)) (hz : 0 < Z) (hy : 0 < Y) (hγ : γ ≤ 1 / 8)
    (hh : ∀ j ∈ I, 1 ≤ (A j).H)
    (hb : ∀ j ∈ I, (∑ i, ‖(A j).b i‖) ≤ Z ^ 2)
    (hs : ∀ j ∈ I, 2 * k * (∑ i, ‖(A j).b i‖ ^ 2) / (A j).H ^ 2 ≤ Y ^ (-c))
    (hl : 2 * γ * log U ≤ c * k * log Y) (hr : 6 * k * log Z ≤ 3 / 8 * log U)
    (hi : (I.card : ℝ) ≤ (U : ℝ) ^ γ) :
    ((I.biUnion fun i ↦ bad D U (A i)).card : ℝ) ≤ 2 * (U : ℝ) ^ (1 - γ) := by
  apply (exceptional D U k Z hz.le hp I A).trans
  apply (sum_le_sum (fun j hj ↦ saving U k Z Y c γ (A j) hu hz hy hγ
    (hh j hj) (hb j hj) (hs j hj) hl hr)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 2*(U : ℝ)^(1-2*γ))).trans
  rw [mul_left_comm,← rpow_add (by linarith : 0 < (U : ℝ)),
    show γ + (1-2*γ) = 1-γ by ring]

end AuxiliaryPrimes
