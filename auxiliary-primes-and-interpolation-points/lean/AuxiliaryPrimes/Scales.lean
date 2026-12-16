module

public import AuxiliaryPrimes.PrimeGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real Filter

lemma log_absorb (A b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, A * (log x) ^ b ≤ x ^ c := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b hc).const_mul_left A).bound
    (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (0 : ℝ)] with x h hx
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (rpow_nonneg hx c)] at h
  exact (le_abs_self _).trans h

lemma choose_order {U : ℕ} {Z Y D c γ : ℝ}
    (hD : 1 ≤ D) (hc : 0 < c) (hγ : γ ≤ c / (64 * D))
    (hz : 1 ≤ log Z) (he : log Z = D * log Y) (hu : 32 * log Z ≤ log U) :
    ∃ k : ℕ, (k : ℝ) ≤ log U ∧ 2 * γ * log U ≤ c * k * log Y ∧
      6 * k * log Z ≤ 3 / 8 * log U := by
  have hZ : 0 < log Z := by linarith
  have hD' : 0 < D := by linarith
  have hu' : 0 ≤ log U := by linarith
  let x := log U / (16 * log Z)
  let k := ⌊x⌋₊
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity : 0 < 16 * log Z)).mpr (by linarith)
  have hku : (k : ℝ) * (16 * log Z) ≤ log U :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by linarith : 0 ≤ x))
  have hkl : log U ≤ 2 * (k : ℝ) * (16 * log Z) :=
    (div_le_iff₀ (by positivity)).mp (by
      change x ≤ 2 * (⌊x⌋₊ : ℝ)
      linarith [Nat.lt_floor_add_one x])
  refine ⟨k, ?_, ?_, by linarith⟩
  · nlinarith [show (0 : ℝ) ≤ k by positivity]
  have hγ' := (le_div_iff₀ (by positivity)).mp hγ
  rw [he] at hkl
  apply le_of_mul_le_mul_right _ (show 0 < 32 * D by positivity)
  linarith [mul_le_mul_of_nonneg_right hγ' hu', mul_le_mul_of_nonneg_left hkl hc.le]

lemma tests_order {Z : ℝ} {U : ℕ} {γ : ℝ} (hZ : 2 ≤ Z) (hu : 1 ≤ (U : ℝ))
    (hγ : 2 * log Z ≤ γ * log U) : Z + 2 ≤ (U : ℝ) ^ γ := by
  have hz : 0 < Z := by linarith
  have huu : 0 < (U : ℝ) := by linarith
  apply le_trans (by nlinarith : Z + 2 ≤ Z ^ 2)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow huu]
  norm_num
  exact hγ

lemma coeff_ratio {α : Type*} [Fintype α] (P : Moduli α) {Z Y y τ c : ℝ}
    (w : α → ℂ) (k : ℕ) (hy : Y ≤ y) (hY : 0 < Y)
    (hp : ∀ i, (P.p i : ℝ) ≤ Z) (hZ : 1 ≤ Z) (hw : ∀ i, ‖w i‖ ≤ log Z)
    (hτ : 0 < τ) (hk : 32 * k * (log Z) ^ 2 * (1 + log Z) ≤ Y ^ (2 * τ - c)) :
    2 * k * (∑ i, ‖(testAt P w (1 / 2 + τ) y).b i‖ ^ 2) /
      (y ^ (1 / 2 + τ) / 4) ^ 2 ≤ Y ^ (-c) := by
  have hy' := hY.trans_le hy
  have hs : (y ^ (1 / 2 + τ) / 4) ^ 2 = y * y ^ (2 * τ) / 16 := by
    rw [div_pow, ← rpow_mul_natCast hy'.le]
    push_cast
    rw [show (1 / 2 + τ) * 2 = 1 + 2 * τ by ring, rpow_add hy', rpow_one]
    norm_num
  rw [hs, div_le_iff₀ (by positivity)]
  have h := coeff_two P w (1 / 2 + τ) y hy'.le hp hZ hw
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (k : ℝ))) ?_
  have h' : Y ^ (2 * τ - c) ≤ y ^ (2 * τ) * Y ^ (-c) := by
    rw [sub_eq_add_neg, rpow_add hY]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hY.le hy (by positivity)) (by positivity)
  linarith [mul_le_mul_of_nonneg_right (hk.trans h') hy'.le]

lemma tail_ratio {Y Z y τ : ℝ} (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (hy : Y ≤ y) (hτ : 0 < τ)
    (h : 4 * log Z * (1 + log Z / log 2 * (1 + log Z)) ≤ Y ^ τ) :
    log Z * (1 + log Z / log 2 * √y * (1 + log Z)) ≤ y ^ (1 / 2 + τ) / 4 := by
  have hy' : 0 < y := by linarith
  have hL := log_nonneg hZ
  have hs : 1 ≤ √y := Real.one_le_sqrt.mpr (by linarith)
  have h' := h.trans (rpow_le_rpow (by linarith) hy hτ.le)
  rw [rpow_add hy', ← sqrt_eq_rpow]
  linarith [mul_le_mul_of_nonneg_left h' (sqrt_nonneg y), mul_le_mul_of_nonneg_left hs hL]

end AuxiliaryPrimes
