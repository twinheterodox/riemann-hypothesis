module

public import AuxiliaryPrimes.Scales

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter

/-- A single choice of thresholds for both reciprocity classes. -/
structure Admissible (Y Z : ℝ) (U : ℕ) (k : ℕ) (τ c γ : ℝ) : Prop where
  large : 16 ≤ Y
  cutoff : 2 ≤ Z
  positive : 1 ≤ (U : ℝ)
  lower : 2 * γ * log U ≤ c * k * log Y
  upper : 6 * k * log Z ≤ 3 / 8 * log U
  tests : Z + 2 ≤ (U : ℝ) ^ γ
  diagonal : 32 * k * log Z ^ 2 * (1 + log Z) ≤ Y ^ (2 * τ - c)
  remainder : 4 * log Z * (1 + log Z / log 2 * (1 + log Z)) ≤ Y ^ τ

lemma tail_polynomial {a : ℝ} (ha : 1 ≤ a) :
    4 * a * (1 + a / log 2 * (1 + a)) ≤ 4 * (1 + 2 / log 2) * a ^ 3 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have ha' : 0 < a := by linarith
  calc
    _ ≤ 4 * a * (a ^ 2 + a / log 2 * (2 * a)) := by
      gcongr
      · nlinarith
      · linarith
    _ = _ := by ring

lemma diag_polynomial {C₀ C₁ D Y Z α : ℝ} {k : ℕ} (hC : 0 < C₀)
    (hY : 1 < Y) (hz : 1 ≤ log Z) (he : log Z = D * log Y)
    (hk : (k : ℝ) ≤ C₀ * Y ^ α * log Y ^ C₁) :
    32 * k * log Z ^ 2 * (1 + log Z) ≤ Y ^ α * (64 * C₀ * D ^ 3 * log Y ^ (C₁ + 3)) := by
  have hl := log_pos hY
  have hy : 0 < Y := by linarith
  calc
    _ ≤ 32 * (C₀ * Y ^ α * log Y ^ C₁) * log Z ^ 2 * (2 * log Z) := by
      gcongr; linarith
    _ = _ := by
      rw [he, rpow_add hl, rpow_ofNat]
      ring

lemma eventually_admissible {D ν α τ C₀ γ : ℝ} (C₁ : ℝ) (hD : 1 ≤ D) (hν : 0 < ν)
    (hα : α < 2 * τ) (hτ : 0 < τ) (hC : 0 < C₀) (hg : 0 < γ)
    (hg' : γ ≤ ((2 * τ - α) / 2) / (64 * D)) :
    ∀ᶠ Y : ℝ in atTop, ∀ U : ℕ, 1 ≤ (U : ℝ) → Y ^ ν / 2 ≤ log U →
      log U ≤ C₀ * Y ^ α * log Y ^ C₁ →
        ∃ k : ℕ, Admissible Y (Y ^ D) U k τ ((2 * τ - α) / 2) γ := by
  let c := (2 * τ - α) / 2
  have hc : 0 < c := by unfold c; linarith
  filter_upwards [eventually_ge_atTop (16 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    log_absorb (64 * D) 1 hν, log_absorb (4 * D / γ) 1 hν,
    log_absorb (64 * C₀ * D ^ 3) (C₁ + 3) hc,
    log_absorb (4 * (1 + 2 / log 2) * D ^ 3) 3 hτ] with Y hY hL hu hi hd ht
  intro U hu' hlo hhi
  have hy : 0 < Y := by linarith
  have hY' : 1 < Y := by linarith
  have hz : 2 ≤ Y ^ D := le_trans (by linarith : 2 ≤ Y)
    (Real.self_le_rpow_of_one_le hY'.le hD)
  have he := log_rpow hy D
  have hz' : 1 ≤ log (Y ^ D) := by rw [he]; nlinarith
  rw [rpow_one] at hu hi
  obtain ⟨k, hk, hl, hr⟩ := choose_order hD hc hg' hz' he
    (show 32 * log (Y ^ D) ≤ log U by linarith)
  refine ⟨k, hY, hz, hu', hl, hr, tests_order hz hu' ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div] at hi
    have h := (div_le_iff₀ hg).mp hi
    linarith [mul_le_mul_of_nonneg_left hlo hg.le]
  · refine (diag_polynomial hC hY' hz' he (hk.trans hhi)).trans ?_
    have hh := mul_le_mul_of_nonneg_left hd (rpow_nonneg hy.le α)
    rw [← rpow_add hy, show α + c = 2 * τ - (2 * τ - α) / 2 by unfold c; ring] at hh
    exact hh
  · apply (tail_polynomial hz').trans
    rw [he, mul_pow, ← mul_assoc]
    rw [rpow_ofNat] at ht
    exact ht

end AuxiliaryPrimes
