module

public import AuxiliaryPrimes.Screen

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Filter Real Finset


lemma negligible_modulus {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ U : ℝ in atTop, ∀ m : ℝ, 0 < m → log m ≤ (a / 4) * log U →
      4 * U ^ (1 - a) ≤ c * U / (2 * log U * m ^ 2) := by
  filter_upwards [log_absorb (8 / c) 1 (half_pos ha),
    eventually_gt_atTop (1 : ℝ)] with U hl hu
  have hu' : 0 < U := zero_lt_one.trans hu
  have hL := log_pos hu
  rw [rpow_one, div_mul_eq_mul_div, div_le_iff₀ hc] at hl
  intro m hm h
  have hm' : m ^ 2 ≤ U ^ (a / 2) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hu']
    push_cast
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 8 * log U * (m ^ 2) * U ^ (1 - a) := by ring
    _ ≤ (U ^ (a / 2) * c) * U ^ (a / 2) * U ^ (1 - a) := by gcongr
    _ = c * (U ^ (a / 2) * U ^ (a / 2) * U ^ (1 - a)) := by ring
    _ = c * U := by rw [← rpow_add hu', ← rpow_add hu']; ring_nf; simp

lemma cover_count {a u p g l e : ℝ} (ha : a ≤ 1 / 2) (hu : 1 ≤ u)
    (hmain : 4 * u ^ (1 - a) ≤ g) (herr : |p - g| ≤ e * g) (he : e ≤ 1 / 2)
    (hcount : p ≤ l + u ^ (1 / 2 : ℝ)) :
    u ^ (1 - a) ≤ l := by
  have hpow := rpow_le_rpow_of_exponent_le hu (show (1 / 2 : ℝ) ≤ 1 - a by linarith)
  have hg : 0 ≤ g := le_trans (by positivity) hmain
  linarith [(neg_le_abs (p - g)).trans (herr.trans (mul_le_mul_of_nonneg_right he hg))]

lemma ap_scale (ε : ℝ) {a : ℝ} (ha : 0 < a)
    (c A T : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, 1 ≤ Y ∧ 1 ≤ log Y ∧
      4 * |T| * (5 + ε / 5) ≤ log Y ∧
      1 ≤ (a / 4) * (log Y ^ 2 / 4) ∧
      log (4 * (|A| + 1)) ≤ c * (log Y ^ 2 / 4) ∧
      log (4 * (|A| + 1)) ^ 2 ≤ c * (log Y ^ 2 / 4) := by
  have h : Tendsto (fun Y : ℝ ↦ log Y ^ 2 / 4) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 4)
  have hc' := h.const_mul_atTop hc
  exact (eventually_ge_atTop _).and ((tendsto_log_atTop.eventually_ge_atTop _).and
    ((tendsto_log_atTop.eventually_ge_atTop _).and
    (((h.const_mul_atTop (by positivity : 0 < a / 4)).eventually_ge_atTop _).and
    ((hc'.eventually_ge_atTop _).and (hc'.eventually_ge_atTop _)))))

end AuxiliaryPrimes
