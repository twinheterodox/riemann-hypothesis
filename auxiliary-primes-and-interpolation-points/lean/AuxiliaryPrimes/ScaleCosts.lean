module

public import AuxiliaryPrimes.WindowDecay
public import AuxiliaryPrimes.Scales

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter Topology

lemma rare {r : ℝ} (hr : r < 0) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ r < 1 / 5 := by
  have h : Tendsto (fun x : ℝ ↦ x ^ r) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  have ht := h.const_mul C
  rw [mul_zero] at ht
  exact ht.eventually (gt_mem_nhds (by norm_num))

lemma eventual_room {a h B : ℝ} (ha : 0 < a) (hb : 0 < B) (hh : a < h) (s : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      0 < x ^ (-a) ∧ x ^ (-a) ≤ 1 / 100 ∧ 300 ≤ x ^ (-a) * (B * x ^ h) ∧
      (((tileCount h x s + 4) * (s * ⌈(x ^ (-a))⁻¹⌉₊) : ℕ) : ℝ) ≤ x ^ (2 * a) := by
  let C := (h + 3) * 10 ^ s
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)),
    (tendsto_rpow_atTop (sub_pos.mpr hh)).eventually (eventually_ge_atTop (300 / B)),
    log_absorb (2 * s * (C + 6)) 1 ha] with x hx hL hd hn hg
  have hx' : 0 < x := by linarith
  have h1 := one_le_rpow hx ha.le
  refine ⟨by positivity, hd.le, ?_, ?_⟩
  · rw [mul_left_comm, ← rpow_add hx', neg_add_eq_sub]
    exact (div_le_iff₀' hb).mp hn
  have hh' : 0 < h := by linarith
  have hl' := log_nonneg hx
  have hC : 0 ≤ C := by unfold C; positivity
  have h2 : 0 ≤ C * log x := by positivity
  have h3 : ((tileCount h x s : ℝ) + 4) ≤ (C + 6) * log x := by
    unfold tileCount
    push_cast
    change 1 + (⌈C * log x⌉₊ : ℝ) + 4 ≤ _
    linarith [Nat.ceil_lt_add_one h2]
  have h4 : (⌈(x ^ (-a))⁻¹⌉₊ : ℝ) ≤ 2 * x ^ a := by
    rw [rpow_neg hx'.le, inv_inv]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x ^ a by positivity)]
  rw [rpow_one] at hg
  push_cast
  calc
    _ ≤ (C + 6) * log x * (s * (2 * x ^ a)) := by gcongr
    _ = 2 * s * (C + 6) * log x * x ^ a := by ring
    _ ≤ x ^ a * x ^ a := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by rw [← rpow_add hx', two_mul]

lemma quota_decay {x a B h : ℝ} {n g g₀ : ℕ} (hx : 0 < x) (hb : 0 < B)
    (hn : B * x ^ h ≤ (n : ℝ)) (hg : g ≤ g₀) :
    g * (n / margin (x ^ (-a)) n ^ 2 + n / margin (x ^ (-a)) n ^ 2) ≤
      (g₀ * 20000 / B) * x ^ (2 * a - h) := by
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hp := rpow_pos_of_pos hx a
  calc
    _ = g * (20000 * (x ^ a) ^ 2 / n) := by
      unfold margin
      rw [rpow_neg hx.le]
      field_simp
      ring
    _ ≤ g₀ * (20000 * (x ^ a) ^ 2 / (B * x ^ h)) := by gcongr
    _ = _ := by
      rw [rpow_sub hx, mul_comm 2 a, rpow_mul hx.le, rpow_ofNat]
      ring

lemma deletion_decay {x a h A B : ℝ} {M n K L L₀ : ℕ} (hx : 0 < x) (hb : 0 < B)
    (hn : B * x ^ h ≤ (n : ℝ)) (hM : (M : ℝ) ≤ A * x ^ h) (hL : L ≤ L₀)
    (hp : (x ^ (-a)) ^ (K + 1) ≤ x ^ (-(h + 2))) :
    (M : ℝ) ^ 2 * 2 ^ L * (x ^ (-a)) ^ (K + 1) / (maxDeletions (x ^ (-a)) n K + 1 : ℝ) ≤
      (A ^ 2 * 2 ^ L₀ * 100 * (K + 1) / B) * x ^ (a - 2) := by
  have ht : 0 < x ^ (-a) * (B * x ^ h) / 100 / (K + 1 : ℝ) := by positivity
  have hm : x ^ (-a) * (B * x ^ h) / 100 / (K + 1 : ℝ) ≤
      (maxDeletions (x ^ (-a)) n K + 1 : ℝ) := by
    apply le_trans _ (Nat.lt_floor_add_one (margin (x ^ (-a)) n / (K + 1 : ℝ))).le
    unfold margin
    gcongr
  calc
    _ ≤ (A * x ^ h) ^ 2 * 2 ^ L₀ * x ^ (-(h + 2)) /
      (x ^ (-a) * (B * x ^ h) / 100 / (K + 1 : ℝ)) := by gcongr; norm_num
    _ = _ := by
      rw [rpow_neg hx.le, rpow_add hx, rpow_ofNat, rpow_neg hx.le, rpow_sub hx, rpow_ofNat]
      have := rpow_pos_of_pos hx h
      have := rpow_pos_of_pos hx a
      field_simp

end AuxiliaryPrimes
