module

public import AuxiliaryPrimes.ScaleCosts

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter

lemma marked_decay {x h A : ℝ} {M s : ℕ} (hx : 0 < x) (hx' : 1 ≤ x)
    (hh : 0 ≤ h) (hM : (M : ℝ) ≤ A * x ^ h) (hs : 14 ≤ s) (K : ℕ) :
    ((M ^ 3 : ℕ) : ℝ) * (2 ^ (2 * (K + 1)) *
        exp ((tileCount h x s : ℝ) * (-((1 / 9 : ℝ) ^ s / 2)))) ≤
      (A ^ 3 * 2 ^ (2 * (K + 1))) * x ^ (3 * h - 2 * (h + 3)) := by
  have ha : 0 ≤ A * x ^ h := (Nat.cast_nonneg _).trans hM
  rw [Nat.cast_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hM 3)
    (mul_le_mul_of_nonneg_left (run_decay hh hx' hs) (by positivity : 0 ≤ (2 : ℝ) ^ (2 * (K + 1))))
      (by positivity) (by positivity)).trans
  rw [sub_eq_add_neg, rpow_add hx, mul_comm 3 h, rpow_mul hx.le, rpow_ofNat]
  exact le_of_eq (by ring)

lemma big_decay {x h A δ : ℝ} {M : ℕ} (hx : 1 ≤ x) (hd : 0 ≤ δ)
    (hM : (M : ℝ) ≤ A * x ^ h) (G : ℕ) :
    (M : ℝ) ^ 2 * (G.choose (longCap h x δ G + 1) : ℝ) * δ ^ (longCap h x δ G + 1) ≤
      A ^ 2 * x ^ (h - 3) := by
  have hx' : 0 < x := by linarith
  rw [mul_assoc]
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2) (long_decay hx hd G)
    (by positivity) (by positivity)).trans
  rw [show h - 3 = h * 2 + -(h + 3) by ring, rpow_add hx', rpow_mul hx'.le, rpow_ofNat]
  exact le_of_eq (by ring)

lemma triple_decay {x a h A : ℝ} {M G L L₀ K : ℕ} (hx : 0 < x)
    (hM : (M : ℝ) ≤ A * x ^ h) (hG : (G : ℝ) ≤ x ^ (2 * a)) (hL : L ≤ L₀)
    (hp : (x ^ (-a)) ^ (K + 1) ≤ x ^ (-(h + 2))) :
    (M : ℝ) ^ 2 * ((G : ℝ) * M * L * 2 ^ L) ^ 3 * (x ^ (-a)) ^ (3 * (K + 1)) ≤
      (A ^ 5 * (L₀ * 2 ^ L₀ : ℝ) ^ 3) * x ^ (2 * h + 6 * a - 6) := by
  rw [Nat.mul_comm 3, pow_mul]
  calc
    _ ≤ (A * x ^ h) ^ 2 * (x ^ (2 * a) * (A * x ^ h) * L₀ * 2 ^ L₀) ^ 3 *
        (x ^ (-(h + 2))) ^ 3 := by
      have ha : 0 ≤ A * x ^ h := le_trans (by positivity) hM
      gcongr; norm_num
    _ = _ := by
      rw [show 2 * h + 6 * a - 6 = h * 2 + (2 * a + h) * 3 + -(h + 2) * 3 by ring,
        rpow_add hx, rpow_add hx, rpow_mul hx.le h, rpow_mul hx.le (2 * a + h),
        rpow_mul hx.le (-(h + 2)), rpow_ofNat, rpow_ofNat, rpow_ofNat, rpow_add hx]
      ring

def roomLength (h x a : ℝ) (s : ℕ) :=
  (tileCount h x s + 4) * (s * ⌈(x ^ (-a))⁻¹⌉₊)

lemma budget_eventually {ε A B : ℝ} (he : 0 < ε) (he' : ε < 1 / 52)
    (hb : 0 < B) (g₀ L₀ : ℕ) :
    let a := ε / 8
    let h := 2 + 8 * ε
    let K := shortCap ε
    let s := cellCount K
    ∀ᶠ x : ℝ in atTop, ∀ n g M L : ℕ,
      B * x ^ h ≤ n → g ≤ g₀ → (M : ℝ) ≤ A * x ^ h → L ≤ L₀ →
      0 < x ^ (-a) ∧ x ^ (-a) ≤ 1 / 100 ∧ 300 ≤ x ^ (-a) * n ∧
      tileCount h x s * (s * ⌈(x ^ (-a))⁻¹⌉₊) ≤ ⌈x ^ (2 * a)⌉₊ ∧
      geometryCost (x ^ (-a)) n g M s (tileCount h x s) K
        (longCap h x (x ^ (-a)) (roomLength h x a s)) L (roomLength h x a s) < 1 := by
  intro a h K s
  have ha : 0 < a := by unfold a; linarith
  have hh : 0 ≤ h := by unfold h; linarith
  have hh' : a < h := by unfold a h; linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventual_room ha hb hh' s,
    rare (show 2 * a - h < 0 by unfold a h; linarith) (g₀ * 20000 / B),
    rare (show 3 * h - 2 * (h + 3) < 0 by unfold h; linarith) (A ^ 3 * 2 ^ (2 * (K + 1))),
    rare (show a - 2 < 0 by unfold a; linarith) (A ^ 2 * 2 ^ L₀ * 100 * (K + 1) / B),
    rare (show h - 3 < 0 by unfold h; linarith) (A ^ 2),
    rare (show 2 * h + 6 * a - 6 < 0 by unfold a h; linarith) (A ^ 5 * (L₀ * 2 ^ L₀ : ℝ) ^ 3)]
    with x hx hroom h1 h2 h3 h4 h5
  intro n g M L hn hg hM hL
  obtain ⟨hd, hu, hn', hG⟩ := hroom
  have hx' : 0 < x := by linarith
  refine ⟨hd, hu, hn'.trans (mul_le_mul_of_nonneg_left hn hd.le), ?_, ?_⟩
  · have hgc : roomLength h x a s ≤ ⌈x ^ (2 * a)⌉₊ :=
      Nat.cast_le (α := ℝ) |>.mp (hG.trans (Nat.le_ceil _))
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ 4)).trans hgc
  have hp : (x ^ (-a)) ^ (K + 1) ≤ x ^ (-(h + 2)) := small_obstruction he hx
  have hq := (quota_decay (a := a) hx' hb hn hg).trans_lt h1
  have ht := (marked_decay hx' hx hh hM (enough_cells he he') K).trans_lt h2
  have hdel := (deletion_decay hx' hb hn hM hL hp).trans_lt h3
  have hbig := (big_decay hx hd.le hM (roomLength h x a s)).trans_lt h4
  have htr := (triple_decay hx' hM hG hL hp).trans_lt h5
  unfold geometryCost reserveCost
  rw [one_add_one_eq_two]
  apply lt_of_lt_of_le (add_lt_add (add_lt_add (add_lt_add (add_lt_add hq ht) hdel) hbig) htr)
  norm_num

end AuxiliaryPrimes
