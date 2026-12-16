module

public import AuxiliaryPrimes.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter

def shortCap (ε : ℝ) := ⌈8 * (2 + 8 * ε + 2) / ε⌉₊
def cellCount (K : ℕ) := 6 * (K + 1) + 1
def tileCount (h x : ℝ) (s : ℕ) := 1 + ⌈(h + 3) * 10 ^ s * log x⌉₊
def longCap (h x δ : ℝ) (G : ℕ) :=
  1 + ⌈max (6 * exp 1 * G * δ) ((h + 3) * log x / log 2)⌉₊

lemma small_obstruction {ε x : ℝ} (he : 0 < ε) (hx : 1 ≤ x) :
    (x ^ (-(ε / 8))) ^ (shortCap ε + 1) ≤ x ^ (-(2 + 8 * ε + 2)) := by
  rw [← rpow_mul_natCast (by linarith : 0 ≤ x)]
  apply rpow_le_rpow_of_exponent_le hx
  have h : 8 * (2 + 8 * ε + 2) / ε ≤ (shortCap ε : ℝ) := Nat.le_ceil _
  push_cast
  linarith [(div_le_iff₀ he).mp h]

lemma enough_cells {ε : ℝ} (he : 0 < ε) (he' : ε < 1 / 52) :
    14 ≤ cellCount (shortCap ε) := by
  have h : 8 * (2 + 8 * ε + 2) / ε ≤ (shortCap ε : ℝ) := Nat.le_ceil _
  have hk : 2 ≤ shortCap ε := by
    exact_mod_cast ((show (2 : ℝ) ≤ 8 * (2 + 8 * ε + 2) / ε by
      rw [le_div_iff₀ he]; linarith).trans h)
  unfold cellCount
  omega

lemma run_decay {h x : ℝ} (hh : 0 ≤ h) (hx : 1 ≤ x) {s : ℕ} (hs : 14 ≤ s) :
    exp ((tileCount h x s : ℝ) * (-((1 / 9 : ℝ) ^ s / 2))) ≤ x ^ (-(2 * (h + 3))) := by
  have hx' : 0 < x := by linarith
  have hm : (h + 3) * 10 ^ s * log x ≤ (tileCount h x s : ℝ) := by
    unfold tileCount
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by norm_num))
  have hp : 4 ≤ (10 : ℝ) ^ s * (1 / 9 : ℝ) ^ s := by
    rw [← mul_pow]
    exact le_trans (b := (10 * (1 / 9) : ℝ) ^ 14) (by norm_num)
      (pow_le_pow_right₀ (by norm_num) hs)
  rw [rpow_def_of_pos hx', exp_le_exp]
  have hL := log_nonneg hx
  linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (h + 3) * log x by positivity),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ (1 / 9 : ℝ) ^ s by positivity)]

lemma choose_decay {δ : ℝ} (hd : 0 ≤ δ) {G k : ℕ}
    (hk : 6 * exp 1 * G * δ ≤ k) :
    (G.choose k : ℝ) * δ ^ k ≤ (1 / 2 : ℝ) ^ k := by
  have hk' : 6 * G * δ ≤ (k : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ exp 1 by simp)
      (show 0 ≤ 6 * (G : ℝ) * δ by positivity)
    linarith
  calc
    _ ≤ ((G : ℝ) ^ k / k.factorial) * δ ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k G) (by positivity)
    _ = (1 / 6 : ℝ) ^ k * ((6 * (G : ℝ) * δ) ^ k / k.factorial) := by
      rw [← mul_div_assoc, ← mul_pow, show (1 / 6 : ℝ) * (6 * G * δ) = G * δ by ring,
        mul_pow, div_mul_eq_mul_div]
    _ ≤ (1 / 6 : ℝ) ^ k * exp (k : ℝ) :=
      mul_le_mul_of_nonneg_left ((pow_div_factorial_le_exp (6 * G * δ) (by positivity) k).trans
        (exp_le_exp.mpr hk')) (by positivity)
    _ ≤ _ := by
      rw [show exp (k : ℝ) = exp 1 ^ k by rw [← exp_nat_mul, mul_one], ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_three]) k

lemma long_decay {h x δ : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ δ) (G : ℕ) :
    (G.choose (longCap h x δ G + 1) : ℝ) * δ ^ (longCap h x δ G + 1) ≤ x ^ (-(h + 3)) := by
  let n := longCap h x δ G + 1
  have hk : max (6 * exp 1 * G * δ) ((h + 3) * log x / log 2) ≤ (n : ℝ) := by
    unfold n longCap
    push_cast
    exact (Nat.le_ceil _).trans ((le_add_of_nonneg_left (by norm_num)).trans
      (le_add_of_nonneg_right (by norm_num)))
  obtain ⟨h1, h2⟩ := max_le_iff.mp hk
  apply (choose_decay hd h1).trans
  have hx' : 0 < x := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hx', one_div, log_inv]
  linarith [(div_le_iff₀ hlog).mp h2]

end AuxiliaryPrimes
