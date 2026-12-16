module

public import AuxiliaryPrimes.PairChoice
public import AuxiliaryPrimes.Analytic
public import Development.AutomorphicArithmetic.MeanSquareBounds.TwistPrim
public import Development.AutomorphicArithmetic.MeanSquareBounds.IndUnique

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter Finset Formalism.HermitianLattices.ZeroFreeRegionGL2


structure Sizes (M : ℕ) (z w : ℝ) : Prop where
  q : 8 * (M : ℝ) ≤ √(exp z)
  d : 8 * (M : ℝ) * exp z ≤ √(exp w)

lemma stage_sizes (M : ℕ) (hM : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, Sizes M (Y ^ (ε / 5)) (Y ^ (ε / 5) * log Y ^ 2) := by
  have h : 0 < 8 * (M : ℝ) := by positivity
  filter_upwards [(tendsto_rpow_atTop (show 0 < ε / 5 by linarith)).eventually_ge_atTop
    (2 * log (8 * M)), tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ)]
    with Y hy hl hy'
  constructor
  · rw [← exp_half, ← log_le_iff_le_exp h]
    linarith
  · rw [← exp_half, ← log_le_iff_le_exp (by positivity), log_mul h.ne' (exp_pos _).ne',log_exp]
    have h2 : 4 ≤ log Y ^ 2 := by nlinarith
    have hz : 0 ≤ Y ^ (ε / 5) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 hz]

variable {M R N q d : ℕ} {ε B Y z w : ℝ}

lemma Picks.coprime (P : Picks M ε B Y z w q d) (h : Sizes M z w) (hm : 0 < M) :
    M.Coprime (q * d) := by
  have hq : M < q := by
    have hq' := (prime_window P.rows.q_prime P.rows.q_gt P.rows.q_le).1
    exact_mod_cast (show (M : ℝ) < q by linarith [h.q, Nat.cast_nonneg (α := ℝ) M])
  have hd := hq.trans P.rows.q_lt_d
  exact Nat.coprime_mul_iff_right.mpr
      ⟨(P.rows.q_prime.coprime_iff_not_dvd.mpr (fun h ↦ hq.not_ge (Nat.le_of_dvd hm h))).symm,
       (P.rows.d_prime.coprime_iff_not_dvd.mpr (fun h ↦ hd.not_ge (Nat.le_of_dvd hm h))).symm⟩

lemma Picks.identity (P : Picks M ε B Y z w q d) (h : Sizes M z w) (hm : 0 < M)
    [NeZero R] [NeZero N] (ξ : DirichletCharacter ℂ R) (hR : R ∣ 8 * M)
    (i j : Fin 2) (hij : i ≠ 0 ∨ j ≠ 0) (χ : DirichletCharacter ℂ N)
    (hc : represents (2 * M * q * d) (twist ξ q d i j) χ) :
    N = ξ.conductor * q ^ i.val * d ^ j.val ∧
      ∀ n : ℕ, χ (n : ZMod N) = twist ξ.primitiveCharacter q d i j n :=
  (exact_rep QH.twist_prim QH.ind_unique hm hR ξ P.rows.q_prime P.rows.d_prime
    (P.coprime h hm) P.rows.q_mod P.rows.d_mod i j (by omega)).2 N χ hc

lemma Sizes.short (h : Sizes M z w) (hm : 0 < M) [NeZero R]
    (ξ : DirichletCharacter ℂ R) (hR : R ∣ 8 * M) : (ξ.conductor : ℝ) ≤ √(exp z) := by
  have h' : ξ.conductor ≤ 8 * M :=
    Nat.le_of_dvd (by positivity) (ξ.conductor_dvd_level.trans hR)
  exact le_trans (by exact_mod_cast h') h.q

lemma Picks.long (P : Picks M ε B Y z w q d) (h : Sizes M z w)
    (hm : 0 < M) [NeZero R] (ξ : DirichletCharacter ℂ R) (hR : R ∣ 8 * M)
    (i : Fin 2) : ((ξ.conductor * q ^ i.val : ℕ) : ℝ) ≤ √(exp w) := by
  have h' : ξ.conductor ≤ 8 * M :=
    Nat.le_of_dvd (by positivity) (ξ.conductor_dvd_level.trans hR)
  have hp : q ^ i.val ≤ q := by
    fin_cases i
    · simpa only [pow_zero] using (show 1 ≤ q from P.rows.q_prime.pos)
    · simp
  have hu := (prime_window P.rows.q_prime P.rows.q_gt P.rows.q_le).2
  rw [Nat.cast_mul]
  exact (mul_le_mul (by exact_mod_cast h' : (ξ.conductor : ℝ) ≤ 8 * M)
    ((Nat.cast_le.mpr hp).trans hu) (by positivity) (by positivity)).trans h.d

lemma safe_of_level [NeZero N] {p f : ℕ} {U : ℝ} (hs : safeAt U p)
    (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive) (he : N = f * p) (hf : (f : ℝ) ≤ √U) :
    ZeroFreeBox (√U * U) χ := by
  subst N
  exact hs f χ hf hp

lemma Picks.boxes (P : Picks M ε B Y z w q d) (h : Sizes M z w) (hm : 0 < M)
    [NeZero R] [NeZero N] (ξ : DirichletCharacter ℂ R) (hR : R ∣ 8 * M)
    (i j : Fin 2) (hij : i ≠ 0 ∨ j ≠ 0) (χ : DirichletCharacter ℂ N)
    (hc : represents (2 * M * q * d) (twist ξ q d i j) χ) :
    ZeroFreeBox (8 * M * exp z * exp w ^ j.val) χ := by
  have hn := (P.identity h hm ξ hR i j hij χ hc).1
  intro s hs hh
  by_cases hj : j.val = 0
  · have hi : i.val = 1 := by omega
    rw [hj, hi, pow_zero, pow_one, mul_one] at hn
    rw [hj, pow_zero, mul_one] at hh
    exact safe_of_level P.safeQ χ hc.1 hn (h.short hm ξ hR) s hs
      (hh.trans (mul_le_mul_of_nonneg_right h.q (by positivity)))
  · have hj' : j.val = 1 := by omega
    rw [hj', pow_one] at hn hh
    exact safe_of_level P.safeD χ hc.1 hn (P.long h hm ξ hR i) s hs
      (hh.trans (mul_le_mul_of_nonneg_right h.d (by positivity)))

end AuxiliaryPrimes
