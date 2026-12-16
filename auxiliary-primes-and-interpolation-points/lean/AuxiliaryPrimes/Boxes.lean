module

public import AuxiliaryPrimes.Region
public import Development.AutomorphicArithmetic.MeanSquareBounds.BoxOfS
public import Development.AutomorphicArithmetic.MeanSquareBounds.Kappa4Loglog

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter Finset Formalism.HermitianLattices.ZeroFreeRegionGL2


lemma convert_sum (Z y : ℝ) (p : ℕ) [Fact p.Prime] (κ : ℕ → ℂ) :
    QH.S Z y p κ = mangoldtSum Z κ p y := by
  unfold QH.S mangoldtSum
  apply sum_congr rfl
  intro n _
  unfold cN summand
  rw [Complex.ofReal_mul, ← jacobiSym.legendreSym.to_jacobiSym]
  ring

lemma convert_G {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    Gchi χ y = centered χ y := by
  unfold Gchi centered logarithmic logDerivLAtOne
  simp

def transferAt (ε B Y : ℝ) : Prop :=
  ∀ (U : ℝ) (p : ℕ) [Fact p.Prime] (κ : ℕ → ℂ),
    0 < U → Y ^ (ε / 5) ≤ log U → log U ≤ Y ^ (ε / 5) * log Y ^ 2 → (p : ℝ) ≤ U →
    safeAt U p → smallSums ε B Y p κ →
    ∀ (N f : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ≠ 1 → N = f * p → (f : ℝ) ≤ √U →
      (∀ n : ℕ, χ (n : ZMod N) = κ n * symbolAt p n) →
      ∀ y : ℝ, Y ≤ y → y ≤ Y ^ B →
        ‖truncated χ y‖ ≤ y ^ (1 / 2 + ε / 2) ∧ ‖logarithmic χ‖ ≤ 4 * log y

lemma transfer_at {ε B : ℝ} (he : 0 < ε) (he' : ε < 1 / 52) (hb : 1 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, transferAt ε B Y := by
  obtain ⟨_,_,h⟩ := QH.box_of_S
  obtain ⟨a,ha⟩ := h ε (ε / 2) B he (by linarith) (by linarith) hb
  obtain ⟨b,hb'⟩ := QH.kappa4 ε 2 he he' (by norm_num)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b, eventually_ge_atTop (1 : ℝ),
    log_absorb 2 2 (show 0 < ε / 20 by positivity)] with Y hy hy' h1 h2
  intro U p inst κ hu hlo hhi hp hs hS N f inst' χ hχ hn hN hf hχ' y hyl hyh
  let Q := √U * U
  have hg : QH.GoodC Q χ := by
    refine ⟨hn,?_,safe_of_level hs χ hχ hN hf⟩
    unfold Q
    rw [hN, Nat.cast_mul]
    gcongr
  have hlog : log Q = log U / 2 + log U := by
    unfold Q
    rw [log_mul (by positivity) hu.ne', log_sqrt hu.le]
  have hY : 0 < Y := zero_lt_one.trans_le h1
  have hz : 0 ≤ Y ^ (ε / 5) := by positivity
  have hl : Y ^ (ε / 6) ≤ log Q :=
    (rpow_le_rpow_of_exponent_le h1 (show ε / 6 ≤ ε / 5 by linarith)).trans (by linarith)
  have hr : log Q ≤ 2 * Y ^ (ε / 5) * log Y ^ 2 := by linarith
  have hr' : log Q ≤ Y ^ (ε / 4) := by
    rw [rpow_two] at h2
    apply hr.trans
    rw [show ε / 4 = ε / 5 + ε / 20 by ring, rpow_add hY]
    linarith [mul_le_mul_of_nonneg_left h2 hz]
  have hbnd := ha Y hy Q N χ p κ hl hr' hg hχ' (by
    intro t ht
    rw [convert_sum, ← rpow_natCast, ← rpow_mul hY.le, mul_comm B]
    norm_num
    exact hS t ht)
  constructor
  · rw [← truncation χ (hY.le.trans hyl), ← convert_G]
    exact hbnd.2.2 y ⟨hyl,hyh⟩
  · exact (hb' Y hy' Q N χ hl hr hg).trans
      (mul_le_mul_of_nonneg_left (log_le_log hY hyl) (by norm_num))

end AuxiliaryPrimes
