module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace ThreeSimplifications

/-- The four contributions from the size estimate, before absorbing the
smaller exponents. -/
theorem size_terms {x ε a m b k n N S : ℝ}
    (hx : 1 ≤ x) (hb : 0 < b) (hn : 0 < n) (hN : 0 < N) (_hs : 0 ≤ S)
    (ha : a ≤ 2 * x * b) (hr : n / N ≤ 2 * x ^ (ε / 8))
    (h₁ : x ^ (1 / 2 - ε) ≤ m) (h₂ : m ≤ x ^ (1 / 2 + ε / 2))
    (h₃ : x * m ≤ k) (h₄ : k ≤ n ^ 2 * x ^ (1 / 2 - ε)) (hS : S ≤ n) :
    a / (m * b) ≤ 2 * x ^ (1 / 2 + ε) ∧
    a * m / (b * k) ≤ 2 ∧
    2 * n * m * x ^ ε / N ≤ 4 * x ^ (1 / 2 + 13 * ε / 8) ∧
    S * k * x ^ (2 * ε) / (N * n ^ 2) ≤ 2 * x ^ (1 / 2 + 9 * ε / 8) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hm := (Real.rpow_pos_of_pos hx₀ _).trans_le h₁
  have hk := (mul_pos hx₀ hm).trans_le h₃
  have hnr := (div_le_iff₀ hN).mp hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos hm hb)]
    apply ha.trans
    calc
      _ = 2 * x ^ (1 / 2 + ε) * (x ^ (1 / 2 - ε) * b) := by
        rw [← mul_assoc, mul_assoc 2 (x ^ (1 / 2 + ε)), ← Real.rpow_add hx₀,
          show 1 / 2 + ε + (1 / 2 - ε) = 1 by ring, Real.rpow_one]
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ (mul_pos hb hk)]
    calc
      _ ≤ 2 * x * b * m := mul_le_mul_of_nonneg_right ha hm.le
      _ = 2 * (b * (x * m)) := by ring
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ hN]
    calc
      _ ≤ 2 * (2 * x ^ (ε / 8) * N) * x ^ (1 / 2 + ε / 2) * x ^ ε := by gcongr
      _ = 4 * x ^ (1 / 2 + 13 * ε / 8) * N := by
        rw [show 1 / 2 + 13 * ε / 8 = ε / 8 + (1 / 2 + ε / 2) + ε by ring,
          Real.rpow_add hx₀ (ε / 8 + (1 / 2 + ε / 2)) ε, Real.rpow_add hx₀ (ε / 8) _]
        ring
  · rw [div_le_iff₀ (by positivity : 0 < N * n ^ 2)]
    calc
      _ ≤ (2 * x ^ (ε / 8) * N) * (n ^ 2 * x ^ (1 / 2 - ε)) * x ^ (2 * ε) := by
        have := hS.trans hnr
        gcongr
      _ = 2 * x ^ (1 / 2 + 9 * ε / 8) * (N * n ^ 2) := by
        rw [show 1 / 2 + 9 * ε / 8 = ε / 8 + (1 / 2 - ε) + 2 * ε by ring,
          Real.rpow_add hx₀ (ε / 8 + (1 / 2 - ε)) (2 * ε), Real.rpow_add hx₀ (ε / 8) _]
        ring

theorem arithmetic_size {x ε C a m b k n N S E : ℝ}
    (hx : 1 ≤ x) (he : 0 < ε) (hb : 0 < b) (hn : 0 < n) (hN : 0 < N) (hs : 0 ≤ S)
    (ha : a ≤ 2 * x * b) (hr : n / N ≤ 2 * x ^ (ε / 8))
    (h₁ : x ^ (1 / 2 - ε) ≤ m) (h₂ : m ≤ x ^ (1 / 2 + ε / 2))
    (h₃ : x * m ≤ k) (h₄ : k ≤ n ^ 2 * x ^ (1 / 2 - ε)) (hS : S ≤ n)
    (hE : E / (N * m * b) / x ^ (C * ε) ≤
      a / (m * b) + a * m / (b * k) + 2 * n * m * x ^ ε / N +
        S * k * x ^ (2 * ε) / (N * n ^ 2)) :
    E / (N * m * b) ≤ 10 * x ^ (1 / 2 + (C + 13 / 8) * ε) := by
  obtain ⟨ht₁, ht₂, ht₃, ht₄⟩ := size_terms hx hb hn hN hs ha hr h₁ h₂ h₃ h₄ hS
  have hx₀ := zero_lt_one.trans_le hx
  have h₅ : x ^ (1 / 2 + ε) ≤ x ^ (1 / 2 + 13 * ε / 8) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h₆ : x ^ (1 / 2 + 9 * ε / 8) ≤ x ^ (1 / 2 + 13 * ε / 8) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h₇ : 1 ≤ x ^ (1 / 2 + 13 * ε / 8) := Real.one_le_rpow hx (by linarith)
  rw [show 1 / 2 + (C + 13 / 8) * ε = (1 / 2 + 13 * ε / 8) + C * ε by ring,
    Real.rpow_add hx₀, ← mul_assoc, ← div_le_iff₀ (Real.rpow_pos_of_pos hx₀ (C * ε))]
  exact hE.trans (by linarith only [ht₁, ht₂, ht₃, ht₄, h₅, h₆, h₇])

theorem thin_threshold {x a b b' w X : ℝ} (hx : 3 ≤ x) (hb : 0 < b)
    (hw : 0 < w) (ha : (x - 1) * b ≤ a) (hw' : w ≤ 2 * b') (hX : 0 ≤ X)
    (hb' : b' * X ≤ x * b) : X / 3 ≤ a / w := by
  rw [le_div_iff₀ hw]
  linarith [mul_le_mul_of_nonneg_right hw' hX, mul_le_mul_of_nonneg_right hx hb.le]

end ThreeSimplifications
