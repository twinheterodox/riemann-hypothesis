module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ThreeSimplifications

variable {r d p b B t u m : ℝ}

theorem tilted_rate (hd : |d| ≤ 1) (hr : 0 < r) (hp : p ≤ r + 1)
    (hb : b - B + 3 ≤ r * d ^ 2) :
    p * Real.exp d - (B + r - b) ≤ r * (d + 2 * d ^ 2) := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hd)).2
  have hs : d ^ 2 ≤ 1 := by simpa using (sq_le_sq.mpr (show |d| ≤ |(1 : ℝ)| by simpa))
  have hv : Real.exp d ≤ 3 := by linarith [(abs_le.mp hd).2]
  have hu := mul_le_mul_of_nonneg_right hp (Real.exp_pos d).le
  linarith [mul_le_mul_of_nonneg_left he hr.le]

/-- Exponential decay outside a window for each logarithmic moment in
a band of orders near r times the midpoint of the logarithmic window. -/
theorem tail_rate (hd : 0 < d) (hd' : 12 * d < 1)
    (hr : 0 < r) (hr' : 1 ≤ r * d ^ 2) (hp : p ≤ r + 1) (hb : b - B + 3 ≤ r * d ^ 2)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hlo : (r * (1 - 6 * d) - 1) * u ≤ m)
    (hhi : m ≤ r * (1 - 6 * d) * u) (hout : t ≤ (1 - 12 * d) * u ∨ u ≤ t) :
    ∃ y : ℝ, (p * Real.exp y - (B + r - b)) * t - m * y ≤ -u := by
  have h : |d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases hout with hleft | hright
  · refine ⟨d, ?_⟩
    have ha := mul_le_mul_of_nonneg_right (tilted_rate h hr hp hb) ht
    have hx := mul_le_mul_of_nonneg_left hleft (show 0 ≤ r * (d + 2 * d ^ 2) by positivity)
    have hw : r * (d + 2 * d ^ 2) * (1 - 12 * d) - (r * (1 - 6 * d) - 1) * d ≤ -1 := by
      linarith [show 0 ≤ r * d ^ 3 by positivity]
    linarith [mul_le_mul_of_nonneg_right hw hu, mul_le_mul_of_nonneg_right hlo hd.le]
  · refine ⟨-d, ?_⟩
    have ha := mul_le_mul_of_nonneg_right (tilted_rate (d := -d) (by simpa using h) hr hp
      (by rwa [neg_sq])) ht
    have hs : r * (-d + 2 * (-d)^2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr.le (by nlinarith)
    have hx := mul_le_mul_of_nonpos_left hright hs
    have hw : r * (-d + 2 * (-d)^2) + r * (1 - 6 * d) * d ≤ -1 := by linarith
    linarith [mul_le_mul_of_nonneg_right hw hu, mul_le_mul_of_nonneg_right hhi hd.le]

end ThreeSimplifications
