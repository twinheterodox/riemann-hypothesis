module

public import ThreeSimplifications.MomentCompare
public import ThreeSimplifications.GapPole

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Set MeasureTheory Filter Topology

variable {f : ℝ → ℝ} {s : ℂ} {p b r d B : ℝ} {T : ℕ → ℝ}

def bandIndex (r d T : ℝ) : ℕ := ⌊r * (1 - 6 * d) * Real.log T⌋₊

theorem index_tendsto (hd' : 12 * d < 1) (hr : 0 < r) (hT : Tendsto T atTop atTop) :
    Tendsto (fun j ↦ bandIndex r d (T j)) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp hT).const_mul_atTop
    (mul_pos hr (by linarith : 0 < 1 - 6 * d)))

theorem index_bounds (hd' : 12 * d < 1) (hr : 0 < r) (hT : Tendsto T atTop atTop)
    (k : ℕ) : ∀ᶠ j in atTop,
    let n := bandIndex r d (T j) - k
    (r * (1 - 6 * d) - 1) * Real.log (T j) ≤ n ∧
    (n : ℝ) ≤ r * (1 - 6 * d) * Real.log (T j) := by
  filter_upwards [(index_tendsto hd' hr hT).eventually (eventually_ge_atTop k),
    (Real.tendsto_log_atTop.comp hT).eventually (eventually_ge_atTop ((k : ℝ) + 1))] with j hj hL
  change (k : ℝ) + 1 ≤ Real.log (T j) at hL
  have h₀ : 0 ≤ Real.log (T j) := by linarith
  have hw : 0 < 1 - 6 * d := by linarith
  have ha := Nat.lt_floor_add_one (r * (1 - 6 * d) * Real.log (T j))
  have hb := Nat.floor_le (show 0 ≤ r * (1 - 6 * d) * Real.log (T j) by positivity)
  dsimp only
  rw [Nat.cast_sub hj]
  unfold bandIndex
  constructor <;> linarith

theorem moment_gap (hd : 0 < d) (hd' : 12 * d < 1)
    (hr : 0 < r) (hr' : 1 ≤ r * d ^ 2) (hp : 0 ≤ p) (hp' : p ≤ r + 1)
    (hb : b - B + 3 ≤ r * d ^ 2) (hs : s.re = B + r) (hT : Tendsto T atTop atTop)
    (hf : ∀ j, ∀ y ∈ Icc ((T j) ^ (1 - 12 * d)) (T j), f y ≤ 0)
    (h₀ : IntegrableOn (mKernel f b) (Ioi 1)) (h₁ : b < s.re)
    (h₂ : IntegrableOn (mKernel f s) (Ioi 1)) (h₃ : IntegrableOn (mKernel f s.re) (Ioi 1))
    (hreal : Summable fun n ↦ mMoment f s.re n * (p : ℂ) ^ n) :
    LocalGap (fun j ↦ bandIndex r d (T j)) p (mMoment f s) := by
  intro k
  let C := ∫ x in Ioi (1 : ℝ), ‖mKernel f b x‖
  have hC : Tendsto (fun j ↦ C * (2 * (T j)⁻¹)) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp hT).const_mul 2).const_mul C)
  have hn := (tendsto_sub_atTop_nat k).comp (index_tendsto hd' hr hT)
  have hu := (hreal.tendsto_atTop_zero.comp hn).norm.add hC
  rw [norm_zero, zero_add] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hu
  filter_upwards [index_bounds hd' hr hT k, hT.eventually (eventually_ge_atTop 1)] with j hj h
  exact moment_bound hd hd' hr hr' hp hp' hb hs h hj.1 hj.2 (hf j) h₀ h₁ h₂ h₃

end ThreeSimplifications
