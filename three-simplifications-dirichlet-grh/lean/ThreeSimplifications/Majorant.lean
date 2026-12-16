module

public import ThreeSimplifications.Modulation
public import ThreeSimplifications.DyadicIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open MeasureTheory Set Filter

def weightIntegral (R : ℝ → ℝ) (θ v : ℝ) := R v * v ^ (-θ) / v

/-- Finiteness of the majorant integral is explicit, since a Bochner
integral by itself is zero on nonintegrable functions in Lean. -/
def MajorantOn (g R : ℝ → ℝ) (θ η Y l : ℝ) : Prop :=
  (∀ v ∈ Icc Y (Y ^ l), 0 ≤ R v ∧ g v ≤ R v) ∧
    IntegrableOn (weightIntegral R θ) (Icc Y (Y ^ l)) ∧
    (∫ v in Icc Y (Y ^ l), weightIntegral R θ v) ≤ Y ^ η

def IntegralWindows (g : ℝ → ℝ) (θ l : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ ∃ R : ℝ → ℝ, MajorantOn g R θ η Y l

theorem dyadic_bound {g R : ℝ → ℝ} {θ η Y l x : ℝ} (hθ : 0 < θ)
    (hη : 0 < η) (hY : 1 < Y) (h : MajorantOn g R θ η Y l)
    (hx : 2 * Y ≤ x) (hx' : x ≤ Y ^ l) : dyadic g x ≤ x ^ (θ + η) := by
  have hx₀ : 0 < x := by linarith
  let D := Icc Y (Y ^ l)
  let f := fun v : ℝ ↦ (Ioc v (2 * v)).indicator (fun _ ↦ g v / v) x
  have hsub : D ⊆ Ioi (1 : ℝ) := fun v hv ↦ hY.trans_le hv.1
  obtain ⟨hr, hi, hi'⟩ := h
  have ht : IntegrableOn (D.indicator (weightIntegral R θ)) (Ioi 1) :=
    (hi.integrable_indicator measurableSet_Icc).integrableOn
  have hp := Real.rpow_pos_of_pos hx₀ θ
  by_cases hf : IntegrableOn f (Ioi 1)
  · change (∫ v in Ioi 1, f v) ≤ _
    calc
      _ ≤ ∫ v in Ioi 1, x ^ θ * (D.indicator (weightIntegral R θ)) v := by
        apply setIntegral_mono_on hf (ht.const_mul _) measurableSet_Ioi
        intro v hv
        have hv₀ := zero_lt_one.trans (mem_Ioi.mp hv)
        by_cases hw : x ∈ Ioc v (2 * v)
        · have hv' : v ∈ D := ⟨by linarith [hw.2], hw.1.le.trans hx'⟩
          obtain ⟨h₀, h₁⟩ := hr v hv'
          rw [show f v = _ from indicator_of_mem hw _, indicator_of_mem hv', weightIntegral,
            ← mul_div_assoc, Real.rpow_neg hv₀.le, ← div_eq_mul_inv, ← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hv₀.le
          apply h₁.trans
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hv₀ θ), mul_comm (x ^ θ)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₀.le hw.1.le hθ.le) h₀
        · change (Ioc v (2 * v)).indicator _ x ≤ _
          rw [indicator_of_notMem hw]
          apply mul_nonneg hp.le
          apply indicator_nonneg
          intro y hy
          have hy₀ := zero_lt_one.trans (mem_Ioi.mp (hsub hy))
          exact div_nonneg (mul_nonneg (hr y hy).1 (Real.rpow_pos_of_pos hy₀ _).le) hy₀.le
      _ ≤ x ^ (θ + η) := by
        rw [integral_const_mul, integral_indicator measurableSet_Icc,
          Measure.restrict_restrict_of_subset hsub, Real.rpow_add hx₀]
        exact mul_le_mul_of_nonneg_left
          (hi'.trans (Real.rpow_le_rpow (by linarith) (by linarith) hη.le)) hp.le
  · exact (integral_undef hf).le.trans (Real.rpow_pos_of_pos hx₀ _).le

theorem dyadic_windows {g : ℝ → ℝ} {θ η l k : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    (hk : k < l) (h : IntegralWindows g θ l) : Windows (dyadic g) (θ + η) 1 k := by
  obtain ⟨B, hb⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (sub_pos.mpr hk)).eventually
    (eventually_ge_atTop ((2 : ℝ) ^ k)))
  intro N
  obtain ⟨Y, hy, R, hr⟩ := h η hη (max N (max B 2))
  obtain ⟨hn, hB, hy'⟩ := (and_congr_right (fun _ ↦ max_le_iff)).mp (max_le_iff.mp hy)
  have hY : 1 < Y := by linarith
  have hY₀ := zero_lt_one.trans hY
  refine ⟨2 * Y, by linarith, ?_⟩
  intro x hx
  rw [one_mul]
  apply dyadic_bound hθ hη hY hr hx.1
  apply hx.2.trans
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hY₀.le]
  have hb' := hb Y hB
  rw [Real.rpow_sub hY₀] at hb'
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hY₀ _)).mp hb'

end ThreeSimplifications
