module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset MeasureTheory
variable {I J : Type*} [Fintype I] [Fintype J] {H U s d η e : ℝ}

def below (p a : I → ℝ) (s t : ℝ) := ∑ i, if a i < s-t then p i else 0

def loss (U H : ℝ) := U*H/(U+H)

theorem slice_integrable (p a s : ℝ) (hH : 0 ≤ H) :
    IntervalIntegrable (fun t ↦ if a < s - t then p else 0) volume 0 H := by
  have he : (fun t ↦ if a < s-t then p else 0) = (Set.Iio (s-a)).indicator (fun _ ↦ p) := by
    ext t; simp [Set.indicator,lt_sub_comm]
  rw [he,intervalIntegrable_iff_integrableOn_Ioc_of_le hH]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH).mp intervalIntegrable_const).indicator measurableSet_Iio

theorem slice_integral (p a s : ℝ) (hH : 0 ≤ H) :
    (∫ t in (0:ℝ)..H, if a < s - t then p else 0) = p * max (min H (s - a)) 0 := by
  have he : (fun t ↦ if a < s-t then p else 0) = (Set.Iio (s-a)).indicator (fun _ ↦ p) := by
    ext t; simp [Set.indicator,lt_sub_comm]
  rw [he,intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Iio,Set.Ioo_inter_Iio,setIntegral_const,smul_eq_mul,
    Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal',mul_comm]

theorem below_int (p a : I → ℝ) (s : ℝ) (hH : 0 ≤ H) :
    IntervalIntegrable (below p a s) volume 0 H := by
  have hi := IntervalIntegrable.sum univ (f := fun i t ↦ if a i < s-t then p i else 0)
    (fun i _ ↦ slice_integrable (p i) (a i) s hH)
  have he : below p a s = ∑ i, (fun t ↦ if a i < s-t then p i else 0) := by
    ext t; simp [below,Finset.sum_apply]
  rw [he];exact hi

theorem below_eq (p a : I → ℝ) (s : ℝ) (hH : 0 ≤ H) :
    (∫ t in (0:ℝ)..H, below p a s t) = ∑ i, p i * max (min H (s - a i)) 0 := by
  unfold below
  rw [intervalIntegral.integral_finsetSum (f := fun i t ↦ if a i < s-t then p i else 0)
    (fun i _ ↦ slice_integrable (p i) (a i) s hH)]
  exact sum_congr rfl fun i _ ↦ slice_integral _ _ _ hH

theorem shortfall (p a : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (ha : ∀ i, a i ≤ s + U) (hs : s ≤ ∑ i, p i * a i) :
    (∫ t in (0:ℝ)..H, below p a s t) ≤ loss U H := by
  rw [below_eq _ _ _ hH,loss]
  by_cases h : H = 0
  · subst H;simp
  have hu : 0 < U+H := add_pos_of_nonneg_of_pos hU (lt_of_le_of_ne hH (Ne.symm h))
  apply (le_div_iff₀ hu).mpr
  have hh (i : I) : max (min H (s-a i)) 0 * (U+H) ≤ (s-a i+U)*H := by
    rcases le_total (s-a i) 0 with he|he
    · rw [max_eq_right ((min_le_right _ _).trans he),zero_mul]
      exact mul_nonneg (by linarith [ha i]) hH
    rw [max_eq_left (le_min hH he)]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left H (s-a i)) hU,
      mul_le_mul_of_nonneg_right (min_le_right H (s-a i)) hH]
  rw [sum_mul]
  calc
    _ ≤ ∑ i, p i * ((s-a i+U)*H) := sum_le_sum fun i _ ↦ by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hh i) (hp i)
    _ = ((∑ i, p i)*s-(∑ i, p i*a i)+(∑ i, p i)*U)*H := by
      simp only [mul_add,mul_sub,← mul_assoc,sum_add_distrib,sum_sub_distrib,← sum_mul]
    _ ≤ _ := by rw [ht];exact mul_le_mul_of_nonneg_right (by linarith) hH

theorem integrated_rank (p a : I → ℝ) (q l : J → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hq : ∀ j, 0 ≤ q j) (hq' : ∑ j, q j = 1)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (ha : ∀ i, a i ≤ s + U) (hs : s ≤ ∑ i, p i * a i)
    (hl : ∀ j, s - H ≤ l j) (hd : d < 1)
    (hr : ∀ t ∈ Set.Icc 0 H, (1 - d) * below q l s t ≤ η + 4 * Real.sqrt e + 4 * below p a s t) :
    s - (∑ j, q j * l j) ≤ ((η + 4 * Real.sqrt e) * H + 4 * loss U H) / (1 - d) := by
  have hu := shortfall p a hp ht hU hH ha hs
  have hv : s - (∑ j, q j*l j) ≤ ∫ t in (0:ℝ)..H, below q l s t := by
    rw [below_eq _ _ _ hH]
    calc
      _ = ∑ j, q j*(s-l j) := by simp only [mul_sub,sum_sub_distrib,← sum_mul,hq',one_mul]
      _ ≤ _ := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (by rw [min_eq_right (by linarith [hl j] : s-l j ≤ H)];exact le_max_left _ _) (hq j)
  have hm := intervalIntegral.integral_mono_on hH ((below_int q l s hH).const_mul (1-d))
    (intervalIntegrable_const.add ((below_int p a s hH).const_mul 4)) hr
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
    ((below_int p a s hH).const_mul 4),intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul] at hm
  apply (le_div_iff₀ (by linarith : 0 < 1-d)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-d)]

end ThreeSimplifications
