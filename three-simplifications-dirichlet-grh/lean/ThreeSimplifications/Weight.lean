module

public import ThreeSimplifications.Primes

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable (D : PrimeData Γ) {a w v x b h θ : ℝ}

open Classical in
theorem weight_kernel (a n : ℝ) (hw : 0 < w) :
    w * max (a / w / n - 1) 0 = max (a / n - w) 0 := by
  rw [mul_max_of_nonneg _ _ hw.le, mul_sub, mul_one, mul_zero,
    ← mul_div_assoc, mul_div_cancel₀ _ hw.ne']

open Classical in
theorem expansion (g : Γ) (a : ℝ) (hw : 0 < w) :
    J D g a w = (∑ n ∈ D.P, K D n g * (Λ n * max (a / n - w) 0)) +
      (∑ χ : AddChar Γ ℂ, χ (-g) * ((a : ℂ) * D.center χ)).re - a * Real.log (a / w) := by
  have he (χ : AddChar Γ ℂ) : χ (-g) * ((w : ℂ) * G D χ (a/w)) =
      (∑ n ∈ D.P, χ (-g) * A D χ n * ((Λ n * max (a/n-w) 0 : ℝ) : ℂ)) +
      χ (-g) * ((a : ℂ) * D.center χ) -
      if χ = 0 then ((a * Real.log (a/w) : ℝ) : ℂ) else 0 := by
    rw [G,mul_sub,mul_add,mul_sub,mul_add,mul_sum,mul_sum]
    congr 1
    · congr 1
      · apply sum_congr rfl
        intro n _
        rw [← weight_kernel a n hw]
        push_cast
        ring
      rw [← mul_assoc (w : ℂ),← Complex.ofReal_mul,mul_div_cancel₀ _ hw.ne']
    by_cases hz : χ = 0
    · subst χ
      simp only [ite_true,AddChar.zero_apply,one_mul]
      rw [← Complex.ofReal_mul,← mul_assoc,mul_div_cancel₀ _ hw.ne']
    simp [hz]
  unfold J
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  simp only [← sum_mul,local_kernel,Complex.sub_re,Complex.add_re,Complex.re_sum,
    ← Complex.ofReal_mul,Complex.ofReal_re]

open Classical in
theorem compare_term (hax : a = x * v) (hv : 0 < v) (hl : w ≤ v + h) (hh : 0 ≤ h)
    {n : ℕ} (hn : 0 < n) :
    Λ n * max (a / n - v) 0 ≤ Λ n * max (a / n - w) 0 + h * (if (n:ℝ) ≤ x then Λ n else 0) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  split
  · rw [mul_comm h,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hm
    exact max_le (by linarith [le_max_left (a/n-w) (0:ℝ)]) (by linarith [le_max_right (a/n-w) (0:ℝ)])
  have ha : a / n ≤ v := (div_le_iff₀ hp).mpr (by rw [hax,mul_comm v];gcongr;linarith)
  rw [max_eq_right (by linarith : a/n-v ≤ 0),mul_zero,mul_zero,add_zero]
  exact mul_nonneg hm (le_max_right _ _)

open Classical in
theorem compare_weight (g : Γ) (ha : 0 < a) (hw : 0 < w) (hv : 0 < v)
    (hax : a = x * v) (hl : w ≤ v + h) (hh : 0 ≤ h) (hr : v / w ≤ 1 + 1 / x) :
    J D g a v ≤ J D g a w + h * mass D x g + a * Real.log (1 + 1 / x) := by
  rw [expansion D g a hv,expansion D g a hw]
  have hlog : Real.log (a/w) - Real.log (a/v) ≤ Real.log (1+1/x) := by
    rw [← Real.log_div (by positivity) (by positivity),show a/w/(a/v) = v/w by field_simp]
    exact Real.log_le_log (by positivity) hr
  have hs : (∑ n ∈ D.P, K D n g * (Λ n * max (a/n-v) 0)) ≤
      (∑ n ∈ D.P, K D n g * (Λ n * max (a/n-w) 0)) + h*mass D x g := by
    rw [mass,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have he := mul_le_mul_of_nonneg_left (compare_term hax hv hl hh (D.positive n hn)) (K_nonneg D n g)
    linarith
  linarith [mul_le_mul_of_nonneg_left hlog ha.le]

open Classical in
omit [DecidableEq Γ] in
theorem thin_bound (g : Γ) (hw : 0 < w) (ht : ∀ χ, ‖G D χ (a / w)‖ ≤ a / w * θ) :
    -(Fintype.card Γ : ℝ) * a * θ ≤ J D g a w := by
  rw [J,Complex.re_sum]
  have hs : (∑ _ : AddChar Γ ℂ, -(a*θ)) = -(Fintype.card Γ : ℝ)*a*θ := by
    simp [AddChar.card_eq];ring
  rw [← hs]
  apply sum_le_sum
  intro χ _
  have h := (abs_le.mp (Complex.abs_re_le_norm (χ (-g)*((w:ℂ)*G D χ (a/w))))).1
  rw [norm_mul,AddChar.norm_apply,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hw] at h
  have hu := mul_le_mul_of_nonneg_left (ht χ) hw.le
  rw [← mul_assoc,mul_div_cancel₀ _ hw.ne'] at hu
  linarith

end ThreeSimplifications
