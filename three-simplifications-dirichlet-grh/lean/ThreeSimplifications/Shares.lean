module

public import ThreeSimplifications.Average

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
variable {T : Finset Γ} {v : Γ → ℝ} {x b : ℝ}

omit [AddCommGroup Γ] [Fintype Γ] in
theorem deviations (ht : T.Nonempty) (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x * v t / b - x| ≤ 1) :
    (∑ t ∈ T, |v t - (∑ i ∈ T, v i) / T.card|) * (x-1) ≤ ∑ t ∈ T, v t := by
  let V := (∑ i ∈ T, v i) / T.card
  let r := b/x
  have hN : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  have hV : T.card * V = ∑ t ∈ T, v t := mul_div_cancel₀ _ hN.ne'
  have hx' : 0 < x := by linarith
  have hr : 0 < r := div_pos hb hx'
  have hr' : r*x = b := div_mul_cancel₀ _ hx'.ne'
  have hv (i : Γ) (hi : i ∈ T) : b-r ≤ v i ∧ v i ≤ b+r := by
    obtain ⟨_,h,g⟩ := bounds hx hb (ho i hi)
    rw [mul_add,mul_one,← mul_div_assoc,mul_one] at g
    unfold r;constructor <;> linarith
  have hl : b-r ≤ V := by
    apply le_of_mul_le_mul_left _ hN
    rw [hV,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi ↦ (hv i hi).1
  have hu : V ≤ b+r := by
    apply le_of_mul_le_mul_left _ hN
    rw [hV,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi ↦ (hv i hi).2
  have hp (i : Γ) (hi : i ∈ T) :
      |v i-V| *r ≤ r^2 - (v i-b)*(V-b) := by
    rcases le_total (v i) V with h|h
    · rw [abs_of_nonpos (by linarith : v i-V ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hv i hi).1) (sub_nonneg.mpr hu)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hv i hi).2) (sub_nonneg.mpr hl)]
  have hs := sum_le_sum hp
  rw [← sum_mul,sum_sub_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,← hV] at hs
  have hsum : (∑ i ∈ T, |v i-V|) ≤ T.card*r := by
    apply le_of_mul_le_mul_right _ hr
    nlinarith [mul_nonneg hN.le (sq_nonneg (V-b))]
  apply (mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ x-1)).trans
  rw [← hV,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hN.le

def uniformShare (T : Finset Γ) (χ : AddChar Γ ℂ) : ℂ := (∑ t ∈ T, χ t) / T.card

theorem share_error (ht : T.Nonempty) (hx : 3 ≤ x) (hb : 0 < b)
    (ho : ∀ t ∈ T, |x * v t / b - x| ≤ 1) (χ : AddChar Γ ℂ) :
    ‖share T v χ - uniformShare T χ‖ ≤ 1/(x-1) := by
  let W := ∑ t ∈ T, v t
  let V := W / T.card
  have hN : (T.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ht).ne'
  have hW : 0 < W := sum_pos (fun i hi ↦ (bounds hx hb (ho i hi)).1) ht
  have hw : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have he : share T v χ - uniformShare T χ =
      (∑ t ∈ T, χ t * ((v t - V : ℝ) : ℂ)) / (W : ℂ) := by
    simp only [Complex.ofReal_sub,mul_sub,sum_sub_distrib,← sum_mul]
    change (∑ t ∈ T, χ t * (v t : ℂ))/(W:ℂ) - (∑ t ∈ T, χ t)/T.card = _
    rw [show (V:ℂ) = (W:ℂ)/T.card by simp [V]]
    field_simp
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,
    div_le_div_iff₀ hW (by linarith : 0 < x-1),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by linarith : 0 ≤ x-1))
  simpa only [norm_mul,AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs] using
    deviations ht hx hb ho

theorem share_le_one (ht : T.Nonempty) (hv : ∀ t ∈ T, 0 < v t) (χ : AddChar Γ ℂ) :
    ‖share T v χ‖ ≤ 1 := by
  have hW := sum_pos hv ht
  rw [share,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,div_le_iff₀ hW,one_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht' ↦ ?_)
  rw [norm_mul,AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hv _ ht')]

end ThreeSimplifications
