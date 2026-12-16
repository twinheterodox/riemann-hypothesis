module

public import ThreeSimplifications.Translate

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) {S T : Finset Γ}
variable (v : Γ → ℝ) (x : ℝ)

open Classical in
/-- Fourier transform of the distribution of the actual shares of the tops. -/
def share (T : Finset Γ) (v : Γ → ℝ) (χ : AddChar Γ ℂ) :=
  (∑ t ∈ T, χ t * (v t : ℂ)) / ((∑ t ∈ T, v t : ℝ) : ℂ)

open Classical in
def average (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) (T : Finset Γ) (v : Γ → ℝ) (x : ℝ) :=
  (∑ χ : AddChar Γ ℂ, if fixed H χ then χ ι * share T v χ * G D χ x else 0).re

open Classical in
omit [DecidableEq Γ] in
theorem weight_char (hi : ι + ι = 0) {s : Γ} (hs : s ∈ H)
    (hv : 0 < ∑ t ∈ T, v t) (χ : AddChar Γ ℂ) :
    (∑ t ∈ T, ∑ u : H, χ (-(ι + u.val + s - t)) * ((v t:ℂ) * G D χ x)) =
      (Fintype.card H : ℂ) * ((∑ t ∈ T, v t : ℝ) : ℂ) *
        (if fixed H χ then χ ι * share T v χ * G D χ x else 0) := by
  simp only [← sum_mul,translate_char H ι hi hs]
  by_cases h : fixed H χ
  · simp only [h,ite_true,share]
    have h0 : ((∑ t ∈ T, v t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    rw [show (Fintype.card H : ℂ) * ((∑ t ∈ T, v t : ℝ) : ℂ) *
      (χ ι * ((∑ t ∈ T, χ t * (v t:ℂ))/((∑ t ∈ T, v t : ℝ) : ℂ)) * G D χ x) =
      ((Fintype.card H : ℂ) * χ ι) * (∑ t ∈ T, χ t * (v t:ℂ)) * G D χ x by
        field_simp]
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp [h]

open Classical in
theorem thick_identity (hi : ι + ι = 0) (hs : ∀ s ∈ S, s ∈ H)
    (hv : ∀ t ∈ T, 0 < v t) (ht : T.Nonempty) :
    (∑ t ∈ T, ∑ u : H, ∑ g ∈ thick ι S t u.val, J D g (x * v t) (v t)) =
      S.card * (Fintype.card H : ℝ) * (∑ t ∈ T, v t) * average D H ι T v x := by
  have hsum (s : Γ) (hs' : s ∈ S) :
      (∑ t ∈ T, ∑ u : H, J D (ι+u.val+s-t) (x*v t) (v t)) =
        (Fintype.card H : ℝ) * (∑ t ∈ T, v t) * average D H ι T v x := by
    simp_rw [J]
    conv_lhs =>
      arg 2
      ext t
      rw [← Complex.re_sum,sum_comm]
    rw [← Complex.re_sum,sum_comm]
    have key (χ : AddChar Γ ℂ) :
        (∑ t ∈ T, ∑ u : H, χ (-(ι+u.val+s-t)) * ((v t:ℂ)*G D χ (x*v t / v t))) =
          (Fintype.card H : ℂ) * ((∑ t ∈ T, v t : ℝ) : ℂ) *
          (if fixed H χ then χ ι * share T v χ * G D χ x else 0) := by
      refine Eq.trans (sum_congr rfl fun t ht' ↦ ?_) (weight_char D H ι v x hi (hs s hs') (sum_pos hv ht) χ)
      rw [mul_div_cancel_right₀ _ (hv t ht').ne']
    simp only [key,← mul_sum,average]
    simp [Complex.mul_re]
  simp only [thick_sum]
  calc
    _ = ∑ s ∈ S, ∑ t ∈ T, ∑ u : H, J D (ι+u.val+s-t) (x*v t) (v t) := by
      rw [sum_comm (s := S)]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [sum_congr rfl hsum,sum_const,nsmul_eq_mul]
      ring

end ThreeSimplifications
