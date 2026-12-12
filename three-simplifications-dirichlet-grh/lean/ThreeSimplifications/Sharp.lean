module

public import ThreeSimplifications.Slopes

@[expose] public section
noncomputable section
namespace ThreeSimplifications

/-- A two-point input attains the loss, including when a bound vanishes. -/
theorem sharp (s U H : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ p a : Bool → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, a i ≤ s+U) ∧
      (∑ i, p i*a i = s) ∧ (∫ t in (0:ℝ)..H, below p a s t) = loss U H := by
  by_cases he : U+H = 0
  · have hu : U = 0 := by linarith
    have hh : H = 0 := by linarith
    subst U H
    refine ⟨fun i ↦ if i then 1 else 0,fun _ ↦ s,?_⟩
    simp [loss,Fintype.sum_bool]
  let p : Bool → ℝ := fun i ↦ if i then U/(U+H) else H/(U+H)
  let a : Bool → ℝ := fun i ↦ if i then s-H else s+U
  have h₁ : max (min H (s-(s-H))) 0 = H := by simp [max_eq_left hH]
  have h₂ : max (min H (s-(s+U))) 0 = 0 := max_eq_right ((min_le_right _ _).trans (by linarith))
  refine ⟨p,a,?_,?_,?_,?_,?_⟩
  · intro i; unfold p;split <;> positivity
  · simp [p,Fintype.sum_bool,← add_div, he]
  · intro i;unfold a;split <;> linarith
  · simp only [Fintype.sum_bool,p,a,ite_true,Bool.false_eq_true,ite_false]
    field_simp;ring
  rw [below_eq _ _ _ hH,Fintype.sum_bool]
  simp only [p,a,ite_true,Bool.false_eq_true,ite_false,h₁,h₂,mul_zero,add_zero,loss]
  ring

end ThreeSimplifications
