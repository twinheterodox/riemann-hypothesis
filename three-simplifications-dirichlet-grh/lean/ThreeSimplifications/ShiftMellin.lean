module

public import ThreeSimplifications.Power

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open MeasureTheory Set

theorem real_power_mellin (β r : ℝ) {s : ℂ} (hs : β < s.re) :
    HasMellin (fun x : ℝ ↦ ↑(r * x ^ β)) s (poleTerm β r s) := by
  refine mellin_congr (pole_mellin β r hs) ?_
  intro x hx
  dsimp
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (zero_lt_one.trans (mem_Ioi.mp hx)).le]

theorem cut_mellin (β r u : ℝ) {s : ℂ} (hs : β < s.re) :
    HasMellin (fun x : ℝ ↦ ↑(r * x ^ β * (1 - Real.cos (u * Real.log x)))) s
      (poleTerm β r s - pair β u r s) := by
  refine mellin_congr ((real_power_mellin β r hs).sub (cosine_mellin β u r hs)) ?_
  intro x _
  simp only [mul_sub, mul_one, Complex.ofReal_sub]

theorem mellin_finite {ι : Type*} {F : ι → ℝ → ℂ} {V : ι → ℂ} {s : ℂ} (P : Finset ι)
    (h : ∀ i ∈ P, HasMellin (F i) s (V i)) :
    HasMellin (fun x ↦ ∑ i ∈ P, F i x) s (∑ i ∈ P, V i) := by
  simp only [HasMellin, Finset.mul_sum]
  have hi := fun i (hi : i ∈ P) ↦ (h i hi).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).2

/-- Adding the cosine correction removes the real poles and inserts the
two translates with half the residue at each. -/
theorem shifted_mellin {g : ℝ → ℝ} {F : ℂ → ℂ} {P : Finset ℝ} {r : ℝ → ℝ}
    {θ : ℝ} (K u : ℝ) {s : ℂ} (hθ : θ < s.re) (hp : ∀ β ∈ P, β < s.re)
    (hg : HasMellin (fun x ↦ (g x : ℂ)) s (F s + principalSum P r s)) :
    HasMellin (fun x ↦ (perturbed g P r θ K u x : ℂ)) s (shifted F P r θ K u s) := by
  have h := (hg.sub (real_power_mellin θ (|K| + 1) hθ)).sub
    (mellin_finite P (fun β hb ↦ cut_mellin β (r β) u (hp β hb)))
  rw [Finset.sum_sub_distrib] at h
  have he : F s + principalSum P r s - poleTerm θ (↑(|K| + 1)) s -
      ((∑ β ∈ P, poleTerm β (r β) s) - ∑ β ∈ P, pair β u (r β) s) =
      shifted F P r θ K u s := by
    unfold principalSum poleTerm shifted
    unfold poleTerm
    ring
  rw [he] at h
  refine mellin_congr h ?_
  intro x hx
  simp only [perturbed, ite_eq_left (mem_Ioi.mp hx).le, Complex.ofReal_sub, Complex.ofReal_sum]

end ThreeSimplifications
