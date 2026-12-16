module

public import ThreeSimplifications.Weight

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

open Classical in
def thick (ι : Γ) (S : Finset Γ) (t u : Γ) : Finset Γ :=
  S.image fun s ↦ ι+u+s-t

open Classical in
omit [Fintype Γ] in
theorem thick_sum {R : Type*} [AddCommMonoid R] (ι : Γ) (S : Finset Γ) (t u : Γ) (f : Γ → R) :
    ∑ g ∈ thick ι S t u, f g = ∑ s ∈ S, f (ι + u + s - t) := by
  apply sum_image
  exact fun _ _ _ _ h ↦ add_left_cancel (sub_left_inj.mp h)

open Classical in
omit [Fintype Γ] in
theorem thick_card (ι : Γ) (S : Finset Γ) (t u : Γ) :
    (thick ι S t u).card = S.card := by
  apply card_image_of_injective
  exact fun _ _ h ↦ add_left_cancel (sub_left_inj.mp h)

variable (H : AddSubgroup Γ) (ι : Γ) {S T : Finset Γ}

open Classical in
omit [DecidableEq Γ] in
theorem translate_sum (t : Γ) {s : Γ} (hs : s ∈ H) (f : Γ → ℝ) :
    ∑ u : H, f (ι + u.val + s - t) = ∑ g, if t - (ι - g) ∈ H then f g else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun u _ ↦ ι+u.val+s-t)
  · intro u _
    simp only [mem_filter,mem_univ,true_and]
    rw [show t-(ι-(ι+u.val+s-t)) = u.val+s by abel]
    exact H.add_mem u.property hs
  · intro u _ v _ he
    exact Subtype.ext (add_left_cancel (add_right_cancel (sub_left_inj.mp he)))
  · intro g hg
    refine ⟨⟨t-(ι-g)-s,H.sub_mem (mem_filter.mp hg).2 hs⟩,mem_univ _,?_⟩
    dsimp;abel
  · intros; rfl

open Classical in
def Spread (H : AddSubgroup Γ) (T : Finset Γ) (p : ℝ) : Prop :=
  ∀ q, ((T.filter fun t ↦ t-q ∈ H).card : ℝ) ≤ T.card * p

open Classical in
theorem count_mass {p : ℝ} (hs : ∀ s ∈ S, s ∈ H) (hp : Spread H T p)
    (f : Γ → ℝ) (hf : ∀ g, 0 ≤ f g) :
    (∑ t ∈ T, ∑ u : H, ∑ g ∈ thick ι S t u.val, f g) ≤
      S.card * (T.card * p) * ∑ g, f g := by
  calc
    _ = ∑ t ∈ T, (S.card : ℝ) * ∑ g, if t-(ι-g) ∈ H then f g else 0 := by
      apply sum_congr rfl
      intro t _
      simp only [thick_sum]
      rw [sum_comm]
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun s h ↦ translate_sum H ι t (hs s h) f
    _ = S.card * ∑ g, ((T.filter fun t ↦ t-(ι-g) ∈ H).card : ℝ) * f g := by
      rw [← mul_sum,sum_comm]
      simp [← sum_filter]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hp _) (hf g)

open Classical in
def fixed (H : AddSubgroup Γ) (χ : AddChar Γ ℂ) := χ.compAddMonoidHom H.subtype = 0

open Classical in
omit [DecidableEq Γ] in
theorem translate_char (hi : ι + ι = 0) {s : Γ} (hs : s ∈ H) (t : Γ) (χ : AddChar Γ ℂ) :
    (∑ u : H, χ (-(ι + u.val + s - t))) =
      if fixed H χ then (Fintype.card H : ℂ) * (χ ι * χ t) else 0 := by
  have he : -ι = ι := neg_eq_of_add_eq_zero_left hi
  have hu : (∑ u : H, χ (-u.val)) = if fixed H χ then (Fintype.card H : ℂ) else 0 := by
    have h := AddChar.sum_eq_ite (χ.compAddMonoidHom H.subtype)
    rw [← Equiv.sum_comp (Equiv.neg H) (χ.compAddMonoidHom H.subtype)] at h
    exact h
  have hf (u : H) : χ (-(ι+u.val+s-t)) = χ (-u.val) * (χ (-s) * (χ ι * χ t)) := by
    rw [show -(ι+u.val+s-t) = -u.val+(-s+(-ι+t)) by abel,he]
    simp only [AddChar.map_add_eq_mul]
  simp only [hf,← sum_mul,hu]
  split
  · rename_i h
    have hz : χ (-s) = 1 := congrArg (fun ψ : AddChar H ℂ ↦ ψ ⟨-s,H.neg_mem hs⟩) h
    rw [hz,one_mul]
  · rw [zero_mul]

end ThreeSimplifications
