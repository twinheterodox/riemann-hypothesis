module

public import ThreeSimplifications.Fourier

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

open Classical in
/-- Averages use the actual shares v(t) = a(t)/x. The raw contribution J
is scaled by the cardinality of R, the labels outside the first half. -/
structure Inputs (D : PrimeData Γ) (H : AddSubgroup Γ) (ι : Γ) (T S R : Finset Γ)
    (m : ℕ) (v : Γ → ℝ) (w : Γ → H → ℕ → Γ → ℝ) (x b h θ p E : ℝ) : Prop where
  hx : 3 ≤ x
  hb : 0 < b
  hh : 0 ≤ h
  ht : T.Nonempty
  hs : S.Nonempty
  hm : 0 < m
  hi : ι+ι = 0
  sub : ∀ s ∈ S, s ∈ H
  half : Fintype.card Γ = 2 * R.card
  spread : Spread H T p
  order : ∀ t ∈ T, |x * v t / b - x| ≤ 1
  inside : ∀ t ∈ T, ∀ u : H, thick ι S t u.val ⊆ R
  weight : ∀ t ∈ T, ∀ u : H, ∀ j ∈ range m, ∀ g ∈ R, 0 < w t u j g
  large : ∀ t ∈ T, ∀ u : H, ∀ j ∈ range m, ∀ g ∈ thick ι S t u.val, b ≤ w t u j g ∧ w t u j g ≤ b+h
  small : ∀ t ∈ T, ∀ u : H, ∀ j ∈ range m, ∀ g ∈ R \ thick ι S t u.val,
    ∀ χ, ‖G D χ (x*v t/w t u j g)‖ ≤ x*v t/w t u j g * θ
  input : (∑ t ∈ T, ∑ u : H, ∑ j ∈ range m, ∑ g ∈ R, J D g (x*v t) (w t u j g)) ≤
    E * R.card * Fintype.card H

variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

open Classical in
theorem bounds {y : ℝ} (hx : 3 ≤ x) (hb : 0 < b) (hy : |x * y / b - x| ≤ 1) :
    0 < y ∧ b ≤ y + b / x ∧ y ≤ b * (1 + 1 / x) := by
  have hx' : 0 < x := by linarith
  obtain ⟨hu,hl⟩ := abs_le.mp hy
  have hu' := (le_div_iff₀ hb).mp (show x-1 ≤ x*y/b by linarith)
  have hl' := (div_le_iff₀ hb).mp (show x*y/b ≤ x+1 by linarith)
  refine ⟨?_,?_,?_⟩
  · exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by linarith) hb) hu') hx'.le
  · field_simp;linarith
  · field_simp;linarith

variable (z : Inputs D H ι T S R m v w x b h θ p E)
include z

open Classical in
theorem Inputs.vpos {t : Γ} (ht : t ∈ T) : 0 < v t := by
  exact (bounds z.hx z.hb (z.order t ht)).1

open Classical in
theorem stage {t : Γ} (ht : t ∈ T) (u : H) {j : ℕ} (hj : j ∈ range m) :
    (∑ g ∈ thick ι S t u.val, J D g (x * v t) (v t)) ≤
    (∑ g ∈ R, J D g (x * v t) (w t u j g)) +
    (h + b / x) * (∑ g ∈ thick ι S t u.val, mass D x g) +
    v t * (S.card * x * Real.log (1 + 1 / x) + ((R.card:ℝ) - S.card) * Fintype.card Γ * x * θ) := by
  let L := thick ι S t u.val
  have hsub : L ⊆ R := z.inside t ht u
  have hcard : L.card = S.card := thick_card _ _ _ _
  have hx : 0 < x := by linarith [z.hx]
  have hb := z.hb
  have hh := z.hh
  obtain ⟨hv,hb₁,hb₂⟩ := bounds z.hx hb (z.order t ht)
  have hmain := sum_le_sum (s := L) (fun g hg ↦
    compare_weight D g (mul_pos hx hv) (z.weight t ht u j hj g (hsub hg)) hv rfl
      (h := h+b/x) (by linarith [(z.large t ht u j hj g hg).2]) (by positivity)
      ((div_le_iff₀ (z.weight t ht u j hj g (hsub hg))).mpr
        (hb₂.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (z.large t ht u j hj g hg).1 (by positivity)))))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,hcard,nsmul_eq_mul] at hmain
  have hthin := sum_le_sum (s := R \ L) (fun g hg ↦
    thin_bound D g (z.weight t ht u j hj g (mem_sdiff.mp hg).1) (z.small t ht u j hj g hg))
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),hcard] at hthin
  rw [← sum_sdiff hsub (f := fun g ↦ J D g (x*v t) (w t u j g))]
  change (∑ g ∈ L, J D g (x*v t) (v t)) ≤ _ + (h+b/x)*(∑ g ∈ L, mass D x g) + _
  linarith

end ThreeSimplifications
