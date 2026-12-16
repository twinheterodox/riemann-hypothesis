module

public import ThreeSimplifications.Host
public import ThreeSimplifications.CharacterBound

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset Filter

theorem eventual_size_threshold {ε : ℝ} (he : 0 < ε) (L : ℝ) :
    ∀ᶠ x : ℝ in atTop, 33 + 6 * L ^ 2 * (L + 1) + (L + 2) * L ≤ x ^ (3 / 8 * ε) := by
  exact (tendsto_rpow_atTop (by linarith : 0 < 3 / 8 * ε)).eventually (eventually_ge_atTop _)

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
  {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

open Classical in
/-- The first inequality of the arithmetic corollary keeps the actual
discarded contribution. No estimate for discarded characters is needed. -/
theorem before_absorption (z : Inputs D H ι T S R m v w x b h θ p E)
    (A B : Finset (AddChar Γ ℂ)) (κ : AddChar Γ ℂ → ℝ) (η : ℝ)
    (ha : A ⊆ univ.filter (fixed H)) (hi : ∀ χ ∈ A, χ ι = 1)
    (hb : B ⊆ A) (hu : ∀ χ ∈ B, ‖uniformShare T χ - (κ χ : ℂ)‖ ≤ η)
    (ht : ∀ χ ∈ A \ B, share T v χ = (κ χ : ℂ))
    {C ε L : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (hl : 1 ≤ L)
    (hE : 0 ≤ E) (har : E / (T.card * m * b) ≤ 10 * x ^ (1 / 2 + (C + 13 / 8) * ε))
    (hδ : x ^ (-ε) ≤ 2 * (S.card : ℝ) / R.card)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ho : (R.card : ℝ) / (2 * Fintype.card H) ≤ L)
    (hθ : 0 ≤ θ) (hthin : 2 * R.card * (x + 1) * θ ≤ 1 / x)
    (hh : h / b ≤ L * x ^ (-1 / 2 + ε)) (hη : η ≤ L * x ^ (-1 + ε))
    (hlog : Real.log 4 + 4 ≤ L) (hfixed : 4 * B.card + ∑ χ ∈ B, ‖D.center χ‖ ≤ L)
    (hlarge : 33 + 6 * L ^ 2 * (L + 1) + (L + 2) * L ≤ x ^ (3 / 8 * ε)) :
    (∑ χ ∈ A, κ χ * (G D χ x).re) ≤
      (∑ χ ∈ univ.filter (fixed H) \ A, ‖share T v χ‖ * ‖G D χ x‖) +
        x ^ (1 / 2 + (C + 3) * ε) := by
  let X := x^(1/2+ε)
  let U := x^ε
  let Y := x^(1/2+(C+13/8)*ε)
  have hx := z.hx
  have hx' : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU : 1 ≤ U := Real.one_le_rpow hx1 he.le
  have hX : U ≤ X := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  have hN : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr z.ht
  have hv : 2*b ≤ 3*((∑ t ∈ T, v t)/T.card) := by
    rw [← mul_div_assoc,le_div_iff₀ hN,mul_comm (2*b),← nsmul_eq_mul,← sum_const,mul_sum]
    refine sum_le_sum fun t hT ↦ ?_
    have h0 := (bounds hx z.hb (z.order t hT)).2.1
    have h1 : b/x ≤ b/3 := by have := z.hb;gcongr
    linarith
  have hd := lt_of_lt_of_le (Real.rpow_pos_of_pos hx' (-ε)) hδ
  rw [Real.rpow_neg hx'.le,← one_div] at hδ
  have hdd : 1/(2*(S.card:ℝ)/R.card) ≤ U := by
    rw [div_le_iff₀ hd,mul_comm];exact (div_le_iff₀ (Real.rpow_pos_of_pos hx' ε)).mp hδ
  have hh' : x*h ≤ b*(L*X) := by
    have h1 := (div_le_iff₀ z.hb).mp hh
    apply (mul_le_mul_of_nonneg_left h1 hx'.le).trans
    rw [show X = x*x^(-1/2+ε) by rw [mul_comm x,← Real.rpow_add_one hx'.ne',
      show -1/2+ε+1 = 1/2+ε by ring]]
    exact le_of_eq (by ring)
  have hthin' : 4*((R.card:ℝ)-S.card)*x*θ ≤ 2 := by
    have hm' : 1/x ≤ 1 := div_le_self (by norm_num) hx1
    have h1 : ((R.card:ℝ)-S.card)*x ≤ R.card*(x+1) := by gcongr <;> linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hθ]
  rw [show -1+ε = ε-1 by ring,Real.rpow_sub hx',Real.rpow_one,← mul_div_assoc] at hη
  have hs : U*Real.sqrt x = X := by
    rw [Real.sqrt_eq_rpow];unfold U X;rw [← Real.rpow_add hx',add_comm ε]
  have hψ := (psi_upper D hx'.le).trans (mul_le_mul_of_nonneg_right hlog hx'.le)
  have hw := (retained_sum_bound D B hx1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfixed hx'.le) (Real.sqrt_nonneg x))
  have h1 := cost_bound hx hl hU hX hY z.hb hv hN (by exact_mod_cast z.hm : (0 : ℝ) < m)
    hd hE har hdd (by positivity) ho hp hp' z.hh hh' hψ hthin' hη (by positivity) hw hs
  have h0 := retained z A B κ η ha hi hb hu ht
  have hle := h1.trans (mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * U by
    exact mul_nonneg (by linarith) (by linarith)))
  have hpow : x ^ (3 / 8 * ε) * (Y * U) = x ^ (1 / 2 + (C + 3) * ε) := by
    unfold Y U
    rw [← Real.rpow_add hx', ← Real.rpow_add hx']
    congr 1
    ring
  rw [hpow] at hle
  linarith only [h0, hle]

end ThreeSimplifications
