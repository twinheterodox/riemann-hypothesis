module

public import ThreeSimplifications.Costs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset Filter

open Classical in
theorem at_host {g : ℝ → ℝ} {C ε L x : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (hl : 1 ≤ L) (hz : HostAt g C ε L x) :
    g x ≤ (33 + 6 * L ^ 2 * (L + 1) + (L + 2) * L + L) * x ^ (1 / 2 + (C + 21 / 8) * ε) := by
  obtain ⟨Γ,grp,fin,dec,D,H,ι,T,S,R,m,v,w,b,h,θ,p,E,η,A,B,κ,z,
    ha,hi,hb,hu,ht,hg,hE,har,hδ,hp,hp',ho,hθ,hthin,hh,hψ,hη,hw,hz',hm⟩ := hz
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
  have h1 := cost_bound hx hl hU hX hY z.hb hv hN (by exact_mod_cast z.hm : (0:ℝ) < m)
    hd hE har hdd (by positivity) ho hp hp' z.hh hh' hψ hthin' hη (by positivity) hw hs
  let Z := univ.filter (fixed H) \ A
  have h2 : (∑ χ ∈ Z, ‖share T v χ‖ * ‖G D χ x‖) ≤ L*(Y*U) := by
    have hxy := hY.trans (le_mul_of_one_le_right (by linarith : 0 ≤ Y) hU)
    calc
      _ ≤ ∑ _χ ∈ Z, X := sum_le_sum fun χ hχ ↦
        (mul_le_of_le_one_left (norm_nonneg _) (share_le_one z.ht (fun _ h ↦ z.vpos h) χ)).trans (hm χ hχ)
      _ = Z.card * X := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have h0 := retained z A B κ η ha hi hb hu ht
  rw [hg,show x^(1/2+(C+21/8)*ε) = Y*U by unfold Y U;rw [← Real.rpow_add hx'];congr 1;ring]
  linarith only [h0,h1,h2]

end ThreeSimplifications
