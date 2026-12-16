module

public import ThreeSimplifications.Retained
public import ThreeSimplifications.Chain
public import ThreeSimplifications.Data

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset

theorem cost_bound {x L U X Y b V N m δ E o p h ψ F S θ η W : ℝ}
    (hx : 3 ≤ x) (hL : 1 ≤ L) (hU : 1 ≤ U) (hX : U ≤ X) (hY : X ≤ Y)
    (hb : 0 < b) (hv : 2 * b ≤ 3 * V) (hN : 0 < N) (hm : 0 < m) (hd : 0 < δ)
    (_he : 0 ≤ E) (ha : E / (N * m * b) ≤ 10 * Y) (hδ : 1 / δ ≤ U)
    (ho : 0 ≤ o) (ho' : o ≤ L) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hh : 0 ≤ h) (hh' : x * h ≤ b * (L * X)) (hψ : ψ ≤ L * x)
    (ht : 4 * (F - S) * x * θ ≤ 2) (hη : η ≤ L * U / x)
    (hw : 0 ≤ W) (hw' : W ≤ L * x * Real.sqrt x) (hs : U * Real.sqrt x = X) :
    2 * E / (N * m * V * δ) + 4 * o * p * (h + b / x) * ψ / V + x * Real.log (1 + 1 / x) + 4 * (F - S) * x * θ / δ +
      (η + 1 / (x - 1)) * W ≤ (33 + 6 * L ^ 2 * (L + 1) + (L + 2) * L) * (Y * U) := by
  have hx' : 0 < x := by linarith
  have hV : 0 < V := by linarith
  have hl : 0 < L := by linarith
  have hu : 0 < U := by linarith
  have hxx : 1 ≤ X := hU.trans hX
  have hy : 0 ≤ Y := by linarith
  have ha' : 2*E/(N*m*V*δ) ≤ 30*(Y*U) := by
    calc
      _ = 2 * (E/(N*m*b)) * (b/V) * (1/δ) := by field_simp
      _ ≤ 2 * (10*Y) * (3/2) * U := by
        have h : b/V ≤ 3/2 := by rw [div_le_iff₀ hV]; linarith
        gcongr
      _ = _ := by ring
  have hh'' : (h+b/x)*x/V ≤ (L+1)*X*(3/2) := by
    rw [div_le_iff₀ hV,add_mul,div_mul_cancel₀ _ hx'.ne']
    calc
      _ ≤ b*(L*X)+b*X := add_le_add (by rwa [mul_comm]) (le_mul_of_one_le_right hb.le hxx)
      _ = (L+1)*X*b := by ring
      _ ≤ _ := by rw [mul_assoc _ (3/2) V];exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hp'' : 4*o*p*(h+b/x)*ψ/V ≤ 6*L^2*(L+1)*X := by
    calc
      _ ≤ 4*o*p*(h+b/x)*(L*x)/V := by gcongr
      _ = 4*o*p*L*((h+b/x)*x/V) := by ring
      _ ≤ 4*L*1*L*((L+1)*X*(3/2)) := by gcongr
      _ = _ := by ring
  have hlog : x*Real.log (1+1/x) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/x)) hx'.le).trans
    rw [add_sub_cancel_left,mul_one_div,div_self hx'.ne']
  have hthin := calc
    4*(F-S)*x*θ/δ ≤ 2/δ := by gcongr
    _ ≤ 2*U := by rw [show 2/δ = 2*(1/δ) by ring];gcongr
  have hη' : η+1/(x-1) ≤ (L+2)*U/x := by
    have h : 1/(x-1) ≤ 2*U/x := by
      rw [div_le_div_iff₀ (by linarith : 0 < x-1) hx']
      nlinarith
    apply (add_le_add hη h).trans
    exact le_of_eq (by ring)
  have hw'' := calc
    (η+1/(x-1))*W ≤ (L+2)*U/x*(L*x*Real.sqrt x) := by gcongr
    _ = (L+2)*L*X := by rw [← hs];field_simp
  have hxy : X ≤ Y*U := hY.trans (le_mul_of_one_le_right hy hU)
  have hxy' := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 6*L^2*(L+1))
  have hxy'' := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ (L+2)*L)
  linarith only [ha',hp'',hlog,hthin,hw'',hxy,hxy',hxy'',hX,hU]

end ThreeSimplifications
