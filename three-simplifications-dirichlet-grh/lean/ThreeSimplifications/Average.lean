module

public import ThreeSimplifications.Stages

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable {D : PrimeData Γ} {H : AddSubgroup Γ} {ι : Γ} {T S R : Finset Γ}
variable {m : ℕ} {v : Γ → ℝ} {w : Γ → H → ℕ → Γ → ℝ} {x b h θ p E : ℝ}

open Classical in
omit [DecidableEq Γ] in
theorem aggregate {I : Γ → H → ℕ → ℝ} {L M : Γ → H → ℝ} {A B : ℝ}
    (hf : ∀ t ∈ T, ∀ u : H, ∀ j ∈ range m, L t u ≤ I t u j + A * M t u + v t * B) :
    m * (∑ t ∈ T, ∑ u : H, L t u) ≤ (∑ t ∈ T, ∑ u : H, ∑ j ∈ range m, I t u j) +
      m * (A * (∑ t ∈ T, ∑ u : H, M t u) + Fintype.card H * ((∑ t ∈ T, v t) * B)) := by
  have hs := sum_le_sum fun t ht ↦ sum_le_sum (s := univ) fun u _ ↦ sum_le_sum (hf t ht u)
  simp only [sum_add_distrib,sum_const,card_range,card_univ,nsmul_eq_mul] at hs
  simpa only [mul_add,mul_sum,sum_mul,add_assoc,mul_left_comm] using hs

open Classical in
theorem normalise {N S F U m W : ℝ} (hN : 0 < N) (hS : 0 < S) (_hF : 0 < F)
    (hU : 0 < U) (hm : 0 < m) (hW : 0 < W) (E p h b x θ Ψ : ℝ) :
    (E * F * U + m * ((h + b / x) * (S * (N * p) * (Ψ * (2 * F))) +
      U * (W * (S * x * Real.log (1 + 1 / x) + (F - S) * (2 * F) * x * θ)))) / (m * (S * U * W)) =
    2 * E / (N * m * (W / N) * (2 * S / F)) +
    4 * (F / (2 * U)) * p * (h + b / x) * Ψ / (W / N) + x * Real.log (1 + 1 / x) + 4 * (F - S) * x * θ / (2 * S / F) := by
  field_simp
  ring

open Classical in
theorem common_scale (z : Inputs D H ι T S R m v w x b h θ p E) :
    let V := (∑ t ∈ T, v t) / T.card
    let δ := 2 * (S.card:ℝ) / R.card
    let o := (R.card:ℝ) / (2 * Fintype.card H)
    average D H ι T v x ≤
      2 * E / (T.card * m * V * δ) + 4 * o * p * (h + b / x) * psi D x / V + x * Real.log (1 + 1 / x) +
        4 * ((R.card:ℝ) - S.card) * x * θ / δ := by
  have hN : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr z.ht
  have hS : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr z.hs
  have hF : (0:ℝ) < R.card := by
    have := Fintype.card_pos (α := Γ)
    have := z.half
    exact_mod_cast (show 0 < R.card by omega)
  have hU : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hm : (0:ℝ) < m := by exact_mod_cast z.hm
  have hW := sum_pos (fun t ht ↦ z.vpos ht) z.ht
  have haux : (Fintype.card Γ : ℝ) = 2*R.card := by exact_mod_cast z.half
  have hmass := count_mass H ι z.sub z.spread (mass D x) (mass_nonneg D x)
  rw [total_mass] at hmass
  have hsum := aggregate (m := m) (T := T) (H := H) (v := v)
    (I := fun t u j ↦ ∑ g ∈ R, J D g (x*v t) (w t u j g))
    (L := fun t u ↦ ∑ g ∈ thick ι S t u.val, J D g (x*v t) (v t))
    (M := fun t u ↦ ∑ g ∈ thick ι S t u.val, mass D x g)
    (A := h+b/x) (B := S.card*x*Real.log (1+1/x)+((R.card:ℝ)-S.card)*Fintype.card Γ*x*θ)
    (fun _ ht u _ hj ↦ stage z ht u hj)
  rw [thick_identity D H ι v x z.hi z.sub (fun _ ↦ z.vpos) z.ht] at hsum
  have hh : 0 ≤ h+b/x := by have := z.hh;have := z.hb;have hx : 0 < x := by linarith [z.hx]
                            positivity
  have hu := hsum.trans (add_le_add z.input
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hmass hh) _) hm.le))
  rw [haux,← mul_assoc] at hu
  dsimp only
  rw [← normalise hN hS hF hU hm hW]
  exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hu)

end ThreeSimplifications
