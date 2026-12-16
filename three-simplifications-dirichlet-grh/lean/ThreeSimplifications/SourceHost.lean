module

public import ThreeSimplifications.Realization
public import ThreeSimplifications.Interval
public import ThreeSimplifications.WindowTransform

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset DirichletCharacter

variable {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ) (j : ι)

open Classical in
/-- A host identifying the primitive characters by local factors. No
identity of prime sums or size bound on a retained prime sum is assumed. -/
def FamilyHost (C ε L x : ℝ) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (D : PrimeData Γ) (H : AddSubgroup Γ) (a : Γ) (T S R : Finset Γ)
    (m : ℕ) (v : Γ → ℝ) (W : Γ → H → ℕ → Γ → ℝ) (b h θ p E η : ℝ)
    (ψ : ι ↪ AddChar Γ ℂ) (κ : AddChar Γ ℂ → ℝ),
    let A := univ.map ψ
    let δ := 2 * (S.card : ℝ) / R.card
    let o := (R.card : ℝ) / (2 * Fintype.card H)
    let Z := univ.filter (fixed H) \ A
    Inputs D H a T S R m v W x b h θ p E ∧
    A ⊆ univ.filter (fixed H) ∧ (∀ ξ ∈ A, ξ a = 1) ∧
    Realizes d χ j D ψ x ∧ (∀ i, κ (ψ i) = w i) ∧
    (∀ ξ ∈ A, ξ ≠ 0 → ‖uniformShare T ξ - (κ ξ : ℂ)‖ ≤ η) ∧
    0 ≤ E ∧ E / (T.card * m * b) ≤ 10 * x ^ (1 / 2 + (C + 13 / 8) * ε) ∧
    x ^ (-ε) ≤ δ ∧ 0 ≤ p ∧ p ≤ 1 ∧ o ≤ L ∧ 0 ≤ θ ∧ 2 * R.card * (x + 1) * θ ≤ 1 / x ∧
    h / b ≤ L * x ^ (-1 / 2 + ε) ∧ η ≤ L * x ^ (-1 + ε) ∧
    (Z.card : ℝ) ≤ L ∧ ∀ ξ ∈ Z, ‖G D ξ x‖ ≤ x ^ (1 / 2 + ε)

def familyBudget (L : ℝ) : ℝ :=
  max L (max (Real.log 4 + 4) (4 * Fintype.card ι + ∑ i, ‖fixedCenter d χ j i‖))

theorem source_host_at (hw : w j = 1) {C ε L x : ℝ} (h : FamilyHost d χ w j C ε L x) :
    HostAt (realFamilySum d χ w j) C ε (familyBudget d χ j L) x := by
  classical
  obtain ⟨Γ, grp, fin, dec, D, H, a, T, S, R, m, v, W, b, h, θ, p, E, η, ψ, κ, z, ha,
    hi, hreal, hk, hu, hE, har, hδ, hp, hp', ho, hθ, hthin, hh, hη, hz, hm⟩ := h
  let A := univ.map ψ
  let B := A.erase 0
  have hb : B ⊆ A := erase_subset _ _
  let L' := familyBudget d χ j L
  have hL : L ≤ L' := le_max_left _ _
  have hL₁ : Real.log 4 + 4 ≤ L' := (le_max_left _ _).trans (le_max_right _ _)
  have hL₂ : 4 * Fintype.card ι + ∑ i, ‖fixedCenter d χ j i‖ ≤ L' :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hx : 1 ≤ x := by linarith [z.hx]
  have hx₀ := zero_le_one.trans hx
  refine ⟨Γ, grp, fin, dec, D, H, a, T, S, R, m, v, W, b, h, θ, p, E, η, A, B, κ, z, ha,
    hi, hb, fun ξ hξ ↦ hu ξ (hb hξ) (mem_erase.mp hξ).1, ?_,
    realized_real_sum d χ w j D ψ hw hreal κ hk, hE, har, hδ, hp, hp', ho.trans hL, hθ,
    hthin, hh.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hx₀ _)),
    (psi_upper D hx₀).trans (mul_le_mul_of_nonneg_right hL₁ hx₀),
    hη.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hx₀ _)),
    (realized_uniform_bound d χ j D ψ hx hreal B hb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₂ hx₀) (Real.sqrt_nonneg x)),
    hz.trans hL, hm⟩
  intro ξ hξ
  have heq : ξ = 0 := by
    by_contra hn
    exact (mem_sdiff.mp hξ).2 (mem_erase.mpr ⟨hn, (mem_sdiff.mp hξ).1⟩)
  subst ξ
  have hk₀ : κ 0 = 1 := by rw [← hreal.1, hk, hw]
  have hv : (↑(∑ t ∈ T, v t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_pos (fun t ht ↦ z.vpos ht) z.ht).ne'
  rw [hk₀, share, Complex.ofReal_one]
  simp only [AddChar.zero_apply, one_mul, ← Complex.ofReal_sum, div_self hv]

def FamilyIntervals (C ε : ℝ) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧
    ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), FamilyHost d χ w j C ε L x

theorem source_bound (hw : w j = 1) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (h : FamilyIntervals d χ w j C ε) :
    Windows (realFamilySum d χ w j) (1 / 2 + (C + 3) * ε) 1 (3 / 2) := by
  apply intervals _ _ _ hc he
  obtain ⟨L, hL, hy⟩ := h
  refine ⟨familyBudget d χ j L, hL.trans (le_max_left _ _), ?_⟩
  intro N
  obtain ⟨Y, hY, h⟩ := hy N
  exact ⟨Y, hY, fun x hx ↦ source_host_at d χ w j hw (h x hx)⟩

theorem source_zero_free (hj : d j = 1) (hw : w j = 1)
    (hn : ∀ i, i ≠ j → χ i ≠ 1) (hp : ∀ i, 0 < w i) (hc : Paired d χ w)
    {C : ℝ} (hC : 0 ≤ C)
    (har : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → FamilyIntervals d χ w j C ε)
    (i : ι) (z : ℂ) (hz : 1 / 2 < z.re) (hz' : z.re < 1) : LFunction (χ i) z ≠ 0 := by
  obtain ⟨δ, hδ, h⟩ := har
  have hpos : 0 < C + 3 := by linarith
  obtain ⟨ε, he, het⟩ := exists_between (lt_min hδ (div_pos (sub_pos.mpr hz) hpos))
  obtain ⟨hd, ht⟩ := lt_min_iff.mp het
  have hb := source_bound d χ w j hw hC he (h ε he hd)
  exact family_window d χ w j hj hw hn hp hc (by positivity) (by norm_num) hb i z
    (by linarith [(lt_div_iff₀ hpos).mp ht]) hz'

end ThreeSimplifications
