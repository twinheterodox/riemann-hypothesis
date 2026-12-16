module

public import ThreeSimplifications.SourceHost
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open DirichletCharacter
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n)

theorem primitive_inverse (k : ℕ) :
    (ψ⁻¹).primitiveCharacter k = conj (ψ.primitiveCharacter k) := by
  let d := ψ.conductor
  have hd : (ψ⁻¹).conductor = d := conductor_inv ψ
  have he (m : ℕ) (hm : m ∣ n) (ξ : DirichletCharacter ℂ m)
      (h : changeLevel hm ξ = ψ⁻¹) (heq : m = d) : ξ k = conj (ψ.primitiveCharacter k) := by
    subst m
    have hξ : ξ = ψ.primitiveCharacter⁻¹ := by
      apply changeLevel_injective hm
      rw [h, map_inv, changeLevel_primitiveCharacter]
    rw [hξ]
    exact (MulChar.star_apply' _ _).symm
  exact he _ _ _ (changeLevel_primitiveCharacter (ψ⁻¹)) hd

omit [NeZero n] in
def powerLevel (i : Subgroup.zpowers ψ) := i.val.conductor

instance powerLevel_ne (i : Subgroup.zpowers ψ) : NeZero (powerLevel ψ i) :=
  ⟨conductor_ne_zero _⟩

omit [NeZero n] in
def powerCharacter (i : Subgroup.zpowers ψ) : DirichletCharacter ℂ (powerLevel ψ i) :=
  i.val.primitiveCharacter

open Classical in
def powerWeight (i : Subgroup.zpowers ψ) : ℝ :=
  if i = 1 then 1 else 1 / ((3 * orderOf ψ + 1 : ℕ) : ℝ)

open Classical in
omit [NeZero n] in
theorem power_count : Fintype.card (Subgroup.zpowers ψ) = orderOf ψ := by
  exact Fintype.card_zpowers

omit [NeZero n] in
theorem power_primitive (i : Subgroup.zpowers ψ) : (powerCharacter ψ i).IsPrimitive := by
  exact primitiveCharacter_isPrimitive _

omit [NeZero n] in
theorem power_distinct :
    Function.Injective (fun i : Subgroup.zpowers ψ ↦
      (⟨powerLevel ψ i, powerCharacter ψ i⟩ : Σ m, DirichletCharacter ℂ m)) := by
  let recover : (Σ m, DirichletCharacter ℂ m) → DirichletCharacter ℂ n :=
    fun p ↦ if h : p.1 ∣ n then changeLevel h p.2 else 1
  have hr (i : Subgroup.zpowers ψ) :
      recover ⟨powerLevel ψ i, powerCharacter ψ i⟩ = i.val := by
    simp only [recover, powerLevel, powerCharacter, dite_eq_left (conductor_dvd_level i.val),
      changeLevel_primitiveCharacter]
  intro i j he
  exact Subtype.ext ((hr i).symm.trans ((congrArg recover he).trans (hr j)))

theorem power_nonprincipal (i : Subgroup.zpowers ψ) (hi : i ≠ 1) :
    powerCharacter ψ i ≠ 1 := by
  intro h
  apply hi
  apply Subtype.ext
  exact (changeLevel_primitiveCharacter i.val).symm.trans
    ((changeLevel_eq_one_iff (conductor_dvd_level i.val)).mpr h)

open Classical in
theorem power_paired : Paired (powerLevel ψ) (powerCharacter ψ) (powerWeight ψ) := by
  refine ⟨Equiv.inv _, fun i ↦ ⟨?_, fun k ↦ primitive_inverse i.val k⟩⟩
  change powerWeight ψ i⁻¹ = _
  simp [powerWeight]

open Classical in
theorem cyclic_zero_free {C : ℝ} (hC : 0 ≤ C)
    (har : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      FamilyIntervals (powerLevel ψ) (powerCharacter ψ) (powerWeight ψ) 1 C ε)
    (i : Subgroup.zpowers ψ) (z : ℂ) (hz : 1 / 2 < z.re) (hz' : z.re < 1) :
    LFunction (powerCharacter ψ i) z ≠ 0 := by
  have hj : powerLevel ψ 1 = 1 := DirichletCharacter.conductor_one
  have hw : powerWeight ψ 1 = 1 := by simp [powerWeight]
  have hp (k : Subgroup.zpowers ψ) : 0 < powerWeight ψ k := by
    unfold powerWeight
    split <;> positivity
  exact source_zero_free _ _ _ _ hj hw (power_nonprincipal ψ) hp (power_paired ψ)
    hC har i z hz hz'

end ThreeSimplifications
