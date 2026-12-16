module

public import ThreeSimplifications.CharacterBound
public import ThreeSimplifications.RealFamily
public import ThreeSimplifications.Translate

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open DirichletCharacter Finset

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (D : PrimeData Γ) (ψ : AddChar Γ ℂ)

open Classical in
def localValue (ψ : AddChar Γ ℂ) (I : AddSubgroup Γ) (a : Γ) : ℂ :=
  if fixed I ψ then ψ a else 0

open Classical in
/-- Finite character orthogonality at one inertia coset. -/
theorem coset_mean {n : ℕ} (I : AddSubgroup Γ) (a : Γ)
    (h : D.localSet n = univ.image (fun u : I ↦ a + u.val)) :
    A D ψ n = localValue ψ I a := by
  classical
  have hinj : Function.Injective (fun u : I ↦ a + u.val) :=
    fun _ _ he ↦ Subtype.ext (add_left_cancel he)
  have he : (∑ u : I, ψ u.val) =
      if ψ.compAddMonoidHom I.subtype = 0 then (Fintype.card I : ℂ) else 0 :=
    AddChar.sum_eq_ite (ψ.compAddMonoidHom I.subtype)
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  rw [A, h, sum_image hinj.injOn, card_image_of_injective _ hinj, card_univ]
  simp only [AddChar.map_add_eq_mul, ← mul_sum, he, localValue, fixed]
  by_cases ht : ψ.compAddMonoidHom I.subtype = 0 <;> simp [ht, hn]

open Classical in
/-- At the prime powers used in a sum, the local data are the inertia
coset and the primitive Euler factor attached to the retained character. -/
def Represents (x : ℝ) {q : ℕ} (ξ : DirichletCharacter ℂ q) : Prop :=
  ∀ n : ℕ, Λ n ≠ 0 → (n : ℝ) < x →
    n ∈ D.P ∧ ∃ (I : AddSubgroup Γ) (a : Γ),
      D.localSet n = univ.image (fun u : I ↦ a + u.val) ∧ localValue ψ I a = ξ n

theorem host_prime_sum {x : ℝ} {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (h : Represents D ψ x ξ) :
    (∑ n ∈ D.P, A D ψ n * ((Λ n * max (x / n - 1) 0 : ℝ) : ℂ)) = primeSum ξ x := by
  have hn (n : ℕ) (h₁ : Λ n ≠ 0) : 0 < n := by
    by_contra! hh
    have hz := Nat.eq_zero_of_le_zero hh
    simp [hz, Λ] at h₁
  have hz (n : ℕ) (h₁ : Λ n ≠ 0) (h₂ : ¬(n : ℝ) < x) : max (x / n - 1) 0 = 0 := by
    have h₃ : (0 : ℝ) < n := by exact_mod_cast hn n h₁
    exact max_eq_right (sub_nonpos.mpr ((div_le_one h₃).mpr (le_of_not_gt h₂)))
  unfold primeSum smoothedSum
  rw [tsum_eq_sum (s := D.P)]
  · apply sum_congr rfl
    intro n _
    change _ = (ξ n * (Λ n : ℂ)) * ramp n x
    by_cases h₁ : Λ n = 0
    · simp [h₁]
    by_cases h₂ : (n : ℝ) < x
    · obtain ⟨_, I, a, ha, he⟩ := h n h₁ h₂
      rw [coset_mean D ψ I a ha, he, Complex.ofReal_mul, mul_assoc]
      rfl
    simp [ramp, hz n h₁ h₂]
  · intro n hnot
    change (ξ n * (Λ n : ℂ)) * ramp n x = 0
    by_cases h₁ : Λ n = 0
    · simp [h₁]
    have h₂ : ¬(n : ℝ) < x := fun ht ↦ hnot (h n h₁ ht).1
    simp [ramp, hz n h₁ h₂]

end ThreeSimplifications
