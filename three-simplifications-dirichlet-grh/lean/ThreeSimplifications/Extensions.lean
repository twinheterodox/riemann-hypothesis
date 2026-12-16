module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Finset

variable {S Q : Type*} [AddCommGroup S] [AddCommGroup Q]

def restriction (ξ : AddChar (S × Q) ℂ) := ξ.compAddMonoidHom (AddMonoidHom.inr S Q)

def extension (χ : AddChar S ℂ) (ω : AddChar Q ℂ) : AddChar (S × Q) ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.fst S Q) + ω.compAddMonoidHom (AddMonoidHom.snd S Q)

theorem restriction_extension (χ : AddChar S ℂ) (ω : AddChar Q ℂ) :
    restriction (extension χ ω) = ω := by
  apply AddChar.ext
  intro q
  change χ 0 * ω q = ω q
  simp

theorem recover_extension (ξ : AddChar (S × Q) ℂ) :
    extension (ξ.compAddMonoidHom (AddMonoidHom.inl S Q)) (restriction ξ) = ξ := by
  apply AddChar.ext
  rintro ⟨a, b⟩
  change ξ (a, 0) * ξ (0, b) = ξ (a, b)
  rw [← AddChar.map_add_eq_mul]
  simp

variable [Fintype S] [Fintype Q]

open Classical in
def extensions (S : Type*) [AddCommGroup S] [Fintype S] (ω : AddChar Q ℂ) :=
  univ.filter (fun ξ : AddChar (S × Q) ℂ ↦ restriction ξ = ω)

/-- After quotienting by the translation subgroup, the choices of
extension are exactly the characters of the sign factor. -/
theorem extension_count (ω : AddChar Q ℂ) : (extensions S ω).card = Fintype.card S := by
  classical
  rw [← AddChar.card_eq (α := S), ← card_univ]
  symm
  apply card_bij (fun χ _ ↦ extension χ ω)
  · exact fun χ _ ↦ mem_filter.mpr ⟨mem_univ _, restriction_extension χ ω⟩
  · intro χ _ ψ _ he
    apply AddChar.ext
    intro a
    have h : χ a * ω 0 = ψ a * ω 0 := congrArg (fun ξ : AddChar (S × Q) ℂ ↦ ξ (a, 0)) he
    simpa using h
  intro ξ hξ
  refine ⟨ξ.compAddMonoidHom (AddMonoidHom.inl S Q), mem_univ _, ?_⟩
  rw [← (mem_filter.mp hξ).2, recover_extension]

open Classical in
/-- Counts for a four-element sign group. No hypothesis that the retained
characters have pairwise distinct restrictions is needed. -/
theorem discarded_counts (hS : Fintype.card S = 4)
    (A : Finset (AddChar (S × Q) ℂ)) (hA : A.card = Fintype.card Q)
    (h₀ : 0 ∈ A) (he : ∀ ξ ∈ A, restriction ξ = 0 → ξ = 0) :
    let Z := univ \ A
    let U := Z ∩ extensions S (0 : AddChar Q ℂ)
    U.card = 3 ∧ (Z \ U).card = 3 * (Fintype.card Q - 1) := by
  classical
  intro Z U
  have hZ : Z.card = 4 * Fintype.card Q - Fintype.card Q := by
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
      AddChar.card_eq, Fintype.card_prod, hS, hA]
  have hue : U = (extensions S (0 : AddChar Q ℂ)).erase 0 := by
    ext ξ
    simp only [U, Z, mem_inter, mem_sdiff, mem_univ, true_and, mem_erase]
    constructor
    · exact fun h ↦ ⟨fun ht ↦ h.1 (ht.symm ▸ h₀), h.2⟩
    exact fun h ↦ ⟨fun ha ↦ h.1 (he ξ ha (mem_filter.mp h.2).2), h.2⟩
  have htriv : 0 ∈ extensions S (0 : AddChar Q ℂ) :=
    mem_filter.mpr ⟨mem_univ _, AddChar.ext _ _ fun _ ↦ rfl⟩
  have hu : U.card = 3 := by
    rw [hue, card_erase_of_mem htriv, extension_count, hS]
  refine ⟨hu, ?_⟩
  rw [card_sdiff_of_subset (show U ⊆ Z from inter_subset_left), hu, hZ]
  omega

end ThreeSimplifications
