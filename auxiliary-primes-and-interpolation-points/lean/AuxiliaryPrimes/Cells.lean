module

public import AuxiliaryPrimes.Labels

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real

variable {α : Type*} [Fintype α] [DecidableEq α]

def isolated (S : Finset α) (a : α) (ω : α → Fin 3) : Prop :=
  ∀ x ∈ S, ω x = if x = a then 2 else 0

def cellOK (S A : Finset α) (ω : α → Fin 3) : Prop :=
  if A = ∅ then ∀ x ∈ S, ω x = 0 else ∃ a ∈ A, isolated S a ω

omit [Fintype α] in
lemma cell_local (S A : Finset α) : DependsOn (cellOK S A) S := by
  intro ω ω' h
  unfold cellOK isolated
  split
  · exact propext (forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [h x hx])
  · exact propext (exists_congr fun a ↦ and_congr_right fun _ ↦
      forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [h x hx])

lemma isolated_mass (δ : ℝ) (S : Finset α) {a : α} (ha : a ∈ S) :
    mass (draw δ) (isolated S a) = 7 * δ / 10 * (1 - δ) ^ (S.card - 1) := by
  unfold draw isolated
  rw [mass_sites (label_total δ) S (fun x j ↦ j = if x = a then 2 else 0)]
  simp only [label_exact]
  rw [← mul_prod_erase _ _ ha, ← card_erase_of_mem ha]
  congr 1
  · norm_num [label]
  · rw [← prod_const]
    refine prod_congr rfl fun i hi ↦ ?_
    simp [label, (mem_erase.mp hi).1]

omit [Fintype α] in
lemma unique_site {S A : Finset α} (hA : A ⊆ S) (ω : α → Fin 3) :
    flag (∃ a ∈ A, isolated S a ω) = ∑ a ∈ A, flag (isolated S a ω) := by
  by_cases h : ∃ a ∈ A, isolated S a ω
  · rw [flag_true h]
    obtain ⟨a, ha, hi⟩ := h
    rw [sum_eq_single_of_mem a ha, flag_true hi]
    intro b _ hne
    apply flag_false
    intro hb
    have h1 := hi a (hA ha)
    have h2 := hb a (hA ha)
    simp only [hne.symm, ↓reduceIte] at h1 h2
    exact (by decide : (2 : Fin 3) ≠ 0) (h1.symm.trans h2)
  rw [flag_false h]
  exact (sum_eq_zero fun a ha ↦ flag_false (fun hh ↦ h ⟨a, ha, hh⟩)).symm

lemma cell_mass (δ : ℝ) (S A : Finset α) (hA : A ⊆ S) :
    mass (draw δ) (cellOK S A) =
      if A = ∅ then (1 - δ) ^ S.card
      else A.card * (7 * δ / 10) * (1 - δ) ^ (S.card - 1) := by
  by_cases h : A = ∅
  · subst A
    unfold cellOK draw
    simp only [↓reduceIte]
    rw [mass_sites (label_total δ) S (fun _ j ↦ j = 0)]
    simp [label_exact, label]
  simp only [cellOK, h, ↓reduceIte, mass_flag, unique_site hA]
  rw [mean_sum (draw δ) A (fun a ω ↦ flag (isolated S a ω)), mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a ha ↦ ?_
  exact (mass_flag _ _).symm.trans (isolated_mass δ S (hA ha))

lemma cell_probability {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1 / 100)
    {S A : Finset α} (hA : A ⊆ S) (hS : S.card = ⌈δ⁻¹⌉₊)
    (hn : A = ∅ ∨ S.card / 2 ≤ A.card) :
    (1 : ℝ) / 9 ≤ mass (draw δ) (cellOK S A) := by
  rw [cell_mass δ S A hA]
  have he := small_empty hl hu
  split
  · rw [hS]; linarith
  · rename_i ha
    have h := hn.resolve_left ha
    rw [hS] at h ⊢
    refine (parity_count hl hu).trans ?_
    have hp : (1 : ℝ) / 3 ≤ (1 - δ) ^ (⌈δ⁻¹⌉₊ - 1) := he.trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _))
    gcongr

omit [Fintype α] in
lemma cell_trace {S A : Finset α} {ω : α → Fin 3} (h : cellOK S A ω) :
    ∀ x ∈ S, (ω x ≠ 0 ↔ ω x = 2) := by
  intro x hx
  unfold cellOK at h
  split at h
  · simp [h x hx]
  · obtain ⟨a, _, ha⟩ := h
    rw [ha x hx]
    split <;> decide

end AuxiliaryPrimes
