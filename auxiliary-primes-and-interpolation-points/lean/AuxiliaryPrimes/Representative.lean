module

public import AuxiliaryPrimes.Character

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real


def TwistStep : Prop :=
  ∀ (r p : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r), ξ.IsPrimitive → p.Prime →
    p ≠ 2 → ¬ p ∣ r → ∃ χ : DirichletCharacter ℂ (r * p), χ.IsPrimitive ∧ χ ≠ 1 ∧
      ∀ n : ℕ, χ (n : ZMod (r * p)) = ξ (n : ZMod r) * symbolAt p n

def Determined : Prop :=
  ∀ (r s m : ℕ) [NeZero r] [NeZero s] (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s), m ≠ 0 → χ.IsPrimitive → ψ.IsPrimitive →
      (∀ n : ℕ, n.Coprime m → χ (n : ZMod r) = ψ (n : ZMod s)) →
        (⟨r, χ⟩ : Σ k : ℕ, DirichletCharacter ℂ k) = ⟨s, ψ⟩

lemma unique_of_rep (hu : Determined) {m N : ℕ} (hm : m ≠ 0) (hN : 0 < N)
    {f : ℕ → ℂ} {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (he : ∀ n : ℕ, n.Coprime m → χ (n : ZMod N) = f n) :
    uniquePrimitive m f := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨N, hN, χ, ⟨hp, he⟩, hn, ?_⟩
  intro S hS ψ hψ
  have : NeZero S := ⟨hS.ne'⟩
  exact hu N S m χ ψ hm hp hψ.1 (fun n h ↦ (he n h).trans (hψ.2 n h).symm)

lemma unique_nonprincipal {m N : ℕ} [NeZero N] {f : ℕ → ℂ}
    (h : uniquePrimitive m f) {χ : DirichletCharacter ℂ N} (hp : represents m f χ) :
    χ ≠ 1 := by
  obtain ⟨r, -, ψ, -, hψ, he⟩ := h
  obtain ⟨heq,hval⟩ := Sigma.mk.inj_iff.mp (he N (NeZero.pos _) χ hp)
  subst r
  rwa [← eq_of_heq hval]

lemma coprime_eight {M n : ℕ} (h : n.Coprime (2 * M)) : n.Coprime (8 * M) := by
  rw [Nat.coprime_mul_iff_right] at h ⊢
  exact ⟨show n.Coprime (2 ^ 3) from h.1.pow_right _, h.2⟩

def extended (m : ℕ) (f : ℕ → ℂ) (level : ℕ) (g : ℕ → ℂ) : Prop :=
  uniquePrimitive m f ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    represents m f χ → N = level ∧ ∀ n : ℕ, χ (n : ZMod N) = g n

lemma extend_rep (hu : Determined) {m N : ℕ} (hm : m ≠ 0) (hN : 0 < N)
    {f g : ℕ → ℂ} {level : ℕ} {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (hl : N = level) (hg : ∀ n : ℕ, χ (n : ZMod N) = g n)
    (he : ∀ n : ℕ, n.Coprime m → χ (n : ZMod N) = f n) :
    extended m f level g := by
  refine ⟨unique_of_rep hu hm hN hp hn he, ?_⟩
  intro S inst ψ hψ
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨h1,h2⟩ := Sigma.mk.inj_iff.mp
    (hu N S m χ ψ hm hp hψ.1 (fun n h ↦ (he n h).trans (hψ.2 n h).symm))
  subst S
  rw [← eq_of_heq h2]
  exact ⟨hl,hg⟩

lemma exact_rep (ht : TwistStep) (hu : Determined)
    {M R q d : ℕ} [NeZero R] (hM : 0 < M) (hR : R ∣ 8 * M)
    (ξ : DirichletCharacter ℂ R) (hq : q.Prime) (hd : d.Prime)
    (hm : M.Coprime (q * d)) (ha : q % 8 = 3) (hb : d % 16 = 7)
    (i j : Fin 2) (hij : 0 < i.val + j.val) :
    extended (2 * M * q * d) (twist ξ q d i j)
      (ξ.conductor * q ^ i.val * d ^ j.val) (twist ξ.primitiveCharacter q d i j) := by
  have hq2 : q ≠ 2 := by omega
  have hd2 : d ≠ 2 := by omega
  have hm' : 2 * M * q * d ≠ 0 := by have := hq.pos; have := hd.pos; positivity
  have : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  have hc := ξ.primitiveCharacter_isPrimitive
  have hcop (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hcM : p.Coprime M) :
      ¬p ∣ ξ.conductor := by
    refine hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_right
      (ξ.conductor_dvd_level.trans hR) (coprime_eight ?_))
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hp Nat.prime_two).mpr h2,hcM⟩
  have hqf := hcop q hq hq2 (Nat.coprime_mul_iff_right.mp hm).1.symm
  have hdf := hcop d hd hd2 (Nat.coprime_mul_iff_right.mp hm).2.symm
  have hre (n : ℕ) (hn : n.Coprime (2 * M * q * d)) :
      ξ.primitiveCharacter (n : ZMod ξ.conductor) = ξ (n : ZMod R) := by
    have h1 := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hn).1).1
    have h2 := Nat.Coprime.coprime_dvd_right hR (coprime_eight h1)
    have h3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ.primitiveCharacter
      ξ.conductor_dvd_level (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr h2)
    simpa [DirichletCharacter.changeLevel_primitiveCharacter] using h3.symm
  have hf := NeZero.pos ξ.conductor
  obtain ⟨ψ, hψ, hψ1, eψ⟩ := ht ξ.conductor q ξ.primitiveCharacter hc hq hq2 hqf
  fin_cases i <;> fin_cases j
  · exact (by decide : ¬0 < (0 : Fin 2).val + (0 : Fin 2).val) hij |>.elim
  · obtain ⟨χ, hχ, hχ1, eχ⟩ := ht ξ.conductor d ξ.primitiveCharacter hc hd hd2 hdf
    refine extend_rep hu hm' (Nat.mul_pos hf hd.pos) hχ hχ1 ?_ ?_ ?_
    · simp
    · intro n; simp [twist, eχ]
    intro n hn
    simp [twist, eχ, hre n hn]
  · refine extend_rep hu hm' (Nat.mul_pos hf hq.pos) hψ hψ1 ?_ ?_ ?_
    · simp
    · intro n; simp [twist, eψ]
    intro n hn
    simp [twist, eψ, hre n hn]
  · have : NeZero (ξ.conductor * q) := ⟨(Nat.mul_pos hf hq.pos).ne'⟩
    have hdiff : ¬d ∣ q := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hd hq).mp h
      omega
    obtain ⟨χ, hχ, hχ1, eχ⟩ := ht _ d ψ hψ hd hd2 (fun h ↦
      (hd.dvd_mul.mp h).elim hdf hdiff)
    refine extend_rep hu hm' (Nat.mul_pos (Nat.mul_pos hf hq.pos) hd.pos) hχ hχ1 ?_ ?_ ?_
    · simp
    · intro n; simp [twist, eχ, eψ]
    intro n hn
    simp [twist, eχ, eψ, hre n hn]

lemma representative (ht : TwistStep) (hu : Determined)
    {M R q d : ℕ} [NeZero R] (hM : 0 < M) (hR : R ∣ 8 * M)
    (ξ : DirichletCharacter ℂ R) (hq : q.Prime) (hd : d.Prime)
    (hm : M.Coprime (q * d)) (ha : q % 8 = 3) (hb : d % 16 = 7)
    (i j : Fin 2) (hij : 0 < i.val + j.val) :
    uniquePrimitive (2 * M * q * d) (twist ξ q d i j) := by
  exact (exact_rep ht hu hM hR ξ hq hd hm ha hb i j hij).1

end AuxiliaryPrimes
