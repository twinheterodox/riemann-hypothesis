module

public import AuxiliaryPrimes.Sweep
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Filter Real


def initSeq {M : ℕ} (ξ : DirichletCharacter ℂ M) (n : ℕ) : ℂ :=
  ξ.primitiveCharacter (n : ZMod ξ.conductor)

def nextSeq {M : ℕ} (q : ℕ) (ξ : DirichletCharacter ℂ M) (i : Fin 2) (n : ℕ) : ℂ :=
  initSeq ξ n * symbolAt q n ^ i.val

def smallSums (ε B Y : ℝ) (p : ℕ) [Fact p.Prime] (κ : ℕ → ℂ) : Prop :=
  ∀ y ∈ Set.Icc Y (Y ^ B),
    ‖mangoldtSum (Y ^ (400 * B)) κ p y‖ ≤ y ^ (1 / 2 + ε / 2) / 2

lemma init_norm {M : ℕ} [NeZero M] (ξ : DirichletCharacter ℂ M) (n : ℕ) :
    ‖initSeq ξ n‖ ≤ 1 := by
  have : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  exact ξ.primitiveCharacter.norm_le_one _

lemma next_norm {M q : ℕ} [NeZero M] (hq : q.Prime) (ξ : DirichletCharacter ℂ M)
    (i : Fin 2) (n : ℕ) : ‖nextSeq q ξ i n‖ ≤ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  unfold nextSeq symbolAt
  rw [norm_mul, norm_pow, ← jacobiSym.legendreSym.to_jacobiSym]
  apply (mul_le_mul_of_nonneg_right (init_norm ξ n) (by positivity)).trans
  rw [one_mul]
  exact pow_le_one₀ (norm_nonneg _) (norm_legendre q n)

def canPick (ε B Y : ℝ) (I : Type) : Prop :=
  ∀ (U : ℝ) (m b : ℕ), 0 < U → 0 < m → 8 ∣ m → b.Coprime m →
    log Y ^ 2 / 4 * log m ≤ log U → Y ^ (ε / 5) ≤ log U →
    log U ≤ Y ^ (ε / 5) * log Y ^ 2 →
    ∀ κ : I → ℕ → ℂ, (∀ i n, ‖κ i n‖ ≤ 1) →
      ∃ r ∈ candidatesAP m b U, safeAt U r ∧ ∀ [Fact r.Prime], ∀ i, smallSums ε B Y r (κ i)

lemma can_pick {ε B : ℝ} (I : Type) [Fintype I]
    (H : APSelection ε B (1 / 2) (Fintype.card I)) :
    ∀ᶠ Y in atTop, canPick ε B Y I := by
  filter_upwards [H] with Y h
  intro U m b hu hm h8 hco h1 h2 h3 κ hk
  let e := Fintype.equivFin I
  obtain ⟨hl,S,hS,hc,hg⟩ := h U m b hu hm h8 hco h1 h2 h3
    (fun k ↦ κ (e.symm k)) (fun k ↦ hk _)
  have hP : 0 < ((candidatesAP m b U).card : ℝ) := lt_of_lt_of_le (by positivity) hl
  have hs : 0 < (S.card : ℝ) := by linarith
  obtain ⟨r,hr⟩ := card_pos.mp (by exact_mod_cast hs : 0 < S.card)
  have hmem := hS hr
  have : Fact r.Prime := ⟨(in_AP hu.le hmem).1⟩
  refine ⟨r,hmem,(hg r hr).1,?_⟩
  intro inst i
  have hsum := (hg r hr).2 (e i)
  rw [e.symm_apply_apply] at hsum
  exact hsum

end AuxiliaryPrimes
