module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real


def symbolAt (p n : ℕ) : ℂ := (jacobiSym (n : ℤ) p : ℤ)

def twist {R : ℕ} (ξ : DirichletCharacter ℂ R) (q d : ℕ) (i j : Fin 2) (n : ℕ) : ℂ :=
  ξ (n : ZMod R) * symbolAt q n ^ i.val * symbolAt d n ^ j.val

def represents (m : ℕ) (f : ℕ → ℂ) {N : ℕ} (χ : DirichletCharacter ℂ N) : Prop :=
  χ.IsPrimitive ∧ ∀ n : ℕ, n.Coprime m → χ (n : ZMod N) = f n

def uniquePrimitive (m : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ χ : DirichletCharacter ℂ N, represents m f χ ∧ χ ≠ 1 ∧
    ∀ N' : ℕ, 0 < N' → ∀ ψ : DirichletCharacter ℂ N', represents m f ψ →
      (⟨N, χ⟩ : Σ k : ℕ, DirichletCharacter ℂ k) = ⟨N', ψ⟩

def logarithmic {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1

def centered {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) *
    ((y : ℂ) / n - 1)) + y * logarithmic χ

def validPair (M : ℕ) (ε B Y : ℝ) (q d : ℕ) : Prop :=
  let z := Y ^ (ε / ((5 : ℕ) : ℝ))
  let U := exp z
  let V := exp (z * log Y ^ 2)
  let m := 2 * M * q * d
  q.Prime ∧ √U < q ∧ (q : ℝ) ≤ U ∧ q.Coprime M ∧ q % 8 = 3 ∧
  d.Prime ∧ √V < d ∧ (d : ℝ) ≤ V ∧ d.Coprime M ∧ d % 16 = 7 ∧
  q * (∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p ↦ 3 ≤ p ∧ p.Prime), p) ∣ d + 1 ∧
  ∀ i j : Fin 2, 0 < i.val + j.val →
    (∀ ξ : DirichletCharacter ℂ M, uniquePrimitive m (twist ξ q d i j) ∧
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), represents m (twist ξ q d i j) χ →
        χ ≠ 1 ∧ ∀ y ∈ Set.Icc Y (Y ^ B),
          ‖centered χ y‖ ≤ y ^ (1 / ((2 : ℕ) : ℝ) + ε / ((2 : ℕ) : ℝ)) ∧ ‖logarithmic χ‖ ≤ ((4 : ℕ) : ℝ) * log y) ∧
    (∀ (R : ℕ) [NeZero R] (ρ : DirichletCharacter ℂ R), R ∣ 8 * M → ρ.IsPrimitive →
      (∀ a : ZMod R, (ρ a).im = 0) → uniquePrimitive m (twist ρ q d i j) ∧
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), represents m (twist ρ q d i j) χ →
        ∀ s : ℂ, 1 - 1 / ((400 : ℕ) : ℝ) < s.re → |s.im| ≤ ((8 : ℕ) : ℝ) * M * U * V ^ j.val →
          DirichletCharacter.LFunction χ s ≠ 0)

end AuxiliaryPrimes
