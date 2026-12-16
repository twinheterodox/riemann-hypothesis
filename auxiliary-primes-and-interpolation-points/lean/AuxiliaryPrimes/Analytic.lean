module

public import AuxiliaryPrimes.Representative
public import AuxiliaryPrimes.Progression

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset Real


def truncated {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) *
    ((max (y / n - 1) 0 : ℝ) : ℂ)) + y * logarithmic χ

lemma truncation {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {y : ℝ} (hy : 0 ≤ y) :
    centered χ y = truncated χ y := by
  unfold centered truncated
  refine congrArg (· + (y : ℂ) * logarithmic χ) (sum_congr rfl ?_)
  intro n hn
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast ha
  have hny := (Nat.cast_le.mpr hb).trans (Nat.floor_le hy)
  rw [max_eq_left (sub_nonneg.mpr ((one_le_div hn').mpr hny))]
  simp

lemma valid_of_inputs (ht : TwistStep) (hu : Determined)
    {M q d : ℕ} {ε Y B : ℝ} (hM : 0 < M) (hy : 0 < Y)
    (hq : q.Prime) (ha : q % 8 = 3)
    (hl : Y ^ (ε / 5) / 2 < log q) (hr : log q ≤ Y ^ (ε / 5))
    (hd : d.Prime) (hb : d % 16 = 7)
    (hl' : Y ^ (ε / 5) * log Y ^ 2 / 2 < log d) (hr' : log d ≤ Y ^ (ε / 5) * log Y ^ 2)
    (hdq : q ∣ d + 1)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℝ) ≤ Y ^ (ε / 5) → p ∣ d + 1)
    (hc : M.Coprime (q * d))
    (hbound : ∀ (ξ : DirichletCharacter ℂ M) (i j : Fin 2), (i ≠ 0 ∨ j ≠ 0) →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        represents (2 * M * q * d) (twist ξ q d i j) χ → χ ≠ 1 →
        ∀ y : ℝ, Y ≤ y → y ≤ Y ^ B →
          ‖truncated χ y‖ ≤ y ^ (1 / 2 + ε / 2) ∧ ‖logarithmic χ‖ ≤ 4 * log y)
    (hzeros : ∀ (R : ℕ) [NeZero R] (ρ : DirichletCharacter ℂ R), R ∣ 8 * M → ρ.IsPrimitive →
      (∀ a : ZMod R, (ρ a).im = 0) → ∀ i j : Fin 2, (i ≠ 0 ∨ j ≠ 0) →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        represents (2 * M * q * d) (twist ρ q d i j) χ →
        ∀ s : ℂ, 1 - 1 / 400 < s.re →
          |s.im| ≤ 8 * M * exp (Y ^ (ε / 5)) * exp (Y ^ (ε / 5) * log Y ^ 2) ^ j.val →
          DirichletCharacter.LFunction χ s ≠ 0) :
    validPair M ε B Y q d := by
  have : NeZero M := ⟨hM.ne'⟩
  have hq' := prime_window hq hl hr
  have hd' := prime_window hd hl' hr'
  obtain ⟨hcq,hcd⟩ := Nat.coprime_mul_iff_right.mp hc
  refine ⟨hq,hq'.1,hq'.2,hcq.symm,ha,hd,hd'.1,hd'.2,hcd.symm,hb,
    full_progression (by positivity) hq hl hdq hs, ?_⟩
  intro i j hij
  have hn : i ≠ 0 ∨ j ≠ 0 := by omega
  constructor
  · intro ξ
    have hu' := representative ht hu hM (dvd_mul_left M 8) ξ hq hd hc ha hb i j hij
    refine ⟨hu', ?_⟩
    intro N inst χ he
    have hχ := unique_nonprincipal hu' he
    refine ⟨hχ, ?_⟩
    rintro y ⟨h1,h2⟩
    rw [truncation χ (hy.le.trans h1)]
    exact hbound ξ i j hn N χ he hχ y h1 h2
  · intro R inst ρ hR hp hreal
    exact ⟨representative ht hu hM hR ρ hq hd hc ha hb i j hij,
      hzeros R ρ hR hp hreal i j hn⟩

end AuxiliaryPrimes
