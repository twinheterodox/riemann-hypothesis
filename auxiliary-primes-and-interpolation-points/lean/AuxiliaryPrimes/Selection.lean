module

public import AuxiliaryPrimes.Saving
public import AuxiliaryPrimes.Chords

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Finset

/-- The progression and size constraints for the first prime. -/
def First (M U q : ℕ) :=
  q.Prime ∧ U < q^2 ∧ q ≤ U ∧ q.Coprime M ∧ q % 8 = 3

/-- The product includes the odd primes up to z. The extra condition is
divisibility of d + 1 by the full modulus including q. -/
def Second (M U q z d : ℕ) :=
  d.Prime ∧ U < d^2 ∧ d ≤ U ∧ d.Coprime M ∧ d % 16 = 7 ∧
    q * (∏ p ∈ (range (z+1)).filter (fun p ↦ 3 ≤ p ∧ p.Prime), p) ∣ d + 1

variable {α ι : Type*} [Fintype α]

/-- A finite version of the two choices in Section 4. The second stage can
depend on the entire first choice. Q and R are drawn from the progressions,
and E and F bound exclusions supplied by the zero-density analysis. -/
theorem two_primes (D : Moduli α) (M z U V k l : ℕ) (Z : ℝ) (hz : 0 ≤ Z)
    (hp : ∀ i, (D.p i : ℝ) ≤ Z)
    (Q E : Finset ℕ) (R F : ℕ → Finset ℕ)
    (I J : Finset ι) (A : ι → Test α) (B : ℕ → ι → Test α)
    (hq : ∀ q ∈ Q, First M U q)
    (hb : (E.card : ℝ) + (∑ i ∈ I, budget U k Z (A i)) < Q.card)
    (hd : ∀ q ∈ Q, ∀ d ∈ R q, Second M V q z d)
    (hc : ∀ q ∈ Q, q ∉ E → passes D I A q →
      ((F q).card : ℝ) + (∑ i ∈ J, budget V l Z (B q i)) < (R q).card) :
    ∃ q d, First M U q ∧ Second M V q z d ∧
      q ∈ Q ∧ d ∈ R q ∧ q ∉ E ∧ d ∉ F q ∧ passes D I A q ∧ passes D J (B q) d := by
  obtain ⟨q,hQ,he,ha⟩ := choose_stage D U k Z hz hp I A Q E
    (fun q h ↦ ⟨(hq q h).1.pos,(hq q h).2.2.1⟩) hb
  obtain ⟨d,hR,hf,ha'⟩ := choose_stage D V l Z hz hp J (B q) (R q) (F q)
    (fun d h ↦ ⟨(hd q hQ d h).1.pos,(hd q hQ d h).2.2.1⟩) (hc q hQ he ha)
  exact ⟨q,d,hq q hQ,hd q hQ d hR,hQ,hR,he,hf,ha,ha'⟩

/-- Signed remainder identity on any cutoff containing the support of
the positive part. The coefficient a n absorbs Λ(n)χ(n). -/
theorem transfer (P : Finset ℕ) (a : ℕ → ℂ) (y r : ℝ) (L : ℂ)
    (h : ‖∑ n ∈ P, a n * ((min 1 (y / n) : ℝ) : ℂ)‖ ≤ r / 2)
    (ht : ‖(y : ℂ) * (-L - ∑ n ∈ P, a n / n)‖ ≤ r / 2) :
    let G := (∑ n ∈ P, a n * ((max (y / n - 1) 0 : ℝ) : ℂ)) + (y : ℂ) * L
    G = -(∑ n ∈ P, a n * ((min 1 (y / n) : ℝ) : ℂ)) -
      (y : ℂ) * (-L - ∑ n ∈ P, a n / n) ∧ ‖G‖ ≤ r := by
  intro G
  have hx (n : ℕ) : max (y/n-1) 0 = y/n - min 1 (y/n) := by
    rcases le_total 1 (y/n) with h|h
    · rw [min_eq_left h,max_eq_left (by linarith)]
    · rw [min_eq_right h,max_eq_right (by linarith),sub_self]
  have he : (∑ n ∈ P, a n * ((max (y/n-1) 0 : ℝ) : ℂ)) =
      (y : ℂ)*(∑ n ∈ P, a n / n) - ∑ n ∈ P, a n * ((min 1 (y/n) : ℝ) : ℂ) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [hx,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have hg : G = -(∑ n ∈ P, a n * ((min 1 (y/n) : ℝ) : ℂ)) -
      (y : ℂ)*(-L - ∑ n ∈ P, a n / n) := by unfold G;rw [he];ring
  refine ⟨hg,?_⟩
  rw [hg]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  linarith

end AuxiliaryPrimes
