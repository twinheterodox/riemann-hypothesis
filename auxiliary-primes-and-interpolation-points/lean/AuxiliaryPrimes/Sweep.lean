module

public import AuxiliaryPrimes.Count
public import AuxiliaryPrimes.Character

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter Finset Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2


def candidatesAP (m b : ℕ) (U : ℝ) :=
  (Icc 1 ⌊U⌋₊).filter fun p ↦ p.Prime ∧ p % m = b % m ∧ √U < p

def safeAt (U : ℝ) (p : ℕ) : Prop :=
  ∀ (f : ℕ) [NeZero (f * p)] (χ : DirichletCharacter ℂ (f * p)), (f : ℝ) ≤ √U →
    χ.IsPrimitive → ∀ s : ℂ, 1 - 1 / ((400 : ℕ) : ℝ) < s.re →
      |s.im| ≤ √U * U → DirichletCharacter.LFunction χ s ≠ 0

def RejectBound (C : ℝ) : Prop :=
  ∀ (Q F : ℝ) (S : Finset ℕ), 3 ≤ Q →
    (∀ p ∈ S, p.Prime ∧ F < p ∧ ∃ (N f : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ N),
      N = f * p ∧ (f : ℝ) ≤ F ∧ ψ.IsPrimitive ∧ (N : ℝ) ≤ Q ∧ ¬ ZeroFreeBox Q ψ) →
    (S.card : ℝ) ≤ C * Q ^ (1 / 4 : ℝ)

lemma in_AP {m b p : ℕ} {U : ℝ} (hu : 0 ≤ U) (h : p ∈ candidatesAP m b U) :
    p.Prime ∧ p % m = b % m ∧ √U < p ∧ (p : ℝ) ≤ U := by
  obtain ⟨h₁,hp,hb,h₂⟩ := mem_filter.mp h
  exact ⟨hp,hb,h₂,(Nat.cast_le.mpr (mem_Icc.mp h₁).2).trans (Nat.floor_le hu)⟩

lemma safe_set {C U : ℝ} (hc : RejectBound C) (hu : 4 ≤ U) (m b : ℕ) :
    ∃ D : Finset ℕ, (D.card : ℝ) ≤ C * U ^ (3 / 8 : ℝ) ∧
      ∀ p ∈ candidatesAP m b U, p ∉ D → safeAt U p := by
  classical
  let D := (candidatesAP m b U).filter fun p ↦ ¬safeAt U p
  have hU : 0 < U := by linarith
  have h3 : 3 ≤ √U * U := by
    have := Real.one_le_sqrt.mpr (show 1 ≤ U by linarith)
    nlinarith
  have he : (√U * U) ^ (1 / 4 : ℝ) = U ^ (3 / 8 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_add_one hU.ne', ← rpow_mul hU.le]
    ring_nf
  refine ⟨D, ?_, fun p h hn ↦ Classical.byContradiction fun hx ↦ hn (mem_filter.mpr ⟨h,hx⟩)⟩
  rw [← he]
  apply hc _ (√U) D h3
  intro p hp
  obtain ⟨h,hbad⟩ := mem_filter.mp hp
  obtain ⟨hp',-,hl,hr⟩ := in_AP hU.le h
  refine ⟨hp',hl,?_⟩
  by_contra hn
  apply hbad
  intro f inst χ hf hχ
  change ZeroFreeBox (√U * U) χ
  by_contra hχ'
  have hN : ((f * p : ℕ) : ℝ) ≤ √U * U := by push_cast; gcongr
  exact hn ⟨f * p,f,inst,χ,rfl,hf,hχ,hN,hχ'⟩

def APSelection (ε B η : ℝ) (K : ℕ) : Prop :=
  ∀ᶠ Y : ℝ in atTop, ∀ (U : ℝ) (m b : ℕ), 0 < U → 0 < m → 8 ∣ m → b.Coprime m →
    log Y ^ 2 / ((4 : ℕ) : ℝ) * log m ≤ log U → Y ^ (ε / ((5 : ℕ) : ℝ)) ≤ log U →
    log U ≤ Y ^ (ε / ((5 : ℕ) : ℝ)) * log Y ^ 2 →
    ∀ κ : Fin K → ℕ → ℂ, (∀ i n, ‖κ i n‖ ≤ 1) →
      let P := candidatesAP m b U
      U ^ (1 - ε / (((128000 : ℕ) : ℝ) * B)) ≤ P.card ∧
      ∃ S ⊆ P, (1 - η) * P.card ≤ (S.card : ℝ) ∧
        ∀ (r : ℕ) [Fact r.Prime], r ∈ S →
          safeAt U r ∧ ∀ i, ∀ y ∈ Set.Icc Y (Y ^ B),
            ‖mangoldtSum (Y ^ (((400 : ℕ) : ℝ) * B)) (κ i) r y‖ ≤ y ^ (1 / ((2 : ℕ) : ℝ) + ε / ((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)

lemma selection_of_density (hp : PNTAPRelW) (hE : Formalism.ZeroFreeDirichlet.ExcBound)
    {C ε B η : ℝ} (hc : 0 ≤ C) (hr : RejectBound C) (he : 0 < ε)
    (he' : ε < 1 / 52) (hB : 1 ≤ B) (K : ℕ) (hη : 0 < η) : APSelection ε B η K := by
  obtain ⟨ha,hb⟩ := small_gamma he he' hB
  have hx := tendsto_rpow_atTop (show 0 < ε / 5 by linarith)
  unfold APSelection
  filter_upwards [hx.eventually_ge_atTop (log 4), progression_screen he he' hB K hc hη,
    enough_primes hp hE he (half_pos ha) (by linarith)] with Y h4 hsel hcount
  intro U m b hu hm h8 hco hm' hlo hhi κ hk P
  have hu' : 4 ≤ U := (log_le_log_iff (by norm_num) hu).mp (h4.trans hlo)
  have heq : P = PPset m b U := by
    unfold P candidatesAP PPset
    rw [sqrt_eq_rpow]
  have H := hcount U m b hu hm h8 hco hm' hlo hhi
  rw [← heq] at H
  obtain ⟨D, hd, hd'⟩ := safe_set hr hu' m b
  obtain ⟨S, hs, hs', hdis, hg⟩ := hsel U hu hlo hhi κ hk P D H hd
  refine ⟨?_, S, hs, hs', ?_⟩
  · change U ^ (1 - ε / (128000 * B)) ≤ (P.card : ℝ)
    rwa [show ε / (128000 * B) = ε / (64000 * B) / 2 by ring]
  · intro r inst h
    have hr' := in_AP hu.le (hs h)
    have hr2 : r ≠ 2 := by
      have hb' := hr'.2.2.1
      have hsqrt : 2 ≤ √U := (le_sqrt (by norm_num) hu.le).mpr (by norm_num; linarith)
      intro heq'
      rw [heq'] at hb'
      norm_num at hb'
      linarith
    exact ⟨hd' r (hs h) (disjoint_left.mp hdis h), hg r h hr2 hr'.2.2.2⟩

end AuxiliaryPrimes
