module

public import AuxiliaryPrimes.Conclude
public import Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.PNTFinal
public import Formalism.LandauZeroFreeBounds.SiegelWalfiszAPOfSiegelLower
public import Development.AutomorphicArithmetic.MeanSquareBounds.CountBadCore

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter


/-- The exceptional proportion tends to zero uniformly for the reduced
progressions used in Section 4. The tests may be chosen after the class. -/
theorem sifted_progressions {ε B η : ℝ} (he : 0 < ε) (he' : ε < 1 / 52)
    (hb : 1 ≤ B) (hη : 0 < η) (K : ℕ) : APSelection ε B η K := by
  obtain ⟨C,hc,hr⟩ := QH.count_bad_core
  exact selection_of_density
    Formalism.HermitianLattices.Ext.PrimesInProgressions.pnt_progressions_relative_weak_holds
    Formalism.ZeroFreeDirichlet.excBound hc hr he he' hb K hη

/-- Corollary 4.1, including the full product modulus, unique primitive representatives
and the two height-dependent zero-free regions. -/
theorem auxiliary_pair {M : ℕ} (hM : 0 < M) {ε B : ℝ} (he : 0 < ε)
    (he' : ε < 1 / 52) (hB : 1 ≤ B) :
    ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∃ q d : ℕ, validPair M ε B Y q d := by
  exact eventually_atTop.mp (pair_of_selection hM he he' hB
    (sifted_progressions he he' hB (by norm_num)))

end AuxiliaryPrimes
