module

public import AuxiliaryPrimes.Abundance
public import Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.MSqCount

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Filter Real Finset Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2


lemma enough_primes (hp : PNTAPRelW) (hE : Formalism.ZeroFreeDirichlet.ExcBound)
    {ε a : ℝ} (he : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop, ∀ (U : ℝ) (m b : ℕ), 0 < U → 0 < m → 8 ∣ m → b.Coprime m →
      log Y ^ 2 / 4 * log m ≤ log U → Y ^ (ε / 5) ≤ log U →
      log U ≤ Y ^ (ε / 5) * log Y ^ 2 → U ^ (1 - a) ≤ (PPset m b U).card := by
  obtain ⟨c,A,T,hc,H⟩ := hp
  obtain ⟨k,hk,hk'⟩ := hE 1 one_pos
  let t := min k 1
  have ht : 0 < t := lt_min hk one_pos
  obtain ⟨u,hu⟩ := eventually_atTop.mp (negligible_modulus ha ht)
  have hx := tendsto_rpow_atTop (show 0 < ε / 5 by linarith)
  filter_upwards [ap_scale ε ha c A T hc, hx.eventually_ge_atTop (log 2),
    hx.eventually_ge_atTop 4, hx.eventually_ge_atTop (log (max 1 u))] with Y hy hy2 hy4 hyu
  intro U m b hU hm h8 hb hml hlo hhi
  obtain ⟨hy1,hl1,hlT,haY,hA,hA'⟩ := hy
  have : NeZero m := ⟨hm.ne'⟩
  have hm8 : (8 : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm h8
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm1 : 1 ≤ log m := (le_log_iff_exp_le hm0).mpr (by linarith [exp_one_lt_d9])
  have h2 : 2 ≤ U := (log_le_log_iff (by norm_num) hU).mp (hy2.trans hlo)
  obtain ⟨z,hz,-,hz'⟩ := H m h8
  have hbeta (χ : DirichletCharacter ℂ m) (β : ℝ) (hs : χ ^ 2 = 1) (hn : χ ≠ 1)
      (hL : DirichletCharacter.LFunction χ (β : ℂ) = 0) : β ≤ 1 - t * (m : ℝ) ^ (-1 : ℝ) := by
    exact (hk' m χ β hs hn hL).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) _)
  have huv : max 1 u ≤ U := (log_le_log_iff (by positivity) hU).mp (hyu.trans hlo)
  have hsm : log m ≤ a / 4 * log U := calc
    _ ≤ (a / 4 * (log Y ^ 2 / 4)) * log m := le_mul_of_one_le_left (by linarith) haY
    _ ≤ _ := by rw [mul_assoc]; gcongr
  have hlow := (hu U ((le_max_right 1 u).trans huv) m hm0 hsm).trans
    (mainAP_lower h8 z hz t ht (min_le_right _ _) hbeta b U hU (hy4.trans hlo))
  have hml' : 1 / 4 * log Y ^ 2 * log m ≤ log U := by linarith
  have herror := hz' U b h2 (range_ok he hy1 hm1 hl1 hlT hml' hhi) hb
  have hYY := (le_mul_of_one_le_right (by positivity) hm1).trans hml
  have hsmall := err_le_half hc (by linarith : 0 < log m) hml hYY hA hA'
  have hlower := (by norm_num : (1 : ℝ) ≤ 2).trans h2
  apply cover_count ha' hlower hlow herror _ (piAP_le_card_PPset_add U m b hlower)
  apply le_trans _ hsmall
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end AuxiliaryPrimes
