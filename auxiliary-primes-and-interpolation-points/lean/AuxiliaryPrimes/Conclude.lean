module

public import AuxiliaryPrimes.Boxes

@[expose] public section
noncomputable section
namespace AuxiliaryPrimes
open Real Filter Finset


lemma Picks.bounds {M q d : ℕ} {ε B Y : ℝ}
    (P : Picks M ε B Y (Y ^ (ε / 5)) (Y ^ (ε / 5) * log Y ^ 2) q d)
    (h : Sizes M (Y ^ (ε / 5)) (Y ^ (ε / 5) * log Y ^ 2)) (hm : 0 < M)
    (hY : 0 < Y) (hy : 1 ≤ log Y) (ht : transferAt ε B Y) (ξ : DirichletCharacter ℂ M)
    (i j : Fin 2) (hij : i ≠ 0 ∨ j ≠ 0) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hc : represents (2 * M * q * d) (twist ξ q d i j) χ) (hn : χ ≠ 1) :
    ∀ y : ℝ, Y ≤ y → y ≤ Y ^ B →
      ‖truncated χ y‖ ≤ y ^ (1 / 2 + ε / 2) ∧ ‖logarithmic χ‖ ≤ 4 * log y := by
  have : NeZero M := ⟨hm.ne'⟩
  have : Fact q.Prime := ⟨P.rows.q_prime⟩
  have : Fact d.Prime := ⟨P.rows.d_prime⟩
  have hM := dvd_mul_left M 8
  obtain ⟨hN,hval⟩ := P.identity h hm ξ hM i j hij χ hc
  have hlow : Y ^ (ε / 5) ≤ Y ^ (ε / 5) * log Y ^ 2 := by
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  by_cases hj : j.val = 0
  · have hi : i.val = 1 := by omega
    rw [hj,hi,pow_zero,pow_one,mul_one] at hN
    have hup := (prime_window P.rows.q_prime P.rows.q_gt P.rows.q_le).2
    refine ht _ q (initSeq ξ) (exp_pos _) (by rw [log_exp]) (by rw [log_exp]; exact hlow)
      hup P.safeQ (P.checksQ ξ) N _ χ hc.1 hn hN (h.short hm ξ hM) ?_
    intro n
    rw [hval,twist,hi,hj,pow_one,pow_zero,mul_one]
    rfl
  · have hj' : j.val = 1 := by omega
    rw [hj',pow_one] at hN
    have hup := (prime_window P.rows.d_prime P.rows.d_gt P.rows.d_le).2
    refine ht _ d (nextSeq q ξ i) (exp_pos _) (by rw [log_exp]; exact hlow) (by rw [log_exp])
      hup P.safeD (P.checksD ξ i) N _ χ hc.1 hn hN (P.long h hm ξ hM i) ?_
    intro n
    rw [hval,twist,hj',pow_one]
    rfl

lemma pair_of_selection {M : ℕ} (hm : 0 < M) {ε B : ℝ} (he : 0 < ε)
    (he' : ε < 1 / 52) (hb : 1 ≤ B) (hs : ∀ K, APSelection ε B (1 / 2) K) :
    ∀ᶠ Y : ℝ in atTop, ∃ q d, validPair M ε B Y q d := by
  have : NeZero M := ⟨hm.ne'⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    transfer_at he he' hb, stage_sizes M hm he, pick_pair M he hs] with Y hy hlog ht h hP
  obtain ⟨q,d,P⟩ := hP
  have r := P.rows
  have hq2 : q ≠ 2 := by have := r.q_mod; omega
  refine ⟨q,d,valid_of_inputs QH.twist_prim QH.ind_unique hm hy r.q_prime r.q_mod r.q_gt
    r.q_le r.d_prime r.d_mod r.d_gt r.d_le ?_ ?_ (P.coprime h hm)
    (P.bounds h hm hy hlog ht) ?_⟩
  · exact Nat.dvd_of_mod_eq_zero (r.d_class q r.q_prime hq2 (.inr rfl))
  · intro p hp h2 hz
    exact Nat.dvd_of_mod_eq_zero (r.d_class p hp h2 (.inl hz))
  · intro R inst ρ hR _ _ i j hij N inst' χ hc
    exact P.boxes h hm ρ hR i j hij χ hc

end AuxiliaryPrimes
