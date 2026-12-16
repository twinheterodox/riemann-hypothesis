module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section
noncomputable section
namespace ThreeSimplifications

open Filter Topology
open DirichletCharacter

/-- At any point of finite order, including a multiple zero, the residue
of the logarithmic derivative is the order of vanishing. -/
theorem log_deriv_limit {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z)
    (ht : analyticOrderAt f z ≠ ⊤) :
    Tendsto (fun s ↦ (s - z) * logDeriv f s) (𝓝[≠] z) (𝓝 (analyticOrderNatAt f z : ℂ)) := by
  obtain ⟨g, hg, hn, he⟩ := ha.analyticOrderAt_ne_top.mp ht
  simp only [smul_eq_mul] at he
  have hcont : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt hn
  have hzero : Tendsto (fun s ↦ (s - z) * logDeriv g s) (𝓝[≠] z) (𝓝 0) := by
    simpa using! ((continuousAt_id.sub (continuousAt_const (y := z))).mul
      hcont).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  let m := analyticOrderNatAt f z
  have hlim : Tendsto (fun s ↦ (m : ℂ) + (s - z) * logDeriv g s)
      (𝓝[≠] z) (𝓝 (m : ℂ)) := by simpa using hzero.const_add (m : ℂ)
  apply hlim.congr'
  filter_upwards [(logDeriv_congr_nhds he).filter_mono nhdsWithin_le_nhds,
    (hg.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hs' hne hsz
  have h : s - z ≠ 0 := sub_ne_zero.mpr hsz
  have hd : DifferentiableAt ℂ (fun w ↦ w - z) s := by fun_prop
  rw [hs, logDeriv_fun_mul (f := fun w ↦ (w - z) ^ m) (g := g) s
    (pow_ne_zero m h) hne (hd.pow m) hs'.differentiableAt, logDeriv_fun_pow hd]
  simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
  field_simp

variable {q : ℕ} [NeZero q]

theorem character_analytic (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (LFunction χ) ({1}ᶜ : Set ℂ) := by
  exact DifferentiableOn.analyticOnNhd
    (fun s hs ↦ (differentiableAt_LFunction χ s (.inl hs)).differentiableWithinAt)
    isOpen_compl_singleton

theorem character_finite_order (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt (LFunction χ) z ≠ ⊤ := by
  have h₂ : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  apply (character_analytic χ).analyticOrderAt_ne_top_of_isPreconnected hpc h₂ hz
  rw [((character_analytic χ 2 h₂).analyticOrderAt_eq_zero.mpr
    (LFunction_ne_zero_of_one_le_re χ (.inr h₂) (by norm_num)))]
  exact ENat.zero_ne_top

section
variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ)

/-- The numerator of the residue, with multiplicities counted separately. -/
def weightedOrder (z : ℂ) : ℝ :=
  ∑ i, w i * analyticOrderNatAt (LFunction (χ i)) z

/-- The expression for the continued transform away from its poles.
The centering constant is arbitrary since it has no effect inside the strip. -/
def familyTransform (a s : ℂ) : ℂ :=
  (∑ i, (w i : ℂ) * logDeriv (LFunction (χ i)) s) / (s * (1 - s)) -
    1 / (s - 1) ^ 2 + a / (s - 1)

theorem weighted_order_pos {z : ℂ} (hz : z ≠ 1) (hw : ∀ i, 0 < w i)
    (hi : ∃ i, LFunction (χ i) z = 0) : 0 < weightedOrder d χ w z := by
  obtain ⟨i, hi⟩ := hi
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j).le (Nat.cast_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_))⟩
  intro he
  have hn := Nat.cast_analyticOrderNatAt (character_finite_order (χ i) hz)
  rw [he, Nat.cast_zero] at hn
  exact ((character_analytic (χ i) z hz).analyticOrderAt_eq_zero.mp hn.symm) hi

theorem family_residue (a : ℂ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    Tendsto (fun s ↦ (s - z) * familyTransform d χ w a s) (𝓝[≠] z)
      (𝓝 ((weightedOrder d χ w z : ℂ) / (z * (1 - z)))) := by
  have hsum : Tendsto
      (fun s ↦ ∑ i, (w i : ℂ) * ((s - z) * logDeriv (LFunction (χ i)) s))
      (𝓝[≠] z) (𝓝 (weightedOrder d χ w z : ℂ)) := by
    simp only [weightedOrder, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    apply tendsto_finsetSum
    exact fun i _ ↦ (log_deriv_limit (character_analytic (χ i) z h₁)
      (character_finite_order _ h₁)).const_mul _
  have hs : Tendsto (fun s ↦ s) (𝓝[≠] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hden := hs.mul (hs.const_sub 1)
  have hc : ContinuousAt (fun s : ℂ ↦ (s - z) * (a / (s - 1) - 1 / (s - 1) ^ 2)) z := by
    have : z - 1 ≠ 0 := sub_ne_zero.mpr h₁
    fun_prop (disch := simp [*])
  have ht := (hsum.div hden (mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm))).add
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [sub_self, zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards with s
  unfold familyTransform
  simp only [Pi.div_apply, mul_add, mul_sub, ← mul_div_assoc, Finset.mul_sum]
  rw [show (∑ i, (w i : ℂ) * ((s - z) * logDeriv (LFunction (χ i)) s)) =
      ∑ i, (s - z) * ((w i : ℂ) * logDeriv (LFunction (χ i)) s) from
    Finset.sum_congr rfl (fun i _ ↦ mul_left_comm _ _ _)]
  ring

/-- Even a shared zero forces a singularity in the transformed expression. -/
theorem family_singular (a : ℂ) {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1)
    (hw : ∀ i, 0 < w i) (hi : ∃ i, LFunction (χ i) z = 0) :
    ¬AnalyticAt ℂ (familyTransform d χ w a) z := by
  intro h
  have hc : ContinuousAt (fun s ↦ (s - z) * familyTransform d χ w a s) z :=
    (continuousAt_id.sub continuousAt_const).mul h.continuousAt
  have he := tendsto_nhds_unique (family_residue d χ w a h₀ h₁)
    (tendsto_nhdsWithin_of_tendsto_nhds hc)
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (weighted_order_pos d χ w h₁ hw hi).ne')
    (mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm)) (by simpa using he)

/-- For a real zero in the critical strip the limiting coefficient is positive. -/
theorem family_residue_real (a : ℂ) {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1)
    (hw : ∀ i, 0 < w i) (hi : ∃ i, LFunction (χ i) x = 0) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun s ↦ (s - x) * familyTransform d χ w a s)
      (𝓝[≠] (x : ℂ)) (𝓝 (r : ℂ)) := by
  have hn : (x : ℂ) ≠ 1 := by exact_mod_cast h₁.ne
  refine ⟨weightedOrder d χ w x / (x * (1 - x)), div_pos (weighted_order_pos d χ w hn hw hi)
    (mul_pos h₀ (sub_pos.mpr h₁)), ?_⟩
  push_cast
  exact family_residue d χ w a (Complex.ofReal_ne_zero.mpr h₀.ne') hn

end
end ThreeSimplifications
