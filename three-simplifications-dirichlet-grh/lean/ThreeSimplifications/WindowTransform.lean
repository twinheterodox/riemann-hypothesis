module

public import ThreeSimplifications.ShiftPole
public import ThreeSimplifications.Oscillation
public import ThreeSimplifications.RealFamily

@[expose] public section
noncomputable section
namespace ThreeSimplifications
open Filter Topology DirichletCharacter

/-- Positive real poles are simple, with the sign encoded by a punctured limit. -/
def PositiveResidues (M : ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ x : ℝ, θ < x → meromorphicOrderAt M (x : ℂ) < 0 →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun s ↦ (s - x) * M s) (𝓝[≠] (x : ℂ)) (𝓝 (c : ℂ))

/-- The pointwise power-interval criterion with positive real residues. -/
theorem transform_window {θ K l b : ℝ} {g : ℝ → ℝ} {M : ℂ → ℂ}
    (hθ : 0 < θ) (hl : 1 < l) (hw : Windows g θ K l)
    (hm : MeromorphicOn M positiveHalf)
    (hg : ∀ z : ℂ, b < z.re → AnalyticAt ℂ M z ∧ HasMellin (fun x ↦ (g x : ℂ)) z (M z))
    (hs : PositiveResidues M θ) :
    ∀ z : ℂ, θ < z.re → 0 ≤ meromorphicOrderAt M z := by
  have hb := fun z hz ↦ (hg z hz).1.meromorphicOrderAt_nonneg
  obtain ⟨P, r, F, hp, hr, hf, he, hre, hright⟩ := principal_decomposition hm hθ hb hs
  have hβ := fun β h ↦ ((hp β).mp h).1
  have hle : ∀ β ∈ P, β ≤ b := fun β h ↦
    le_of_not_gt fun h' ↦ ((hp β).mp h).2.not_ge (hb β h')
  obtain ⟨u, hu, hfu⟩ := choose_shift (P := P) (F := F) fun β h ↦ hre β (hβ β h)
  have hsm := shift_meromorphic hf.meromorphicOn P r θ K u
  have hreg := no_poles_of_windows oscillation hθ hl hw hr hsm (shift_real_regular hu hre P r K)
    ⟨_, perturbed_continuation hθ hg hle he hright K u⟩
  have hem : P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro β h
    exact (shifted_pole hu h (hβ β h) (hfu β h) (hr β h)).not_ge (hreg _ (hβ β h))
  subst P
  intro z hz
  have hz' : z ∈ positiveHalf := hθ.trans hz
  obtain ⟨G, ha, heq⟩ := (hsm z hz').meromorphicOrderAt_nonneg_iff.mp (hreg z hz)
  have hn : z ≠ (θ : ℂ) := fun h ↦ hz.ne' (congrArg Complex.re h)
  apply (hm z hz').meromorphicOrderAt_nonneg_iff.mpr
  refine ⟨_, ha.fun_add (pole_regular (c := ↑(|K| + 1)) hn), ?_⟩
  filter_upwards [he z hz', heq] with s hs ht
  rw [hs, ← ht]
  simp [shifted, principalSum]

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
  (χ : ∀ i, DirichletCharacter ℂ (d i)) (w : ι → ℝ) [DecidableEq ι] (j : ι)

/-- A power-window bound on the actual centered prime sum gives a zero-free
strip for every family member. -/
theorem family_window (hj : d j = 1) (hw : w j = 1)
    (hn : ∀ i, i ≠ j → χ i ≠ 1) (hp : ∀ i, 0 < w i) (hc : Paired d χ w)
    {θ K l : ℝ} (hθ : 0 < θ) (hl : 1 < l) (hwin : Windows (realFamilySum d χ w j) θ K l)
    (i : ι) (z : ℂ) (hz : θ < z.re) (hz' : z.re < 1) : LFunction (χ i) z ≠ 0 := by
  let M := familyTransform d χ w (familyCenter d χ w j)
  have hm : MeromorphicOn M positiveHalf := centered_meromorphic d χ w j hj hw hn
  have hg : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ M s ∧
      HasMellin (fun x ↦ (realFamilySum d χ w j x : ℂ)) s (M s) := by
    intro s hs
    have h₀ : s ≠ 0 := by rintro rfl; norm_num at hs
    have h₁ : s ≠ 1 := by rintro rfl; norm_num at hs
    exact ⟨family_regular_at d χ w _ h₀ h₁ fun k ↦
      LFunction_ne_zero_of_one_le_re _ (.inr h₁) hs.le, real_mellin d χ w j hj hw hn hc hs⟩
  have hs : PositiveResidues M θ := by
    intro x hx ho
    have hx' : x < 1 := by
      by_contra! h
      rcases h.eq_or_lt with he | he
      · subst x
        rw [Complex.ofReal_one] at ho
        exact ho.not_ge ((hm 1 (by simp [positiveHalf])).meromorphicOrderAt_nonneg_iff.mpr
          (centered_regular_one d χ w j hj hw hn))
      exact ho.not_ge (hg x he).1.meromorphicOrderAt_nonneg
    have he := (family_zero_order d χ w _ (Complex.ofReal_ne_zero.mpr (hθ.trans hx).ne')
      (by exact_mod_cast hx'.ne) hp).mp ho
    exact family_residue_real d χ w _ (hθ.trans hx) hx' hp he
  intro h
  have h₀ : z ≠ 0 := by rintro rfl; exact hz.not_ge hθ.le
  have h₁ : z ≠ 1 := by rintro rfl; norm_num at hz'
  exact ((family_zero_order d χ w _ h₀ h₁ hp).mpr ⟨i, h⟩).not_ge
    (transform_window hθ hl hwin hm hg hs z hz)

end ThreeSimplifications
