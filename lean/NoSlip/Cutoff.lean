-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.Cutoff.Field

/-!
# The solenoidal cutoff of the profile (Section 3.1)

The cutoff through the vector potential `∫₀¹ λ U(t, λx) × x dλ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The profile at a fixed logarithmic time is smooth. -/
theorem cutoff_profile_slice (P : Profile) (σ : ℝ) : ContDiff ℝ ∞ (P.W σ) :=
  P.smooth_W.comp (contDiff_prodMk_right σ)

/-- The derivative of the field of a profile. -/
theorem cutoff_fderiv_U (P : Profile) (t : ℝ) (x : E) : fderiv ℝ (P.U t) x
    = (√(1 - t))⁻¹ ^ 2 • fderiv ℝ (P.W (-Real.log (1 - t))) ((√(1 - t))⁻¹ • x) := by
  have h := (cutoff_hasFDerivAt_scale (cutoff_profile_slice P (-Real.log (1 - t))) x
    (√(1 - t))⁻¹).const_smul (√(1 - t))⁻¹
  rw [sq, mul_smul]
  exact h.fderiv

/-- The two profile bounds in the original variables. -/
theorem profile_bound (P : Profile) : ∃ C : ℝ, 0 < C ∧ ∀ t < 1, ∀ x,
    ‖P.U t x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ∧ ‖grad (P.U t) x‖ ≤ C * (√(1 - t) + ‖x‖)⁻¹ ^ 2 := by
  refine ⟨max P.C 1, by positivity, fun t ht x => ?_⟩
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hg : grad (P.U t) x = (√(1 - t))⁻¹ ^ 2 •
      grad (P.W (-Real.log (1 - t))) ((√(1 - t))⁻¹ • x) := by
    ext i : 1
    simp [cutoff_grad_apply, cutoff_fderiv_U]
  rw [hg, Profile.U]
  set s := √(1 - t) with hsdef
  set σ := -Real.log (1 - t)
  set y := s⁻¹ • x with hy
  have hd := P.decay σ y
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  have hsum : s + ‖x‖ = s * (1 + ‖y‖) := by
    rw [hy, cutoff_norm_inv_smul hs]; field_simp
  have hmax : P.C * (1 + ‖y‖)⁻¹ ≤ max P.C 1 * (1 + ‖y‖)⁻¹ := by
    gcongr; exact le_max_left _ _
  have h1 : ‖P.W σ y‖ ≤ max P.C 1 * (1 + ‖y‖)⁻¹ := by
    have h2 : 0 ≤ (1 + ‖y‖) * ‖grad (P.W σ) y‖ := by positivity
    linarith
  have h2 : ‖grad (P.W σ) y‖ ≤ max P.C 1 * (1 + ‖y‖)⁻¹ ^ 2 := by
    have h3 : (1 + ‖y‖) * ‖grad (P.W σ) y‖ ≤ max P.C 1 * (1 + ‖y‖)⁻¹ := by
      linarith [norm_nonneg (P.W σ y)]
    rw [← le_div_iff₀' hy1] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp
  rw [hsum, mul_inv]
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ s⁻¹ * (max P.C 1 * (1 + ‖y‖)⁻¹) := by gcongr
      _ = _ := by ring
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ s⁻¹ ^ 2 * (max P.C 1 * (1 + ‖y‖)⁻¹ ^ 2) := by gcongr
      _ = _ := by ring

/-- The field of a profile is smooth and solenoidal before time one. -/
theorem profile_smooth (P : Profile) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => P.U z.1 z.2) (Iio 1 ×ˢ univ) ∧
      ∀ t < 1, ∀ x, divg (P.U t) x = 0 := by
  constructor
  · have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × E => 1 - z.1) (Iio 1 ×ˢ univ) := by fun_prop
    have hpos : ∀ z ∈ (Iio (1 : ℝ) ×ˢ (univ : Set E)), 0 < 1 - z.1 := fun z hz =>
      sub_pos.2 hz.1
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × E => (√(1 - z.1))⁻¹) (Iio 1 ×ˢ univ) :=
      (h0.sqrt fun z hz => (hpos z hz).ne').inv fun z hz =>
        (Real.sqrt_pos.2 (hpos z hz)).ne'
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × E => -Real.log (1 - z.1)) (Iio 1 ×ˢ univ) :=
      (h0.log fun z hz => (hpos z hz).ne').neg
    exact h1.smul (P.smooth_W.comp_contDiffOn (h2.prodMk (h1.smul contDiff_snd.contDiffOn)))
  · intro t _ x
    have h := P.div_free (-Real.log (1 - t)) ((√(1 - t))⁻¹ • x)
    simp only [divg, Fin.sum_univ_three] at h
    have he : ∀ i, fderiv ℝ (P.U t) x (ee i) i = (√(1 - t))⁻¹ ^ 2 *
        fderiv ℝ (P.W (-Real.log (1 - t))) ((√(1 - t))⁻¹ • x) (ee i) i := fun i => by
      rw [cutoff_fderiv_U]; rfl
    simp only [divg, Fin.sum_univ_three, he]
    linear_combination (√(1 - t))⁻¹ ^ 2 * h

/-- The cutoff exists at every radius, with one constant. -/
theorem exists_cutoff (P : Profile) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 0 < R → ∃ a : ℝ → E → E, IsCutoff P C R a := by
  obtain ⟨C, hC, hb⟩ := profile_bound P
  obtain ⟨hsm, hdiv⟩ := profile_smooth P
  obtain ⟨B, hB, hfield⟩ := cutoff_field_bound
  obtain ⟨J, hJ, htail⟩ := cutoff_tail
  have hslice : ∀ {a : ℝ → E → E}, ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2)
      (Iio 1 ×ˢ univ) → ∀ t < 1, ContDiff ℝ ∞ (a t) := fun ha t ht =>
    contDiffOn_univ.1 (ha.comp (contDiff_prodMk_right t).contDiffOn fun x _ => ⟨ht, mem_univ x⟩)
  have hle : ∀ (t : ℝ) (x : E), ‖x‖ ≤ √(1 - t) + ‖x‖ := fun t x => by
    linarith [Real.sqrt_nonneg (1 - t)]
  have hU : ∀ t < 1, ∀ x ≠ 0, ‖P.U t x‖ ≤ 3 * C * ‖x‖⁻¹ := fun t ht x hx => by
    refine (hb t ht x).1.trans ?_
    gcongr
    · linarith
    · exact hle t x
  have hU' : ∀ t < 1, ∀ x ≠ 0, ‖grad (P.U t) x‖ ≤ C * ‖x‖⁻¹ ^ 2 := fun t ht x hx =>
    (hb t ht x).2.trans (by gcongr; exact hle t x)
  have hD : ∀ t < 1, ∀ x ≠ 0, ‖fderiv ℝ (P.U t) x‖ ≤ 3 * C * ‖x‖⁻¹ ^ 2 := fun t ht x hx => by
    linarith [cutoff_le_grad (P.U t) x, hU' t ht x hx]
  -- the constants are fixed before the radius
  set C₁ := 3 * (B * (3 * C)) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨C₁ + J * (C₁ + C) ^ 2, by positivity, fun R hR => ⟨fun t => cutoff_field R (P.U t), ?_⟩⟩
  have hbd : ∀ t < 1, ∀ x ≠ 0, ‖cutoff_field R (P.U t) x‖ ≤ B * (3 * C) * ‖x‖⁻¹ ∧
      ‖fderiv ℝ (cutoff_field R (P.U t)) x‖ ≤ B * (3 * C) * ‖x‖⁻¹ ^ 2 := fun t ht =>
    hfield (P.U t) (3 * C) (hslice hsm t ht) (by positivity) (hU t ht) (hD t ht) R hR
  have hgr : ∀ t < 1, ∀ x ≠ 0, ‖grad (cutoff_field R (P.U t)) x‖ ≤ C₁ * ‖x‖⁻¹ ^ 2 :=
    fun t ht x hx => by linarith [cutoff_grad_le (cutoff_field R (P.U t)) x, (hbd t ht x hx).2]
  have hsmooth := cutoff_contDiffOn_field hsm R
  have hJ1 : 0 ≤ J * (C₁ + C) ^ 2 := by positivity
  refine ⟨hsmooth, fun t ht =>
    ⟨hslice (a := fun t => cutoff_field R (P.U t)) hsmooth t ht, ?_, ?_, ?_⟩, ⟨3 / 4 * R, by linarith,
    fun t _ => cutoff_field_tsupport hR _⟩, ?_, ?_, ?_⟩
  · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (cutoff_field_tsupport hR _)
  · exact (cutoff_field_tsupport hR _).trans (closedBall_subset_ball (by linarith))
  · exact cutoff_field_divg (hslice hsm t ht) (hdiv t ht) R
  · intro t _ x hx
    exact cutoff_field_inner hR _ (mem_closedBall_zero_iff.1 hx)
  · intro t ht x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    constructor
    · refine (hbd t ht x hx).1.trans ?_
      gcongr
      have : 0 < B * (3 * C) := by positivity
      linarith
    · refine (hgr t ht x hx).trans ?_
      gcongr
      linarith
  · intro t ht
    refine (htail R hR _ (C₁ + C) (fun x hx => ?_) fun x hx => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have he : cutoff_field R (P.U t) =ᶠ[𝓝 x] P.U t := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
        exact cutoff_field_inner hR _ (le_of_lt hz)
      simp only [grad, he.fderiv_eq, sub_self]
    · refine (norm_sub_le _ _).trans ?_
      linarith [hgr t ht x hx, hU' t ht x hx]
    · gcongr
      linarith

end NoSlip
