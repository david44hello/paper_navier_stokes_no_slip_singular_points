-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Cutoff.Bump

/-!
# Estimates of the localized field

The localized field `ζ(x/R) u + R⁻¹ (∇ζ)(x/R) × A` is solenoidal, agrees with `u` on the ball
of radius `R/2`, vanishes outside the ball of radius `3R/4`, and obeys the same decay bounds
as `u` with a constant that does not depend on `R`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The localization of a field at radius `R`. -/
def cutoff_field (R : ℝ) (u : E → E) (x : E) : E :=
  cutoff_zeta R x • u x + cutoff_cross (cutoff_zetaGrad R x) (cutoff_pot u x)

theorem cutoff_field_inner {R : ℝ} (hR : 0 < R) (u : E → E) {x : E} (hx : ‖x‖ ≤ R / 2) :
    cutoff_field R u x = u x := by
  simp [cutoff_field, cutoff_zeta_inner hR hx]

theorem cutoff_field_outer {R : ℝ} (hR : 0 < R) (u : E → E) {x : E} (hx : 3 / 4 * R ≤ ‖x‖) :
    cutoff_field R u x = 0 := by
  simp [cutoff_field, cutoff_zeta_outer hR hx]

theorem cutoff_field_tsupport {R : ℝ} (hR : 0 < R) (u : E → E) :
    tsupport (cutoff_field R u) ⊆ closedBall 0 (3 / 4 * R) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hc
  exact hx (cutoff_field_outer hR u (not_le.1 hc).le)

theorem cutoff_field_differentiableAt {u : E → E} (hu : ContDiff ℝ ∞ u) (R : ℝ) (x : E) :
    DifferentiableAt ℝ (cutoff_field R u) x ∧ ∀ v, fderiv ℝ (cutoff_field R u) x v
      = cutoff_zeta R x • fderiv ℝ u x v + inner ℝ (cutoff_zetaGrad R x) v • u x
        + cutoff_cross (cutoff_zetaGrad R x) (fderiv ℝ (cutoff_pot u) x v)
        + cutoff_cross (fderiv ℝ (cutoff_zetaGrad R) x v) (cutoff_pot u x) := by
  have h1 := (cutoff_zeta_hasFDerivAt R x).smul
    (hu.differentiable (by simp) x).hasFDerivAt
  have h2 := cutoff_cross.hasFDerivAt_of_bilinear
    (cutoff_zetaGrad_hasFDerivAt R x).differentiableAt.hasFDerivAt
    (cutoff_hasFDerivAt_pot hu x).differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt (cutoff_field R u) _ x := h1.add h2
  refine ⟨h3.differentiableAt, fun v => ?_⟩
  rw [h3.fderiv]
  simp [add_assoc]

/-- The localized field is solenoidal. -/
theorem cutoff_field_divg {u : E → E} (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divg u x = 0)
    (R : ℝ) (x : E) : divg (cutoff_field R u) x = 0 := by
  have hd := hdiv x
  have hw := cutoff_curl_pot hu hdiv x
  have hs := cutoff_zetaGrad_symm R x
  simp only [divg, Fin.sum_univ_three, (cutoff_field_differentiableAt hu R x).2] at hd ⊢
  generalize fderiv ℝ (cutoff_pot u) x = N at *
  generalize fderiv ℝ (cutoff_zetaGrad R) x = S at *
  generalize fderiv ℝ u x = D at *
  generalize cutoff_zetaGrad R x = g at *
  generalize cutoff_pot u x = A at *
  generalize cutoff_zeta R x = z at *
  have h0 := congrArg (fun v : E => v 0) hw
  have h1 := congrArg (fun v : E => v 1) hw
  have h2 := congrArg (fun v : E => v 2) hw
  have hg : ∀ i, inner ℝ g (ee i) = g i := fun i => by
    simp [ee, EuclideanSpace.inner_single_right]
  simp only [cutoff_curl_apply] at h0 h1 h2
  simp [cutoff_cross_apply, hg] at h0 h1 h2 ⊢
  linear_combination z * hd - g 0 * h0 - g 1 * h1 - g 2 * h2 + A 2 * hs 0 1 - A 1 * hs 0 2
    + A 0 * hs 1 2

/-- The localized field and its derivative decay like the field, uniformly in the radius. -/
theorem cutoff_field_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : E → E) (C : ℝ), ContDiff ℝ ∞ u → 0 ≤ C →
    (∀ x ≠ 0, ‖u x‖ ≤ C * ‖x‖⁻¹) → (∀ x ≠ 0, ‖fderiv ℝ u x‖ ≤ C * ‖x‖⁻¹ ^ 2) →
    ∀ R, 0 < R → ∀ x ≠ 0, ‖cutoff_field R u x‖ ≤ B * C * ‖x‖⁻¹ ∧
      ‖fderiv ℝ (cutoff_field R u) x‖ ≤ B * C * ‖x‖⁻¹ ^ 2 := by
  obtain ⟨M, hM, hz⟩ := cutoff_zetaGrad_bound
  set K := ‖cutoff_cross‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg cutoff_cross
  refine ⟨1 + M + 3 * K ^ 2 * M, by nlinarith [mul_nonneg (sq_nonneg K) hM], ?_⟩
  intro u C hu hC0 hC hC' R hR x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨hz1, hz2⟩ := hz R hR x hx
  have hA := cutoff_pot_bound hC hx
  have hA' := cutoff_fderiv_pot_bound hu hC hC' hx
  have hζ := cutoff_zeta_abs_le R x
  set r := ‖x‖⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hx0
  constructor
  · have h1 : ‖cutoff_zeta R x • u x‖ ≤ 1 * (C * r) := by
      rw [norm_smul]; exact mul_le_mul hζ (hC x hx) (norm_nonneg _) zero_le_one
    have h2 : ‖cutoff_cross (cutoff_zetaGrad R x) (cutoff_pot u x)‖
        ≤ K * (M * r) * (K * C) := by
      refine (cutoff_cross.le_opNorm₂ _ _).trans ?_
      gcongr
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : 0 ≤ M * C * r := by positivity
    have h4 : 0 ≤ K ^ 2 * M * C * r := by positivity
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [(cutoff_field_differentiableAt hu R x).2]
    have h1 : ‖cutoff_zeta R x • fderiv ℝ u x v‖ ≤ 1 * (C * r ^ 2 * ‖v‖) := by
      rw [norm_smul]
      exact mul_le_mul hζ (((fderiv ℝ u x).le_opNorm v).trans (by gcongr; exact hC' x hx))
        (norm_nonneg _) zero_le_one
    have h2 : ‖inner ℝ (cutoff_zetaGrad R x) v • u x‖ ≤ M * r * ‖v‖ * (C * r) := by
      rw [norm_smul]
      refine mul_le_mul ((norm_inner_le_norm _ _).trans (by gcongr)) (hC x hx)
        (norm_nonneg _) (by positivity)
    have h3 : ‖cutoff_cross (cutoff_zetaGrad R x) (fderiv ℝ (cutoff_pot u) x v)‖
        ≤ K * (M * r) * (2 * K * C * r * ‖v‖) := by
      refine (cutoff_cross.le_opNorm₂ _ _).trans ?_
      gcongr
      exact ((fderiv ℝ (cutoff_pot u) x).le_opNorm v).trans (by gcongr)
    have h4 : ‖cutoff_cross (fderiv ℝ (cutoff_zetaGrad R) x v) (cutoff_pot u x)‖
        ≤ K * (M * r ^ 2 * ‖v‖) * (K * C) := by
      refine (cutoff_cross.le_opNorm₂ _ _).trans ?_
      gcongr
      exact ((fderiv ℝ (cutoff_zetaGrad R) x).le_opNorm v).trans (by gcongr)
    calc _ ≤ 1 * (C * r ^ 2 * ‖v‖) + M * r * ‖v‖ * (C * r)
          + K * (M * r) * (2 * K * C * r * ‖v‖) + K * (M * r ^ 2 * ‖v‖) * (K * C) :=
          norm_add₄_le.trans (by gcongr)
      _ = _ := by ring

/-- Smoothness of the localization of a field that depends on time. -/
theorem cutoff_contDiffOn_field {U : ℝ → E → E}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => cutoff_field R (U z.1) z.2) (Iio 1 ×ˢ univ) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × E => cutoff_zeta R z.2) :=
    (cutoff_zeta_contDiff R).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun z : ℝ × E => cutoff_cross (cutoff_zetaGrad R z.2)) :=
    cutoff_cross.contDiff.comp ((cutoff_zetaGrad_contDiff R).comp contDiff_snd)
  exact (h1.contDiffOn.smul hU).add (h2.contDiffOn.clm_apply (cutoff_contDiffOn_pot hU))

/-- The inverse fourth power of the distance has integral of order `1/R` away from the ball of
radius `R/2`. -/
theorem cutoff_tail : ∃ J : ℝ, 0 ≤ J ∧ ∀ R, 0 < R → ∀ (f : E → G) (C : ℝ),
    (∀ x, ‖x‖ < R / 2 → f x = 0) → (∀ x ≠ 0, ‖f x‖ ≤ C * ‖x‖⁻¹ ^ 2) →
    ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (J * C ^ 2 * R⁻¹) := by
  have hdim : Module.finrank ℝ E = 3 := by simp
  have hint : Integrable (fun x : E => (1 + ‖x‖) ^ (-4 : ℝ)) :=
    integrable_one_add_norm (by rw [hdim]; norm_num)
  set J := ∫ x : E, (1 + ‖x‖) ^ (-4 : ℝ) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x => by positivity
  refine ⟨81 * J, by positivity, fun R hR f C h0 hC => ?_⟩
  set g : E → ℝ := fun x => 81 * C ^ 2 * R⁻¹ ^ 4 * (1 + ‖R⁻¹ • x‖) ^ (-4 : ℝ) with hg
  have hgi : Integrable g := (hint.comp_smul (inv_ne_zero hR.ne')).const_mul _
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  have hle : ∀ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (g x) := by
    intro x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : ‖x‖ < R / 2
    · rw [h0 x hx]; simpa using hg0 x
    · rw [not_lt] at hx
      have hx0 : 0 < ‖x‖ := by linarith
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC x (norm_pos_iff.1 hx0)) 2
      refine h1.trans ?_
      have h2 : g x = C ^ 2 * (81 * (R + ‖x‖)⁻¹ ^ 4) := by
        have h3 : (1 + ‖R⁻¹ • x‖) = R⁻¹ * (R + ‖x‖) := by
          rw [cutoff_norm_inv_smul hR]; field_simp
        have h4 : (1 + ‖R⁻¹ • x‖) ^ (-4 : ℝ) = ((1 + ‖R⁻¹ • x‖) ^ 4)⁻¹ := by
          rw [Real.rpow_neg (by positivity)]; norm_cast
        simp only [hg]
        rw [h4, h3]
        field_simp
      rw [h2, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
      have h5 : ‖x‖⁻¹ ≤ 3 * (R + ‖x‖)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hx0]
        linarith
      calc (‖x‖⁻¹ ^ 2) ^ 2 = ‖x‖⁻¹ ^ 4 := by ring
        _ ≤ (3 * (R + ‖x‖)⁻¹) ^ 4 := by gcongr
        _ = _ := by ring
  refine (lintegral_mono hle).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [hg]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x : E => (1 + ‖x‖) ^ (-4 : ℝ)) hR.le,
    hdim, ← hJ, smul_eq_mul]
  field_simp

end NoSlip
