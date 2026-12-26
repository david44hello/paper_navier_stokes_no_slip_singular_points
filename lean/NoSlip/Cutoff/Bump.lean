-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Cutoff.Potential

/-!
# The localized field

One fixed smooth function `ζ` with values in `[0,1]`, equal to one on the ball of radius `1/2`
and supported in the ball of radius `3/4`, is scaled to radius `R`. The localized field is
`ζ(x/R) u + R⁻¹ (∇ζ)(x/R) × A` with the vector potential `A` of `u`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-! ### The fixed cutoff function -/

/-- The fixed cutoff function. -/
def cutoff_bump : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

theorem cutoff_bump_contDiff : ContDiff ℝ ∞ (cutoff_bump : E → ℝ) := cutoff_bump.contDiff

theorem cutoff_bump_one {y : E} (hy : ‖y‖ ≤ 1 / 2) : cutoff_bump y = 1 :=
  cutoff_bump.one_of_mem_closedBall (by simpa [cutoff_bump] using hy)

theorem cutoff_bump_zero {y : E} (hy : 3 / 4 ≤ ‖y‖) : cutoff_bump y = 0 :=
  cutoff_bump.zero_of_le_dist (by simpa [cutoff_bump] using hy)

/-- The gradient of the fixed cutoff function. -/
def cutoff_bumpGrad (y : E) : E := WithLp.toLp 2 fun i => fderiv ℝ cutoff_bump y (ee i)

theorem cutoff_bumpGrad_apply (y : E) (i : Fin 3) :
    cutoff_bumpGrad y i = fderiv ℝ cutoff_bump y (ee i) := rfl

theorem cutoff_bumpGrad_contDiff : ContDiff ℝ ∞ cutoff_bumpGrad := by
  rw [contDiff_euclidean]
  intro i
  have h : ContDiff ℝ ∞ (fderiv ℝ (cutoff_bump : E → ℝ)) :=
    cutoff_bump_contDiff.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

theorem cutoff_bumpGrad_of_fderiv {y : E} (h : fderiv ℝ cutoff_bump y = 0) :
    cutoff_bumpGrad y = 0 := by
  ext i
  simp [cutoff_bumpGrad_apply, h]

theorem cutoff_bumpGrad_inner {y : E} (hy : ‖y‖ ≤ 1 / 2) : cutoff_bumpGrad y = 0 := by
  refine cutoff_bumpGrad_of_fderiv (IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun z => ?_))
  rw [cutoff_bump_one hy]
  exact cutoff_bump.le_one

theorem cutoff_bumpGrad_outer {y : E} (hy : 3 / 4 ≤ ‖y‖) : cutoff_bumpGrad y = 0 := by
  refine cutoff_bumpGrad_of_fderiv (IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun z => ?_))
  rw [cutoff_bump_zero hy]
  exact cutoff_bump.nonneg

theorem cutoff_bumpGrad_compact : HasCompactSupport cutoff_bumpGrad := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (3 / 4)) fun y hy => ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  exact cutoff_bumpGrad_outer hy.le

/-- The second derivatives of the cutoff function commute. -/
theorem cutoff_bumpGrad_symm (y : E) (i j : Fin 3) :
    fderiv ℝ cutoff_bumpGrad y (ee i) j = fderiv ℝ cutoff_bumpGrad y (ee j) i := by
  have h : ContDiff ℝ ∞ (fderiv ℝ (cutoff_bump : E → ℝ)) :=
    cutoff_bump_contDiff.fderiv_right (by simp)
  have hd := (h.differentiable (by simp) y).hasFDerivAt
  have key : ∀ i j, fderiv ℝ cutoff_bumpGrad y (ee i) j
      = fderiv ℝ (fderiv ℝ (cutoff_bump : E → ℝ)) y (ee i) (ee j) := by
    intro i j
    have h1 : HasFDerivAt (fun z => cutoff_bumpGrad z j)
        ((EuclideanSpace.proj j : E →L[ℝ] ℝ).comp (fderiv ℝ cutoff_bumpGrad y)) y :=
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp y
        (cutoff_bumpGrad_contDiff.differentiable (by simp) y).hasFDerivAt
    have h2 : HasFDerivAt (fun z => cutoff_bumpGrad z j)
        ((ContinuousLinearMap.apply ℝ ℝ (ee j)).comp
          (fderiv ℝ (fderiv ℝ (cutoff_bump : E → ℝ)) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (ee j)).hasFDerivAt.comp y hd
    have h3 := congrArg (fun L : E →L[ℝ] ℝ => L (ee i)) (h1.unique h2)
    simpa using h3
  rw [key, key]
  exact (cutoff_bump_contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Scale invariant bounds of the first two derivatives of the cutoff function. -/
theorem cutoff_bumpGrad_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E,
    ‖y‖ * ‖cutoff_bumpGrad y‖ ≤ M ∧ ‖y‖ ^ 2 * ‖fderiv ℝ cutoff_bumpGrad y‖ ≤ M := by
  have hc := cutoff_bumpGrad_contDiff.continuous
  have hc' : Continuous (fderiv ℝ cutoff_bumpGrad) :=
    cutoff_bumpGrad_contDiff.continuous_fderiv (by simp)
  obtain ⟨M₁, h₁⟩ := (cutoff_bumpGrad_compact.norm.mul_left
    (f := fun y : E => ‖y‖)).exists_bound_of_continuous (by fun_prop)
  obtain ⟨M₂, h₂⟩ := ((cutoff_bumpGrad_compact.fderiv (𝕜 := ℝ)).norm.mul_left
    (f := fun y : E => ‖y‖ ^ 2)).exists_bound_of_continuous (by fun_prop)
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun y => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((h₁ y).trans (by simp))
  · exact (le_abs_self _).trans ((h₂ y).trans (by simp))

/-! ### The scaled cutoff function -/

/-- The cutoff function at radius `R`. -/
def cutoff_zeta (R : ℝ) (x : E) : ℝ := cutoff_bump (R⁻¹ • x)

/-- The gradient of the cutoff function at radius `R`. -/
def cutoff_zetaGrad (R : ℝ) (x : E) : E := R⁻¹ • cutoff_bumpGrad (R⁻¹ • x)

theorem cutoff_zeta_contDiff (R : ℝ) : ContDiff ℝ ∞ (cutoff_zeta R) :=
  cutoff_bump_contDiff.comp (contDiff_const_smul _)

theorem cutoff_zetaGrad_contDiff (R : ℝ) : ContDiff ℝ ∞ (cutoff_zetaGrad R) :=
  (cutoff_bumpGrad_contDiff.comp (contDiff_const_smul _)).const_smul _

theorem cutoff_zeta_abs_le (R : ℝ) (x : E) : |cutoff_zeta R x| ≤ 1 :=
  abs_le.2 ⟨by linarith [cutoff_bump.nonneg (x := R⁻¹ • x), show cutoff_zeta R x
    = cutoff_bump (R⁻¹ • x) from rfl], cutoff_bump.le_one⟩

theorem cutoff_norm_inv_smul {R : ℝ} (hR : 0 < R) (x : E) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le, inv_mul_eq_div]

theorem cutoff_zeta_inner {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R / 2) :
    cutoff_zeta R x = 1 ∧ cutoff_zetaGrad R x = 0 := by
  have h : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
    rw [cutoff_norm_inv_smul hR, div_le_iff₀ hR]; linarith
  exact ⟨cutoff_bump_one h, by rw [cutoff_zetaGrad, cutoff_bumpGrad_inner h, smul_zero]⟩

theorem cutoff_zeta_outer {R : ℝ} (hR : 0 < R) {x : E} (hx : 3 / 4 * R ≤ ‖x‖) :
    cutoff_zeta R x = 0 ∧ cutoff_zetaGrad R x = 0 := by
  have h : 3 / 4 ≤ ‖R⁻¹ • x‖ := by
    rwa [cutoff_norm_inv_smul hR, le_div_iff₀ hR]
  exact ⟨cutoff_bump_zero h, by rw [cutoff_zetaGrad, cutoff_bumpGrad_outer h, smul_zero]⟩

theorem cutoff_zeta_hasFDerivAt (R : ℝ) (x : E) :
    HasFDerivAt (cutoff_zeta R) (innerSL ℝ (cutoff_zetaGrad R x)) x := by
  have h1 : HasFDerivAt (fun y : E => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt (cutoff_bump : E → ℝ) (fderiv ℝ cutoff_bump (R⁻¹ • x)) (R⁻¹ • x) :=
    (cutoff_bump_contDiff.differentiable (by simp) _).hasFDerivAt
  refine (h2.comp x h1).congr_fderiv ?_
  ext v
  conv_lhs => rw [cutoff_sum_ee v]
  simp [cutoff_zetaGrad, cutoff_bumpGrad_apply, PiLp.inner_apply, Fin.sum_univ_three]

theorem cutoff_zetaGrad_hasFDerivAt (R : ℝ) (x : E) : HasFDerivAt (cutoff_zetaGrad R)
    (R⁻¹ ^ 2 • fderiv ℝ cutoff_bumpGrad (R⁻¹ • x)) x := by
  have h1 : HasFDerivAt (fun y : E => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt cutoff_bumpGrad (fderiv ℝ cutoff_bumpGrad (R⁻¹ • x)) (R⁻¹ • x) :=
    (cutoff_bumpGrad_contDiff.differentiable (by simp) _).hasFDerivAt
  refine ((h2.comp x h1).const_smul R⁻¹).congr_fderiv ?_
  ext v : 1
  simp [smul_smul, sq]

theorem cutoff_zetaGrad_symm (R : ℝ) (x : E) (i j : Fin 3) :
    fderiv ℝ (cutoff_zetaGrad R) x (ee i) j = fderiv ℝ (cutoff_zetaGrad R) x (ee j) i := by
  rw [(cutoff_zetaGrad_hasFDerivAt R x).fderiv]
  simp [cutoff_bumpGrad_symm _ i j]

/-- The derivatives of the scaled cutoff function decay like the inverse powers of the
distance, with a constant that does not depend on the radius. -/
theorem cutoff_zetaGrad_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ R, 0 < R → ∀ x : E, x ≠ 0 →
    ‖cutoff_zetaGrad R x‖ ≤ M * ‖x‖⁻¹ ∧ ‖fderiv ℝ (cutoff_zetaGrad R) x‖ ≤ M * ‖x‖⁻¹ ^ 2 := by
  obtain ⟨M, hM, h⟩ := cutoff_bumpGrad_bound
  refine ⟨M, hM, fun R hR x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨h1, h2⟩ := h (R⁻¹ • x)
  rw [cutoff_norm_inv_smul hR] at h1 h2
  constructor
  · rw [cutoff_zetaGrad, norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le,
      ← div_eq_mul_inv, le_div_iff₀ hx0]
    calc _ = ‖x‖ / R * ‖cutoff_bumpGrad (R⁻¹ • x)‖ := by ring
      _ ≤ M := h1
  · rw [(cutoff_zetaGrad_hasFDerivAt R x).fderiv, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_pow ‖x‖, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc _ = (‖x‖ / R) ^ 2 * ‖fderiv ℝ cutoff_bumpGrad (R⁻¹ • x)‖ := by ring
      _ ≤ M := h2

end NoSlip
