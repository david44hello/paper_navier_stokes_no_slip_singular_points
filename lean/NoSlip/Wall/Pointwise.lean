-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Wall.Param

/-!
# The pointwise divergence identity behind the local energy equality
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace NoSlip

theorem wall_sum_ee (v : E) : v = ∑ i, v i • ee i := by
  ext j
  simp only [ee, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> simp

theorem wall_map_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (v : E) : L v = ∑ i, v i • L (ee i) := by
  conv_lhs => rw [wall_sum_ee v]
  simp

theorem wall_norm_grad_sq (U : E → E) (x : E) :
    ‖grad U x‖ ^ 2 = ∑ i, ‖fderiv ℝ U x (ee i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

/-- The `i`-th component of the energy flux. -/
def wall_flux (U : E → E) (P Z : E → ℝ) (i : Fin 3) (y : E) : ℝ :=
  2 * Z y * ⟪U y, fderiv ℝ U y (ee i)⟫ - ‖U y‖ ^ 2 * fderiv ℝ Z y (ee i)
    - Z y * ‖U y‖ ^ 2 * U y i - 2 * (Z y * P y * U y i)

theorem wall_flux_deriv {U : E → E} {P Z : E → ℝ} {x : E} (hU : ContDiffAt ℝ 2 U x)
    (hP : DifferentiableAt ℝ P x) (hZ : ContDiffAt ℝ 2 Z x) (i : Fin 3) :
    fderiv ℝ (wall_flux U P Z i) x (ee i) =
      2 * fderiv ℝ Z x (ee i) * ⟪U x, fderiv ℝ U x (ee i)⟫
      + 2 * Z x * (‖fderiv ℝ U x (ee i)‖ ^ 2
        + ⟪U x, fderiv ℝ (fun y => fderiv ℝ U y (ee i)) x (ee i)⟫)
      - (2 * ⟪U x, fderiv ℝ U x (ee i)⟫ * fderiv ℝ Z x (ee i)
        + ‖U x‖ ^ 2 * fderiv ℝ (fun y => fderiv ℝ Z y (ee i)) x (ee i))
      - (fderiv ℝ Z x (ee i) * ‖U x‖ ^ 2 * U x i
        + Z x * (2 * ⟪U x, fderiv ℝ U x (ee i)⟫) * U x i
        + Z x * ‖U x‖ ^ 2 * fderiv ℝ U x (ee i) i)
      - 2 * (fderiv ℝ Z x (ee i) * P x * U x i + Z x * fderiv ℝ P x (ee i) * U x i
        + Z x * P x * fderiv ℝ U x (ee i) i) := by
  have hUd : HasFDerivAt U (fderiv ℝ U x) x := (hU.differentiableAt (by simp)).hasFDerivAt
  have hZd : HasFDerivAt Z (fderiv ℝ Z x) x := (hZ.differentiableAt (by simp)).hasFDerivAt
  have hPd : HasFDerivAt P (fderiv ℝ P x) x := hP.hasFDerivAt
  have hVi : HasFDerivAt (fun y => fderiv ℝ U y (ee i))
      (fderiv ℝ (fun y => fderiv ℝ U y (ee i)) x) x :=
    (((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)).hasFDerivAt
  have hZi : HasFDerivAt (fun y => fderiv ℝ Z y (ee i))
      (fderiv ℝ (fun y => fderiv ℝ Z y (ee i)) x) x :=
    (((hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)).hasFDerivAt
  have hUi : HasFDerivAt (fun y => U y i)
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (fderiv ℝ U x)) x :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x hUd
  have hN := hUd.norm_sq
  have h := ((((hZd.const_mul 2).mul (hUd.inner ℝ hVi)).sub (hN.mul hZi)).sub
    ((hZd.mul hN).mul hUi)).sub (((hZd.mul hPd).mul hUi).const_mul 2)
  have h' : HasFDerivAt (wall_flux U P Z i) _ x := h
  rw [h'.fderiv]
  simp [fderivInnerCLM_apply]
  ring

/-- The divergence of the energy flux of a solenoidal field. -/
theorem wall_flux_divergence {U : E → E} {P Z : E → ℝ} {x : E} (hU : ContDiffAt ℝ 2 U x)
    (hP : DifferentiableAt ℝ P x) (hZ : ContDiffAt ℝ 2 Z x) (hdiv : divg U x = 0) :
    ∑ i, fderiv ℝ (wall_flux U P Z i) x (ee i) =
      2 * Z x * ⟪U x, lap U x - adv U U x - gradient P x⟫ + 2 * (Z x * ‖grad U x‖ ^ 2)
      - ‖U x‖ ^ 2 * ∑ i, fderiv ℝ (fun y => fderiv ℝ Z y (ee i)) x (ee i)
      - (‖U x‖ ^ 2 + 2 * P x) * fderiv ℝ Z x (U x) := by
  have h1 : ⟪U x, gradient P x⟫ = ∑ i, U x i * fderiv ℝ P x (ee i) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, wall_map_eq_sum]
    simp
  have h2 : ⟪U x, adv U U x⟫ = ∑ i, U x i * ⟪U x, fderiv ℝ U x (ee i)⟫ := by
    rw [adv, wall_map_eq_sum, inner_sum]
    simp [inner_smul_right]
  have h3 : ⟪U x, lap U x⟫ = ∑ i, ⟪U x, fderiv ℝ (fun y => fderiv ℝ U y (ee i)) x (ee i)⟫ := by
    rw [lap, inner_sum]
  have h4 : fderiv ℝ Z x (U x) = ∑ i, U x i * fderiv ℝ Z x (ee i) := by
    rw [wall_map_eq_sum]; simp
  simp only [wall_flux_deriv hU hP hZ]
  rw [inner_sub_right, inner_sub_right, h1, h2, h3, h4, wall_norm_grad_sq]
  rw [divg] at hdiv
  simp only [Fin.sum_univ_three] at hdiv ⊢
  linear_combination (-(Z x * ‖U x‖ ^ 2) - 2 * Z x * P x) * hdiv

end NoSlip
