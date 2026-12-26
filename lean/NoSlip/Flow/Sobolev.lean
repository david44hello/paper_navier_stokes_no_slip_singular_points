-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Flow.Graph

/-!
# The Sobolev embedding of the energy space
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {D : Set E} {φ ψ : E → E}

/-- The operator norm of the derivative is controlled by the norm of the gradient. -/
theorem flow_norm_fderiv_le (u : E → E) (x : E) : ‖fderiv ℝ u x‖ ≤ 3 * ‖grad u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ i, v i • ee i := by
    ext j
    simp [ee, Finset.sum_apply, Pi.single_apply]
  have h1 : fderiv ℝ u x v = ∑ i, v i • grad u x i := by
    conv_lhs => rw [hv]
    simp [flow_grad_apply]
  rw [h1]
  calc ‖∑ i, v i • grad u x i‖ ≤ ∑ i : Fin 3, ‖v‖ * ‖grad u x‖ := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul]
        gcongr
        · exact PiLp.norm_apply_le v i
        · exact PiLp.norm_apply_le (grad u x) i
    _ = 3 * ‖grad u x‖ * ‖v‖ := by simp; ring

/-- The Sobolev inequality on test fields. -/
theorem flow_sobolev : ∃ C : ℝ≥0, ∀ φ : flow_tests univ,
    ‖flow_vecL univ 6 φ‖ ≤ C * ‖flow_gradL univ φ‖ := by
  set C₀ : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) ((2 : ℝ≥0) : ℝ)
  refine ⟨C₀ * 3, fun φ => ?_⟩
  have hfin : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E) (u := φ.1)
    (φ.2.smooth.of_le (by simp)) φ.2.compact (p := 2) (p' := 6) (by norm_num)
    (by rw [hfin]; norm_num) (by rw [hfin]; norm_num)
  have h2 : eLpNorm (fderiv ℝ φ.1) 2 (volume : Measure E)
      ≤ (3 : ℝ≥0) * eLpNorm (grad φ.1) 2 volume := by
    exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (φ.2.smooth.continuous_fderiv (by simp)).aestronglyMeasurable
      (ae_of_all _ fun x => flow_norm_fderiv_le φ.1 x) 2
  have h3 : eLpNorm φ.1 6 (volume : Measure E)
      ≤ (C₀ * 3 : ℝ≥0) * eLpNorm (grad φ.1) 2 volume := by
    refine h1.trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right h2 _
  have h4 : ‖flow_vecL univ 6 φ‖ = (eLpNorm φ.1 6 (volume : Measure E)).toReal :=
    Lp.norm_toLp _ (flow_memLp_test φ.2 6)
  have h5 : ‖flow_gradL univ φ‖ = (eLpNorm (grad φ.1) 2 (volume : Measure E)).toReal :=
    Lp.norm_toLp _ (flow_memLp_grad φ.2 2)
  rw [h4, h5]
  refine (ENNReal.toReal_mono ?_ h3).trans_eq ?_
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (flow_memLp_grad φ.2 2).eLpNorm_ne_top
  · rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- The Sobolev embedding as a bounded map on gradient fields. -/
theorem flow_exists_velocityMap : ∃ vel : L2G →L[ℝ] L6, IsVelocityMap vel := by
  obtain ⟨C, hC⟩ := flow_sobolev
  have hn : ∃ C : ℝ, ∀ φ, ‖flow_vecL univ 6 φ‖ ≤ C * ‖flow_gradX univ φ‖ := ⟨C, hC⟩
  refine ⟨(flow_vecL univ 6).extendOfNorm (flow_gradX univ) ∘L
    (Xs univ).orthogonalProjectionOnto, fun φ hφ g hg => ?_, fun g hg => ?_⟩
  · have h1 : (Xs univ).orthogonalProjectionOnto g = flow_gradX univ ⟨φ, hφ⟩ := by
      have h2 : g = ((flow_gradX univ ⟨φ, hφ⟩ : Xs univ) : L2G) := (flow_gradL_eq hφ hg).symm
      conv_lhs => rw [h2]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
    rw [ContinuousLinearMap.comp_apply, h1,
      LinearMap.extendOfNorm_eq (flow_gradX_dense univ) hn]
    exact flow_vecL_coe 6 ⟨φ, hφ⟩
  · rw [ContinuousLinearMap.comp_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hg, map_zero]

end NoSlip
