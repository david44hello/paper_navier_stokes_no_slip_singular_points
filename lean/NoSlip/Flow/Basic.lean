-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Test fields: linearity, integrability and integration by parts
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {D D' : Set E} {φ ψ : E → E}

theorem flow_norm_ee (i : Fin 3) : ‖ee i‖ = 1 := by simp [ee]

theorem flow_grad_apply (u : E → E) (x : E) (i : Fin 3) :
    grad u x i = fderiv ℝ u x (ee i) := rfl

/-- The partial derivatives of a smooth field are smooth. -/
theorem flow_smooth_partial (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (ee i)) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The partial derivatives of a compactly supported field are compactly supported. -/
theorem flow_compact_partial (hφ : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (fun y => fderiv ℝ φ y (ee i)) :=
  hφ.fderiv_apply (𝕜 := ℝ) (ee i)

theorem flow_continuous_grad (hφ : ContDiff ℝ ∞ φ) : Continuous (grad φ) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (flow_smooth_partial hφ i).continuous)

theorem flow_compact_grad (hφ : HasCompactSupport φ) : HasCompactSupport (grad φ) := by
  refine (hφ.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] E =>
    (WithLp.toLp 2 fun i => L (ee i) : G)) ?_
  ext i j
  simp

theorem flow_continuous_lap (hφ : ContDiff ℝ ∞ φ) : Continuous (lap φ) :=
  continuous_finsetSum _ fun i _ =>
    (flow_smooth_partial (flow_smooth_partial hφ i) i).continuous

theorem flow_compact_lap (hφ : HasCompactSupport φ) : HasCompactSupport (lap φ) := by
  have h : ∀ i, HasCompactSupport
      (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (ee i)) x (ee i)) :=
    fun i => flow_compact_partial (flow_compact_partial hφ i) i
  have h2 : lap φ = (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (ee 0)) x (ee 0))
      + (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (ee 1)) x (ee 1))
      + fun x => fderiv ℝ (fun y => fderiv ℝ φ y (ee 2)) x (ee 2) := by
    ext x : 1
    simp only [lap, Fin.sum_univ_three, Pi.add_apply]
  rw [h2]
  exact ((h 0).add (h 1)).add (h 2)

theorem flow_test_mono (h : D ⊆ D') (hφ : IsTestField D φ) : IsTestField D' φ :=
  ⟨hφ.smooth, hφ.compact, hφ.support.trans h, hφ.div_free⟩

theorem flow_grad_add (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    grad (φ + ψ) = grad φ + grad ψ := by
  ext x i j
  have h1 := (hφ.differentiable (by simp)) x
  have h2 := (hψ.differentiable (by simp)) x
  simp [grad, fderiv_add h1 h2]

theorem flow_grad_smul (hφ : ContDiff ℝ ∞ φ) (c : ℝ) :
    grad (c • φ) = c • grad φ := by
  ext x i j
  have h1 := (hφ.differentiable (by simp)) x
  simp [grad, fderiv_const_smul h1 c]

theorem flow_test_add (hφ : IsTestField D φ) (hψ : IsTestField D ψ) : IsTestField D (φ + ψ) := by
  refine ⟨hφ.smooth.add hψ.smooth, hφ.compact.add hψ.compact,
    (tsupport_add φ ψ).trans (union_subset hφ.support hψ.support), fun x => ?_⟩
  have h1 := (hφ.smooth.differentiable (by simp)) x
  have h2 := (hψ.smooth.differentiable (by simp)) x
  have h3 := hφ.div_free x
  have h4 := hψ.div_free x
  have h5 : divg (φ + ψ) x = divg φ x + divg ψ x := by
    simp [divg, fderiv_add h1 h2, Finset.sum_add_distrib]
  rw [h5, h3, h4, add_zero]

theorem flow_test_smul (hφ : IsTestField D φ) (c : ℝ) : IsTestField D (c • φ) := by
  refine ⟨hφ.smooth.const_smul c, hφ.compact.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c φ)).trans hφ.support, fun x => ?_⟩
  have h1 := (hφ.smooth.differentiable (by simp)) x
  have h3 := hφ.div_free x
  have h5 : divg (c • φ) x = c * divg φ x := by
    simp [divg, fderiv_const_smul h1 c, Finset.mul_sum]
  rw [h5, h3, mul_zero]

theorem flow_test_zero : IsTestField D (0 : E → E) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport], fun x => by simp [divg]⟩

theorem flow_memLp_test (hφ : IsTestField D φ) (p : ℝ≥0∞) : MemLp φ p (volume : Measure E) :=
  hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact

theorem flow_memLp_grad (hφ : IsTestField D φ) (p : ℝ≥0∞) :
    MemLp (grad φ) p (volume : Measure E) :=
  (flow_continuous_grad hφ.smooth).memLp_of_hasCompactSupport (flow_compact_grad hφ.compact)

/-- The inner product of three-space as a bilinear map. -/
theorem flow_exists_bilin : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ u v, B u v = inner ℝ u v) ∧ ‖B‖ ≤ 1 :=
  ⟨innerSL ℝ, fun _ _ => rfl, norm_innerSL_le ℝ⟩

/-- Integration by parts in one coordinate direction. -/
theorem flow_parts (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 3) :
    ∫ x, inner ℝ (φ x) (fderiv ℝ ψ x (ee i)) = - ∫ x, inner ℝ (fderiv ℝ φ x (ee i)) (ψ x) := by
  obtain ⟨B, hB, -⟩ := flow_exists_bilin
  simp only [← hB]
  refine integral_bilinear_fderiv_right_eq_neg_left_of_integrable ?_ ?_ ?_
    (fun x _ => (hφ.differentiable (by simp)) x) (fun x _ => (hψ.differentiable (by simp)) x)
  all_goals simp only [hB]
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((flow_smooth_partial hφ i).continuous).inner hψ.continuous
    · exact (flow_compact_partial hφc i).mono fun x hx h0 => hx (by simp [h0])
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφ.continuous.inner (flow_smooth_partial hψ i).continuous
    · exact hφc.mono fun x hx h0 => hx (by simp [h0])
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφ.continuous.inner hψ.continuous
    · exact hφc.mono fun x hx h0 => hx (by simp [h0])

/-- Integration by parts for the Laplacian. -/
theorem flow_parts_lap (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) :
    ∫ x, inner ℝ (grad φ x) (grad ψ x) = - ∫ x, inner ℝ (lap φ x) (ψ x) := by
  have h1 : ∀ x, inner ℝ (grad φ x) (grad ψ x)
      = ∑ i, inner ℝ (fderiv ℝ φ x (ee i)) (fderiv ℝ ψ x (ee i)) := fun x => by
    simp only [PiLp.inner_apply, flow_grad_apply]
  have h2 : ∀ x, inner ℝ (lap φ x) (ψ x)
      = ∑ i, inner ℝ (fderiv ℝ (fun y => fderiv ℝ φ y (ee i)) x (ee i)) (ψ x) := fun x => by
    simp only [lap, sum_inner]
  simp only [h1, h2]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ =>
      flow_parts (flow_smooth_partial hφ i) (flow_compact_partial hφc i) hψ i
  · intro i _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((flow_smooth_partial (flow_smooth_partial hφ i) i).continuous).inner hψ.continuous
    · exact (flow_compact_partial (flow_compact_partial hφc i) i).mono
        fun x hx h0 => hx (by simp [h0])
  · intro i _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((flow_smooth_partial hφ i).continuous).inner (flow_smooth_partial hψ i).continuous
    · exact (flow_compact_partial hφc i).mono fun x hx h0 => hx (by simp [h0])

end NoSlip
