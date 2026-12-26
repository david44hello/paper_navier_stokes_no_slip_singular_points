-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Flow.Graph

/-!
# Velocities of the closed graph, the bounded case, and duality
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {D : Set E} {φ ψ : E → E}

/-- Vector fields with integrable third power. -/
abbrev flow_L3 := Lp E 3 (volume : Measure E)

instance flow_fact_one_le_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

instance flow_holder_conjugate : ENNReal.HolderConjugate (3 / 2) 3 where
  inv_add_inv_eq_inv := by
    rw [ENNReal.inv_div (by simp) (by simp), inv_one, ENNReal.div_eq_inv_mul, ← mul_add_one,
      show (2 : ℝ≥0∞) + 1 = 3 by norm_num, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- Almost everywhere equality of elements of two Lebesgue spaces is a closed condition. -/
theorem flow_isClosed_ae_eq (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsClosed {z : Lp E p (volume : Measure E) × Lp E q (volume : Measure E) |
      ⇑z.1 =ᵐ[volume] ⇑z.2} := by
  refine IsSeqClosed.isClosed fun z z₀ hz hlim => ?_
  have h1 := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto z₀).comp hlim)
  have h2 := tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto z₀).comp hlim)
  exact tendstoInMeasure_ae_unique h1 (h2.congr_left fun n => (hz n).symm)

/-- The velocity of an element of the closed graph is its first component. -/
theorem flow_graph_vel {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel)
    {w : WithLp 2 (L2 × L2G)} (hw : w ∈ flow_graph D) :
    ⇑w.fst =ᵐ[volume] ⇑(vel w.snd) := by
  refine flow_graph_induction (p := fun w => ⇑w.fst =ᵐ[volume] ⇑(vel w.snd)) ?_ (fun φ => ?_) hw
  · exact (flow_isClosed_ae_eq 2 6).preimage
      (flow_continuous_fst.prodMk (vel.continuous.comp flow_continuous_snd))
  · exact (flow_vecL_coe 2 φ).trans
      (hvel.1 φ.1 (flow_test_mono (subset_univ D) φ.2) (flow_gradL D φ) (flow_gradL_coe φ)).symm

/-- On a bounded set the lower norms of a test field are controlled by the gradient. -/
theorem flow_bounded_bound {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel)
    (hD : Bornology.IsBounded D) {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≤ 6) :
    ∃ C : ℝ, ∀ φ : flow_tests D, ‖flow_vecL D p φ‖ ≤ C * ‖flow_gradX D φ‖ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (volume.restrict D : Measure E) univ
      ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal) ≤ c := by
    have h1 : (volume.restrict D : Measure E) univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top.ne
    have h2 : 0 ≤ 1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le
        (ENNReal.toReal_pos hp0.ne' (hp.trans_lt (by simp)).ne)
        (ENNReal.toReal_mono (by simp) hp)
    exact ⟨_, (ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg h2 h1)).ge⟩
  refine ⟨c * ‖vel‖, fun φ => ?_⟩
  have hs : Function.support φ.1 ⊆ D := (subset_tsupport _).trans φ.2.support
  have h1 : eLpNorm φ.1 p (volume : Measure E) ≤ c * eLpNorm φ.1 6 volume := by
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume.restrict D : Measure E))
      hp φ.2.smooth.continuous.aestronglyMeasurable
    have hm := φ.2.smooth.continuous.aestronglyMeasurable (μ := (volume : Measure E))
    rw [eLpNorm_restrict_eq_of_support_subset hm hs,
      eLpNorm_restrict_eq_of_support_subset hm hs] at h2
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_left hc _
  have h3 : ‖flow_vecL D p φ‖ = (eLpNorm φ.1 p (volume : Measure E)).toReal :=
    Lp.norm_toLp _ (flow_memLp_test φ.2 p)
  have h4 : ‖vel (flow_gradL D φ)‖ = (eLpNorm φ.1 6 (volume : Measure E)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae
      (hvel.1 φ.1 (flow_test_mono (subset_univ D) φ.2) (flow_gradL D φ) (flow_gradL_coe φ))]
  calc ‖flow_vecL D p φ‖ ≤ c * ‖vel (flow_gradL D φ)‖ := by
        rw [h3, h4]
        refine (ENNReal.toReal_mono ?_ h1).trans_eq ?_
        · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (flow_memLp_test φ.2 6).eLpNorm_ne_top
        · rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    _ ≤ c * (‖vel‖ * ‖flow_gradX D φ‖) := by gcongr; exact vel.le_opNorm _
    _ = c * ‖vel‖ * ‖flow_gradX D φ‖ := by ring

/-- On a bounded set the velocity is a bounded map into the lower Lebesgue spaces. -/
theorem flow_exists_lower {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel)
    (hD : Bornology.IsBounded D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p) (hp : p ≤ 6) :
    ∃ J : Xs D →L[ℝ] Lp E p (volume : Measure E),
      (∀ φ : flow_tests D, J (flow_gradX D φ) = flow_vecL D p φ) ∧
      ∀ x : Xs D, ⇑(J x) =ᵐ[volume] ⇑(vel x) := by
  have hb := flow_bounded_bound hvel hD hp0 hp
  refine ⟨(flow_vecL D p).extendOfNorm (flow_gradX D),
    fun φ => LinearMap.extendOfNorm_eq (flow_gradX_dense D) hb φ, fun x => ?_⟩
  refine (flow_gradX_dense D).induction_on (p := fun x : Xs D =>
    ⇑((flow_vecL D p).extendOfNorm (flow_gradX D) x) =ᵐ[volume] ⇑(vel x)) x ?_ fun φ => ?_
  · exact (flow_isClosed_ae_eq p 6).preimage
      ((ContinuousLinearMap.continuous _).prodMk (vel.continuous.comp continuous_subtype_val))
  · rw [LinearMap.extendOfNorm_eq (flow_gradX_dense D) hb φ]
    exact (flow_vecL_coe p φ).trans
      (hvel.1 φ.1 (flow_test_mono (subset_univ D) φ.2) (flow_gradL D φ) (flow_gradL_coe φ)).symm

/-- On a bounded set every element of the energy space belongs to the closed graph, together
with its velocity. -/
theorem flow_lower_mem_graph {J : Xs D →L[ℝ] L2}
    (hJ : ∀ φ : flow_tests D, J (flow_gradX D φ) = flow_vecL D 2 φ) (x : Xs D) :
    WithLp.toLp 2 (J x, (x : L2G)) ∈ flow_graph D := by
  refine (flow_gradX_dense D).induction_on (p := fun x : Xs D =>
    WithLp.toLp 2 (J x, (x : L2G)) ∈ flow_graph D) x ?_ fun φ => ?_
  · have hc : Continuous fun x : Xs D => WithLp.toLp 2 (J x, (x : L2G)) :=
      (WithLp.prod_continuous_toLp 2 L2 L2G).comp (J.continuous.prodMk continuous_subtype_val)
    exact (flow_graph_closed D).preimage hc
  · rw [hJ]
    exact flow_pair_mem φ

/-- Interpolation between the second and the sixth power. -/
theorem flow_interp {a : E → E} (h2 : MemLp a 2 (volume : Measure E))
    (h6 : MemLp a 6 (volume : Measure E)) : MemLp a 3 (volume : Measure E) ∧
      eLpNorm a 3 volume ≤ eLpNorm a 2 volume ^ (1 / 2 : ℝ) * eLpNorm a 6 volume ^ (1 / 2 : ℝ) := by
  have hm := h2.aestronglyMeasurable
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  haveI : ENNReal.HolderTriple 4 12 3 := by
    refine ⟨?_⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have e2 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 2 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le]
    simp only [ENNReal.toReal_ofNat]; norm_num
  have e6 : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 6 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le]
    simp only [ENNReal.toReal_ofNat]; norm_num
  have h1 : eLpNorm a 3 (volume : Measure E)
      ≤ eLpNorm a 2 volume ^ (1 / 2 : ℝ) * eLpNorm a 6 volume ^ (1 / 2 : ℝ) := by
    have hm' : AEStronglyMeasurable (fun x => ‖a x‖ ^ (1 / 2 : ℝ)) (volume : Measure E) :=
      (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable
    have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 4) (q := 12) (r := 3)
      (fun s t : ℝ => s * t) 1 (by fun_prop) hm' hm'
      (ae_of_all _ fun x => by simp)
    rw [eLpNorm_norm_rpow a hm hq, eLpNorm_norm_rpow a hm hq, e2, e6, ENNReal.coe_one,
      one_mul] at h3
    refine le_trans (le_of_eq ?_) h3
    refine eLpNorm_congr_norm_ae hm (hm'.mul hm') (ae_of_all _ fun x => ?_)
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hq.le hq.le]
    norm_num
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (h1.trans_lt ?_), h1⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le h2.eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg hq.le h6.eLpNorm_ne_top)

/-- The transpose of a bounded map into `L³`, as a map on `L^{3/2}`. -/
theorem flow_exists_dual {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] flow_L3) : ∃ A' : L32 →L[ℝ] X,
      (∀ (f : L32) (x : X), inner ℝ (A' f) x = ∫ y, inner ℝ (f y) (A x y)) ∧ ‖A'‖ ≤ ‖A‖ := by
  obtain ⟨B, hB, hBn⟩ := flow_exists_bilin
  set P := B.lpPairing (volume : Measure E) (3 / 2) 3 with hP
  have hPn : ‖P‖ ≤ 1 := B.norm_lpPairing_le.trans hBn
  let R : L32 →ₗ[ℝ] X :=
    { toFun := fun f => (InnerProductSpace.toDual ℝ X).symm ((P f).comp A)
      map_add' := fun f g => by
        rw [map_add, ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c f => by
        rw [map_smul, ContinuousLinearMap.smul_comp, map_smulₛₗ]
        simp }
  have hR : ∀ f, ‖R f‖ ≤ ‖A‖ * ‖f‖ := fun f => by
    change ‖(InnerProductSpace.toDual ℝ X).symm ((P f).comp A)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    calc ‖(P f).comp A‖ ≤ ‖P f‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 * ‖f‖) * ‖A‖ := by gcongr; exact P.le_of_opNorm_le hPn f
      _ = ‖A‖ * ‖f‖ := by ring
  refine ⟨R.mkContinuous ‖A‖ hR, fun f x => ?_, LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _⟩
  change inner ℝ ((InnerProductSpace.toDual ℝ X).symm ((P f).comp A)) x = _
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, hP,
    ContinuousLinearMap.lpPairing_eq_integral]
  simp only [hB]

end NoSlip
