-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Scaled.Bounds
public import NoSlip.Parts.Energy

/-!
# The initial velocity and the energy bound

The given field plus translated test fields is a no-slip field, and the square integral of a
no-slip solution with such an initial velocity is bounded up to the final time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Points outside the domain are not in the supports of the translates. -/
theorem scaled_translate_support {D : Set E} {N : ℕ} {R : ℝ} (hR : 0 ≤ R) {y : Fin N → E}
    (hballs : ∀ j, closedBall (y j) (4 * R) ⊆ D) {e : Fin N → E → E}
    (he : ∀ j, IsTestField (ball 0 R) (e j)) {x : E} (hx : x ∉ D) (j : Fin N) :
    x - y j ∉ tsupport (e j) := by
  intro hmem
  have h1 := (he j).support hmem
  rw [mem_ball_zero_iff, ← dist_eq_norm] at h1
  exact hx (hballs j (mem_closedBall.2 (by linarith)))

/-- The initial velocity is a no-slip field. -/
theorem scaled_datum {D : Set E} (hD : IsOpen D) {N : ℕ} {R : ℝ} (hR : 0 ≤ R) {y : Fin N → E}
    (hballs : ∀ j, closedBall (y j) (4 * R) ⊆ D) {e : Fin N → E → E}
    (he : ∀ j, IsTestField (ball 0 R) (e j)) {b : E → E} (hb : IsNoSlipField D b) :
    IsNoSlipField D (fun x => b x + ∑ j, e j (x - y j)) ∧
      ∀ x ∈ D, grad (fun x => b x + ∑ j, e j (x - y j)) x
        = grad b x + ∑ j, grad (e j) (x - y j) := by
  have hsm (j : Fin N) : ContDiff ℝ ∞ fun x => e j (x - y j) :=
    (he j).smooth.comp (contDiff_id.sub contDiff_const)
  have hdj (j : Fin N) (x : E) : DifferentiableAt ℝ (fun x => e j (x - y j)) x :=
    (hsm j).differentiable (by simp) x
  have hds (x : E) : DifferentiableAt ℝ (fun x => ∑ j, e j (x - y j)) x :=
    (ContDiff.sum fun j _ => hsm j).differentiable (n := ∞) (by simp) x
  have hdb (x : E) (hx : x ∈ D) : DifferentiableAt ℝ b x :=
    ((hb.smooth.contDiffAt (mem_of_superset (hD.mem_nhds hx) subset_closure))).differentiableAt
      (by simp)
  refine ⟨⟨hb.smooth.add (ContDiff.sum fun j _ => hsm j).contDiffOn, fun x hx => ?_,
    fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [scaled_divg_add (hdb x hx) (hds x), hb.div_free x hx,
      scaled_divg_sum Finset.univ fun j _ => hdj j x, zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [scaled_divg_translate, (he j).div_free]
  · have hxD : x ∉ D := by
      rw [hD.frontier_eq] at hx; exact hx.2
    rw [hb.no_slip x hx, zero_add]
    exact Finset.sum_eq_zero fun j _ =>
      image_eq_zero_of_notMem_tsupport (scaled_translate_support hR hballs he hxD j)
  · rw [scaled_grad_add (hdb x hx) (hds x), scaled_grad_sum Finset.univ fun j _ => hdj j x]
    simp_rw [scaled_grad_translate]

theorem scaled_enorm_sq_le (v w : E) : ‖v‖ₑ ^ 2 ≤ 2 * ‖v - w‖ₑ ^ 2 + 2 * ‖w‖ₑ ^ 2 := by
  have h1 : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa using norm_add_le (v - w) w
  have h2 : ‖v‖ ^ 2 ≤ 2 * ‖v - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v - w‖ - ‖w‖), norm_nonneg v]
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)] at h3
  simpa using h3

/-- The square integral of the velocity is bounded up to the final time. -/
theorem scaled_energy {D : Set E} (hD : IsSmoothBoundedDomain D) {u₀ : E → E}
    (h₀ : IsNoSlipField D u₀) {u : ℝ → E → E} {p : ℝ → E → ℝ}
    (hsol : IsNoSlipSolution 1 1 D u₀ u p) :
    ∃ A₀ : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in D, ‖u t x‖ₑ ^ 2 ≤ ENNReal.ofReal A₀ := by
  have hDm := hD.isOpen.measurableSet
  set I₀ : ℝ≥0∞ := ∫⁻ x in D, ‖u₀ x‖ₑ ^ 2 with hI₀
  have hI₀top : I₀ ≠ ⊤ := by
    obtain ⟨M, hM⟩ := hD.isBounded.isCompact_closure.exists_bound_of_continuousOn
      h₀.smooth.continuousOn
    have h1 : I₀ ≤ ENNReal.ofReal M ^ 2 * volume D := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hDm fun x hx => ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM x (subset_closure hx))
    exact (h1.trans_lt (ENNReal.mul_lt_top (by simp) hD.isBounded.measure_lt_top)).ne
  have hlim := hsol.continuous_H1 0 ⟨le_rfl, one_pos⟩
  obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1
    (hlim.eventually (gt_mem_nhds (one_pos : (0 : ℝ≥0∞) < 1)))
  refine ⟨(2 * 1 + 2 * I₀).toReal, fun t ht => ?_⟩
  rw [ENNReal.ofReal_toReal (by finiteness)]
  set s : ℝ := min (ε / 2) t with hs
  have hs0 : 0 < s := lt_min (by positivity) ht.1
  have hst : s ≤ t := min_le_right _ _
  have hs1 : s < 1 := hst.trans_lt ht.2
  have h1 : ∫⁻ x in D, ‖u t x‖ₑ ^ 2 ≤ ∫⁻ x in D, ‖u s x‖ₑ ^ 2 := by
    rw [parts_lintegral_velocity hD hsol ht, parts_lintegral_velocity hD hsol ⟨hs0, hs1⟩]
    exact ENNReal.ofReal_le_ofReal (parts_energy_antitone hD hsol hs0 hst ht.2)
  have h2 : ∫⁻ x in D, ‖u s x - u 0 x‖ₑ ^ 2 + ‖grad (u s) x - grad (u 0) x‖ₑ ^ 2 < 1 := by
    refine hεb ⟨?_, hs0.le, hs1⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hm : AEMeasurable (fun x => 2 * ‖u₀ x‖ₑ ^ 2) (volume.restrict D) :=
    (((h₀.smooth.continuousOn.mono subset_closure).aestronglyMeasurable hDm).eNorm.pow_const
      2).const_mul 2
  refine h1.trans ?_
  calc ∫⁻ x in D, ‖u s x‖ₑ ^ 2
      ≤ ∫⁻ x in D, (2 * ‖u s x - u 0 x‖ₑ ^ 2 + 2 * ‖u₀ x‖ₑ ^ 2) := by
        refine setLIntegral_mono' hDm fun x hx => ?_
        rw [← hsol.initial x (subset_closure hx)]
        exact scaled_enorm_sq_le _ _
    _ = 2 * (∫⁻ x in D, ‖u s x - u 0 x‖ₑ ^ 2) + 2 * I₀ := by
        rw [lintegral_add_right' _ hm, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ ≤ 2 * 1 + 2 * I₀ := by
        gcongr
        exact (lintegral_mono fun x => le_self_add).trans h2.le

end NoSlip
