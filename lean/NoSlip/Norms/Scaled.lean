-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Sums of dilated and translated fields

Pointwise bounds, supports and `L^q` norms of `x ↦ (ν / l) • ∑ j, e j (l⁻¹ • x - y j)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The constant that measures the union of `N` balls of radius `R`. -/
def norms_vol (N : ℕ) (R : ℝ) : ℝ := N * (R ^ 3 * (volume (ball (0 : E) 1)).toReal)

lemma norms_vol_nonneg (N : ℕ) {R : ℝ} (hR : 0 < R) : 0 ≤ norms_vol N R := by
  unfold norms_vol
  positivity

/-- A point outside the scaled balls is far from all centres after rescaling. -/
lemma norms_far {N : ℕ} {R l : ℝ} (hl : 0 < l) (y : Fin N → E) {x : E}
    (hx : x ∉ ⋃ j, closedBall (l • y j) (l * R)) (j : Fin N) : R < ‖l⁻¹ • x - y j‖ := by
  simp only [mem_iUnion, not_exists, mem_closedBall, not_le, dist_eq_norm] at hx
  have h1 : l⁻¹ • x - y j = l⁻¹ • (x - l • y j) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ hl]
  exact hx j

/-- The volume of the union of the scaled balls. -/
lemma norms_volume_union_le {N : ℕ} {R l : ℝ} (hR : 0 < R) (hl : 0 < l) (y : Fin N → E) :
    volume (⋃ j, closedBall (l • y j) (l * R)) ≤ ENNReal.ofReal (norms_vol N R * l ^ 3) := by
  have hfin : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  calc volume (⋃ j, closedBall (l • y j) (l * R))
      ≤ ∑ j, volume (closedBall (l • y j) (l * R)) := measure_iUnion_fintype_le _ _
    _ = ∑ _j : Fin N, ENNReal.ofReal ((l * R) ^ 3 * (volume (ball (0 : E) 1)).toReal) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
    _ = ENNReal.ofReal (norms_vol N R * l ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold norms_vol
        ring

/-- The `L^q` norm of a bounded function that vanishes outside the scaled balls. -/
lemma norms_eLpNorm_scaled_le {F : Type*} [NormedAddCommGroup F] {N : ℕ} {R M l q : ℝ}
    (hR : 0 < R) (hl : 0 < l) (hq : 1 ≤ q) (y : Fin N → E) {g : E → F} (hg : Continuous g)
    (h0 : ∀ x ∉ ⋃ j, closedBall (l • y j) (l * R), g x = 0) (hM : ∀ x, ‖g x‖ ≤ M) :
    eLpNorm g (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal (norms_vol N R ^ (1 / q) * l ^ (3 / q) * M) := by
  have hq0 : 0 < q := by linarith
  have hV := norms_vol_nonneg N hR
  set S := ⋃ j, closedBall (l • y j) (l * R) with hS
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun j => measurableSet_closedBall
  have hsupp : Function.support g ⊆ S := fun x hx => by
    by_contra h
    exact hx (h0 x h)
  have h1 : eLpNorm g (ENNReal.ofReal q) volume
      ≤ volume S ^ (1 / q) * ENNReal.ofReal M := by
    rw [← eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hsupp]
    refine (eLpNorm_le_of_ae_bound hg.aestronglyMeasurable (ae_of_all _ hM)).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq0.le, one_div]
  refine h1.trans ?_
  have h2 : norms_vol N R ^ (1 / q) * l ^ (3 / q) = (norms_vol N R * l ^ 3) ^ (1 / q) := by
    rw [Real.mul_rpow hV (by positivity), ← Real.rpow_natCast l 3, ← Real.rpow_mul hl.le]
    congr 2
    push_cast
    ring
  rw [h2, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  gcongr
  exact norms_volume_union_le hR hl y

/-- The sum of dilated and translated fields. -/
def norms_field {N : ℕ} (ν l : ℝ) (e : Fin N → E → E) (y : Fin N → E) (x : E) : E :=
  (ν / l) • ∑ j, e j (l⁻¹ • x - y j)

variable {N : ℕ} {R A ν l : ℝ} {e : Fin N → E → E} {y : Fin N → E}

lemma norms_field_contDiff (he : ∀ j, ContDiff ℝ 1 (e j)) :
    ContDiff ℝ 1 (norms_field ν l e y) := by
  unfold norms_field
  exact ContDiff.const_smul (ν / l) (ContDiff.sum fun j _ =>
    (he j).comp (f := fun x : E => l⁻¹ • x - y j) (by fun_prop))

lemma norms_field_grad (he : ∀ j, ContDiff ℝ 1 (e j)) (x : E) :
    grad (norms_field ν l e y) x = (ν / l * l⁻¹) • ∑ j, grad (e j) (l⁻¹ • x - y j) := by
  have h1 : ∀ j, HasFDerivAt (fun x => e j (l⁻¹ • x - y j))
      ((fderiv ℝ (e j) (l⁻¹ • x - y j)).comp (l⁻¹ • ContinuousLinearMap.id ℝ E)) x := fun j =>
    (((he j).differentiable one_ne_zero) _).hasFDerivAt.comp x
      (((hasFDerivAt_id x).const_smul l⁻¹).sub_const (y j))
  have h2 : HasFDerivAt (norms_field ν l e y) ((ν / l) • ∑ j,
      (fderiv ℝ (e j) (l⁻¹ • x - y j)).comp (l⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
    (HasFDerivAt.fun_sum fun j _ => h1 j).const_smul (ν / l)
  refine PiLp.ext fun i => ?_
  have h3 : ∀ z, grad (norms_field ν l e y) z i = fderiv ℝ (norms_field ν l e y) z (ee i) :=
    fun z => rfl
  have h4 : ∀ j z, grad (e j) z i = fderiv ℝ (e j) z (ee i) := fun j z => rfl
  rw [h3, h2.fderiv]
  simp [h4, Finset.smul_sum, smul_smul]

lemma norms_field_eq_zero (hl : 0 < l) (hs : ∀ j, tsupport (e j) ⊆ closedBall 0 R) {x : E}
    (hx : x ∉ ⋃ j, closedBall (l • y j) (l * R)) : norms_field ν l e y x = 0 := by
  have h : ∀ j, e j (l⁻¹ • x - y j) = 0 := fun j =>
    image_eq_zero_of_notMem_tsupport fun hj =>
      (norms_far hl y hx j).not_ge (by simpa using hs j hj)
  simp [norms_field, h]

lemma norms_field_grad_eq_zero (hl : 0 < l) (he : ∀ j, ContDiff ℝ 1 (e j))
    (hs : ∀ j, tsupport (e j) ⊆ closedBall 0 R) {x : E}
    (hx : x ∉ ⋃ j, closedBall (l • y j) (l * R)) : grad (norms_field ν l e y) x = 0 := by
  have h : ∀ j, grad (e j) (l⁻¹ • x - y j) = 0 := fun j => by
    have h1 : fderiv ℝ (e j) (l⁻¹ • x - y j) = 0 :=
      fderiv_of_notMem_tsupport ℝ fun hj =>
        (norms_far hl y hx j).not_ge (by simpa using hs j hj)
    ext i
    simp [grad, h1]
  simp [norms_field_grad he, h]

lemma norms_field_norm_le (hν : 0 < ν) (hl : 0 < l) (hA : ∀ j x, ‖e j x‖ ≤ A) (x : E) :
    ‖norms_field ν l e y x‖ ≤ ν / l * (N * A) := by
  rw [norms_field, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_sum_le_of_le _ fun j _ => hA j _).trans ?_
  simp

lemma norms_field_grad_norm_le (hν : 0 < ν) (hl : 0 < l) (he : ∀ j, ContDiff ℝ 1 (e j))
    (hA : ∀ j x, ‖grad (e j) x‖ ≤ A) (x : E) :
    ‖grad (norms_field ν l e y) x‖ ≤ ν / l * l⁻¹ * (N * A) := by
  rw [norms_field_grad he, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_sum_le_of_le _ fun j _ => hA j _).trans ?_
  simp

lemma norms_field_hasCompactSupport (hl : 0 < l)
    (hs : ∀ j, tsupport (e j) ⊆ closedBall 0 R) :
    HasCompactSupport (norms_field ν l e y) :=
  HasCompactSupport.intro (isCompact_iUnion fun j => isCompact_closedBall (l • y j) (l * R))
    fun _ hx => norms_field_eq_zero hl hs hx

end NoSlip
