-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Scaled.Bounds

/-!
# The solution as a sum of cut off profiles and a lower order field

The velocity and its gradient on a part of the domain, in terms of the cut off profiles and
the correction.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The field `u` with path `w` in the energy space is the sum of the translates of the cut off
profile `a` and a field with path `v` of lower order. -/
structure scaled_IsSum {N : ℕ} (P : Profile) (C R κ B : ℝ) (D : Set E) (y : Fin N → E)
    (vel : L2G →L[ℝ] L6) (a u : ℝ → E → E) (w v : ℝ → L2G) : Prop where
  R_pos : 0 < R
  C_pos : 0 < C
  κ_pos : 0 < κ
  κ_lt : κ < 1 / 4
  B_nonneg : 0 ≤ B
  isOpen : IsOpen D
  isVel : IsVelocityMap vel
  cut : IsCutoff P C R a
  balls : ∀ j, closedBall (y j) (4 * R) ⊆ D
  disj : Pairwise fun i j => Disjoint (closedBall (y i) (4 * R)) (closedBall (y j) (4 * R))
  path_grad : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t) =ᵐ[volume] D.indicator (grad (u t))
  path_vel : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(vel (w t)) =ᵐ[volume] D.indicator (u t)
  sum : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t) =ᵐ[volume] fun x => ∑ j, grad (a t) (x - y j) + v t x
  rate : ∀ t ∈ Ico (0 : ℝ) 1, ‖v t‖ ≤ B * (1 - t) ^ (κ - 1 / 4)

namespace scaled_IsSum

variable {N : ℕ} {P : Profile} {C R κ B : ℝ} {D : Set E} {y : Fin N → E}
  {vel : L2G →L[ℝ] L6} {a u : ℝ → E → E} {w v : ℝ → L2G}

theorem scaled_vel_eq (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ⇑(vel (w t)) =ᵐ[volume] fun x => ∑ j, a t (x - y j) + vel (v t) x := by
  refine scaled_vel_sum h.isVel (φ := fun j x => a t (x - y j))
    (fun j => scaled_testField_translate (h.cut.test t ht.2) (y j) fun _ _ => mem_univ _) ?_
  simp_rw [scaled_grad_translate]
  exact h.sum t ht

theorem scaled_ae_of_indicator {F : Type*} [Zero F] {f g : E → F} {s : Set E}
    (hs : MeasurableSet s) (hsD : s ⊆ D) (h : g =ᵐ[volume] D.indicator f) :
    f =ᵐ[volume.restrict s] g := by
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hs] with x hx hxs
  rw [hx, indicator_of_mem (hsD hxs)]

/-- The gradient on a part of the domain. -/
theorem scaled_grad_ae (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {s : Set E} (hs : MeasurableSet s) (hsD : s ⊆ D) :
    grad (u t) =ᵐ[volume.restrict s] fun x => ∑ j, grad (a t) (x - y j) + v t x :=
  (scaled_ae_of_indicator hs hsD (h.path_grad t ht)).trans (ae_restrict_of_ae (h.sum t ht))

/-- The velocity on a part of the domain. -/
theorem scaled_vel_ae (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {s : Set E} (hs : MeasurableSet s) (hsD : s ⊆ D) :
    u t =ᵐ[volume.restrict s] fun x => ∑ j, a t (x - y j) + vel (v t) x :=
  (scaled_ae_of_indicator hs hsD (h.path_vel t ht)).trans (ae_restrict_of_ae (h.scaled_vel_eq ht))

theorem scaled_v_le (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (s : Set E) :
    eLpNorm (v t) 2 (volume.restrict s) ≤ ENNReal.ofReal (B * (1 - t) ^ (κ - 1 / 4)) := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h.rate t ht)

theorem scaled_vel_v_le (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (s : Set E) :
    eLpNorm (vel (v t)) 6 (volume.restrict s)
      ≤ ENNReal.ofReal (‖vel‖ * B * (1 - t) ^ (κ - 1 / 4)) := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [← Lp.eNorm_def, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((vel.le_opNorm _).trans ?_)
  rw [mul_assoc]
  gcongr
  exact h.rate t ht

/-- Upper bound for the gradient on a part of the domain. -/
theorem scaled_grad_le (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {s : Set E} (hs : MeasurableSet s) (hsD : s ⊆ D) :
    eLpNorm (grad (u t)) 2 (volume.restrict s)
      ≤ ∑ j, eLpNorm (fun x => grad (a t) (x - y j)) 2 (volume.restrict s)
        + ENNReal.ofReal (B * (1 - t) ^ (κ - 1 / 4)) := by
  rw [eLpNorm_congr_ae (h.scaled_grad_ae ht hs hsD)]
  have h1 := eLpNorm_add_le (p := 2) (μ := volume.restrict s)
    (f := ∑ j, fun x => grad (a t) (x - y j)) (g := v t) one_le_two
  have h2 : (∑ j, fun x => grad (a t) (x - y j)) + ⇑(v t)
      = fun x => ∑ j, grad (a t) (x - y j) + v t x := by
    ext1 x; simp
  rw [h2] at h1
  exact h1.trans (add_le_add (eLpNorm_sum_le one_le_two) (h.scaled_v_le ht s))

/-- Upper bound for the velocity on a part of the domain. -/
theorem scaled_vel_le (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {s : Set E} (hs : MeasurableSet s) (hsD : s ⊆ D) :
    eLpNorm (u t) 6 (volume.restrict s)
      ≤ ∑ j, eLpNorm (fun x => a t (x - y j)) 6 (volume.restrict s)
        + ENNReal.ofReal (‖vel‖ * B * (1 - t) ^ (κ - 1 / 4)) := by
  rw [eLpNorm_congr_ae (h.scaled_vel_ae ht hs hsD)]
  have h1 := eLpNorm_add_le (p := 6) (μ := volume.restrict s)
    (f := ∑ j, fun x => a t (x - y j)) (g := vel (v t)) (by norm_num)
  have h2 : (∑ j, fun x => a t (x - y j)) + ⇑(vel (v t))
      = fun x => ∑ j, a t (x - y j) + vel (v t) x := by
    ext1 x; simp
  rw [h2] at h1
  exact h1.trans (add_le_add (eLpNorm_sum_le (by norm_num)) (h.scaled_vel_v_le ht s))

/-- Away from the other centers only one translate is present. -/
theorem scaled_other_zero (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {i j : Fin N} (hij : i ≠ j) {x : E} (hx : x ∈ ball (y j) R) :
    x - y i ∉ tsupport (a t) := by
  intro hmem
  have h1 := (h.cut.test t ht.2).support hmem
  have hR := h.R_pos
  refine Set.disjoint_left.1 (h.disj hij) (?_ : x ∈ _) ?_
  · rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball_zero_iff] at h1
    linarith
  · rw [mem_closedBall]
    rw [mem_ball] at hx
    linarith

theorem scaled_ball_subset (h : scaled_IsSum P C R κ B D y vel a u w v) (j : Fin N) :
    ball (y j) R ⊆ D :=
  (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [h.R_pos]))).trans
    (h.balls j)

/-- Lower bound for the gradient near a center. -/
theorem scaled_le_grad (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (j : Fin N) {s : Set E} (hs : MeasurableSet s)
    (hsB : s ⊆ ball (y j) R) :
    eLpNorm (fun x => grad (a t) (x - y j)) 2 (volume.restrict s)
      ≤ eLpNorm (grad (u t)) 2 (volume.restrict s)
        + ENNReal.ofReal (B * (1 - t) ^ (κ - 1 / 4)) := by
  have h1 : (fun x => grad (a t) (x - y j)) =ᵐ[volume.restrict s] grad (u t) - ⇑(v t) := by
    filter_upwards [h.scaled_grad_ae ht hs (hsB.trans (h.scaled_ball_subset j)),
      ae_restrict_mem hs] with x hx hxs
    rw [Pi.sub_apply, hx, Finset.sum_eq_single j, add_sub_cancel_right]
    · exact fun i _ hij => scaled_grad_eq_zero (h.scaled_other_zero ht hij (hsB hxs))
    · simp
  rw [eLpNorm_congr_ae h1]
  exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl (h.scaled_v_le ht s))

/-- Lower bound for the velocity near a center. -/
theorem scaled_le_vel (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (j : Fin N) {s : Set E} (hs : MeasurableSet s)
    (hsB : s ⊆ ball (y j) R) :
    eLpNorm (fun x => a t (x - y j)) 6 (volume.restrict s)
      ≤ eLpNorm (u t) 6 (volume.restrict s)
        + ENNReal.ofReal (‖vel‖ * B * (1 - t) ^ (κ - 1 / 4)) := by
  have h1 : (fun x => a t (x - y j)) =ᵐ[volume.restrict s] u t - ⇑(vel (v t)) := by
    filter_upwards [h.scaled_vel_ae ht hs (hsB.trans (h.scaled_ball_subset j)),
      ae_restrict_mem hs] with x hx hxs
    rw [Pi.sub_apply, hx, Finset.sum_eq_single j, add_sub_cancel_right]
    · exact fun i _ hij => image_eq_zero_of_notMem_tsupport (h.scaled_other_zero ht hij (hsB hxs))
    · simp
  rw [eLpNorm_congr_ae h1]
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add le_rfl (h.scaled_vel_v_le ht s))

end scaled_IsSum

end NoSlip
