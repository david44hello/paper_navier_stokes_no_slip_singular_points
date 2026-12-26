-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Scaled.Rates
public import NoSlip.Interior
public import NoSlip.Wall

/-!
# Points that are not singular

Interior points other than the centers, and points of the wall.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- A supremum bound gives a bound of the norm on a ball. -/
theorem scaled_eLpNorm_ball {F : Type*} [NormedAddCommGroup F] {f : E → F} (hf : Continuous f)
    {z : E} {r K : ℝ} (h : ∀ x ∈ ball z r, ‖f x‖ ≤ K) (q : ℝ≥0∞) :
    eLpNorm f q (volume.restrict (ball z r))
      ≤ ENNReal.ofReal ((volume (ball z r) ^ q.toReal⁻¹).toReal * K) := by
  refine (eLpNorm_le_of_ae_bound (C := K) hf.aestronglyMeasurable ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using h x hx
  · rw [Measure.restrict_apply_univ, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)]

namespace scaled_IsSum

variable {N : ℕ} {P : Profile} {C R κ B : ℝ} {D : Set E} {y : Fin N → E}
  {vel : L2G →L[ℝ] L6} {a u : ℝ → E → E} {w v : ℝ → L2G}

/-- An interior point that is not a center is not singular. -/
theorem scaled_interior (h : scaled_IsSum P C R κ B D y vel a u w v) {u₀ : E → E}
    {p : ℝ → E → ℝ} (hsol : IsNoSlipSolution 1 1 D u₀ u p) {A₀ : ℝ}
    (henergy : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in D, ‖u t x‖ₑ ^ 2 ≤ ENNReal.ofReal A₀) {z : E}
    (hz : z ∈ D) (hne : z ∉ range y) : ¬ IsSingularAt D 1 u z := by
  have hB := h.B_nonneg
  have hC := h.C_pos
  have hopen : IsOpen (D \ range y) := h.isOpen.sdiff (finite_range y).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z ⟨hz, hne⟩
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrD : ball z r ⊆ D := fun x hx => (hball (ball_subset_ball (by linarith) hx)).1
  have hdist (j : Fin N) (x : E) (hx : x ∈ ball z r) : r ≤ ‖x - y j‖ := by
    have h1 : ε ≤ dist (y j) z := by
      by_contra hlt
      exact (hball (mem_ball.2 (not_le.1 hlt))).2 (mem_range_self j)
    have h2 := dist_triangle (y j) x z
    rw [mem_ball] at hx
    rw [← dist_eq_norm, dist_comm]
    linarith
  set K₆ : ℝ := (volume (ball z r) ^ (6 : ℝ≥0∞).toReal⁻¹).toReal * (C * r⁻¹) with hK₆
  set K₂ : ℝ := (volume (ball z r) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal * (C * r⁻¹ ^ 2) with hK₂
  have hK₆0 : 0 ≤ K₆ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hbd (t : ℝ) (ht : t < 1) (j : Fin N) (x : E) (hx : x ∈ ball z r) :
      ‖a t (x - y j)‖ ≤ C * r⁻¹ ∧ ‖grad (a t) (x - y j)‖ ≤ C * r⁻¹ ^ 2 := by
    have h1 := hdist j x hx
    have h2 : x - y j ≠ 0 := norm_pos_iff.1 (hr0.trans_le h1)
    obtain ⟨h3, h4⟩ := h.cut.bound t ht _ h2
    constructor
    · exact h3.trans (by gcongr)
    · exact h4.trans (by gcongr)
  set A : ℝ := max A₀ (max (N * K₆ + ‖vel‖ * B) (N * K₂ + B)) with hA
  have hsumle {X : Fin N → ℝ≥0∞} {k b t : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (hkb : N * k + b ≤ A)
      (ht : t ∈ Ioo (0 : ℝ) 1) (hX : ∀ j, X j ≤ ENNReal.ofReal k) :
      ∑ j, X j + ENNReal.ofReal (b * (1 - t) ^ (κ - 1 / 4))
        ≤ ENNReal.ofReal (A * (1 - t) ^ (-(1 / 4 - κ))) := by
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hone : 1 ≤ (1 - t) ^ (κ - 1 / 4) :=
      scaled_one_le_rpow ht' (by linarith [h.κ_lt])
    refine (add_le_add (Finset.sum_le_sum fun j _ => hX j) le_rfl).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ← ENNReal.ofReal_add (by positivity) (by positivity), neg_sub]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N * k : ℝ) ≤ N * k * (1 - t) ^ (κ - 1 / 4) :=
      le_mul_of_one_le_right (by positivity) hone
    have h2 := mul_le_mul_of_nonneg_right hkb (zero_le_one.trans hone)
    linarith
  have hIoo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hcl : Ioo (0 : ℝ) 1 ×ˢ ball z r ⊆ Ioo (0 : ℝ) 1 ×ˢ closure D :=
    prod_mono le_rfl (hrD.trans subset_closure)
  obtain ⟨ρ, M, hρ, hρ1, hM⟩ := interior_bounded (u := u) (p := p) (y := z) (C := A)
    (β := 1 / 4 - κ) hr0 (by linarith [h.κ_lt]) (by linarith [h.κ_pos])
    (hsol.smooth_u.mono hcl) (hsol.smooth_p.mono hcl)
    (fun t ht x hx => by simpa using hsol.momentum t ht x (hrD hx))
    (fun t ht x hx => hsol.div_free t ht x (hrD hx))
    (fun t ht => (lintegral_mono_set hrD).trans ((henergy t ht).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    (fun t ht => by
      refine scaled_lintegral_six_le.trans
        ((h.scaled_vel_le (hIoo ht) measurableSet_ball hrD).trans ?_)
      refine hsumle hK₆0 (by positivity) ((le_max_left _ _).trans (le_max_right _ _)) ht
        fun j => ?_
      exact scaled_eLpNorm_ball ((h.cut.test t ht.2).smooth.continuous.comp
        (continuous_id.sub continuous_const)) (fun x hx => (hbd t ht.2 j x hx).1) _)
    (fun t ht => by
      refine scaled_lintegral_two_le.trans
        ((h.scaled_grad_le (hIoo ht) measurableSet_ball hrD).trans ?_)
      refine hsumle hK₂0 hB ((le_max_right _ _).trans (le_max_right _ _)) ht fun j => ?_
      exact scaled_eLpNorm_ball ((h.scaled_grad_cont ht.2).comp
        (continuous_id.sub continuous_const)) (fun x hx => (hbd t ht.2 j x hx).2) _)
  intro hsing
  exact hsing ρ hρ (by simpa using hρ1) ⟨M, fun t ht x hx => hM t ht x hx.2⟩

/-- A point of the wall is not singular. -/
theorem scaled_wall (h : scaled_IsSum P C R κ B D y vel a u w v) (hSol : Solonnikov_1_1)
    (hSSS : SereginShilkinSolonnikov_1_2)
    (hD : IsSmoothBoundedDomain D) {u₀ : E → E} {p : ℝ → E → ℝ}
    (hsol : IsNoSlipSolution 1 1 D u₀ u p) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (grad (u t)) 2 (volume.restrict D)
      ≤ ENNReal.ofReal (A * (1 - t) ^ (-(1 / 4) : ℝ))) {z : E} (hz : z ∈ frontier D) :
    ¬ IsSingularAt D 1 u z := by
  have hB := h.B_nonneg
  have hR := h.R_pos
  have hIoo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hzD : z ∉ D := by
    rw [h.isOpen.frontier_eq] at hz; exact hz.2
  set A' : ℝ := A ^ 2 + (‖vel‖ * A) ^ 6 + B ^ 2 with hA'
  have hpow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) (n : ℕ) :
      ((1 - t) ^ s) ^ n = (1 - t) ^ (s * n) := by
    rw [Real.rpow_mul (by linarith [ht.2]), Real.rpow_natCast]
  obtain ⟨r, M, hr, hr1, hM⟩ := wall_bounded hSol hSSS hD hsol (C := A') h.κ_pos h.κ_lt hR
    (fun t ht => by
      have hd : 0 < 1 - t := by linarith [ht.2]
      have h1 := scaled_lintegral_sq_le (by positivity) (hA t (hIoo ht))
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_pow, hpow ht]
      norm_num
      gcongr
      rw [hA']
      have : 0 ≤ (‖vel‖ * A) ^ 6 := by positivity
      nlinarith [sq_nonneg B])
    (fun t ht => by
      have hd : 0 < 1 - t := by linarith [ht.2]
      have h2 : eLpNorm (u t) 6 (volume.restrict D)
          ≤ ENNReal.ofReal (‖vel‖ * A * (1 - t) ^ (-(1 / 4) : ℝ)) := by
        have h3 := hA t (hIoo ht)
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict h.isOpen.measurableSet.nullMeasurableSet,
          ← eLpNorm_congr_ae (h.path_grad t (hIoo ht)), ← Lp.eNorm_def, ← ofReal_norm,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict h.isOpen.measurableSet.nullMeasurableSet,
          ← eLpNorm_congr_ae (h.path_vel t (hIoo ht)), ← Lp.eNorm_def, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((vel.le_opNorm _).trans ?_)
        rw [mul_assoc]
        gcongr
      have h1 := scaled_lintegral_pow_six_le (by positivity) h2
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_pow, hpow ht]
      norm_num
      gcongr
      rw [hA']
      nlinarith [sq_nonneg B, sq_nonneg A])
    hz
    (fun t ht => by
      have hd : 0 < 1 - t := by linarith [ht.2]
      have hsm : MeasurableSet (D ∩ ball z R) := h.isOpen.measurableSet.inter measurableSet_ball
      have h2 := h.scaled_grad_le (hIoo ht) hsm inter_subset_left
      have h3 (j : Fin N) :
          eLpNorm (fun x => grad (a t) (x - y j)) 2 (volume.restrict (D ∩ ball z R)) = 0 := by
        have h4 : (fun x => grad (a t) (x - y j)) =ᵐ[volume.restrict (D ∩ ball z R)] 0 := by
          filter_upwards [ae_restrict_mem hsm] with x hx
          refine scaled_grad_eq_zero fun hmem => hzD (h.balls j ?_)
          have h5 := (h.cut.test t ht.2).support hmem
          rw [mem_ball_zero_iff, ← dist_eq_norm] at h5
          have h6 := hx.2
          rw [mem_ball, dist_comm] at h6
          have h7 := dist_triangle z x (y j)
          rw [mem_closedBall]
          linarith
        rw [eLpNorm_congr_ae h4, eLpNorm_zero]
      simp only [h3, Finset.sum_const_zero, zero_add] at h2
      have h1 := scaled_lintegral_sq_le (by positivity) h2
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_pow, hpow ht]
      have h8 : (κ - 1 / 4) * ((2 : ℕ) : ℝ) = -(1 / 2) + 2 * κ := by push_cast; ring
      rw [h8]
      gcongr
      rw [hA']
      have : 0 ≤ (‖vel‖ * A) ^ 6 := by positivity
      nlinarith [sq_nonneg A])
  intro hsing
  exact hsing r hr (by simpa using hr1) ⟨M, hM⟩

end scaled_IsSum

end NoSlip
