-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pulse.Compare

/-!
# Preparations for the localized response

The bound of the integral of a field by its `L^(3/2)` norm, linearity and continuity in time of
the localized field, and the elementary inequalities between powers of the radius.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Hölder's inequality on the ball of radius `R`. -/
theorem pulse_holder : ∃ c : ℝ, 0 < c ∧ ∀ (y : E) (R : ℝ) (φ : pulse_F y R), 0 < R →
    ∫ z, ‖φ.1 z‖ ≤ c * R * ‖pulse_toLp y R φ‖ := by
  set v : ℝ := (volume (ball (0 : E) 1)).toReal ^ (1 / 3 : ℝ)
  have hv : 0 ≤ v := by positivity
  refine ⟨v + 1, by positivity, fun y R φ hR => ?_⟩
  have hm : AEStronglyMeasurable φ.1 (volume : Measure E) := φ.2.1.continuous.aestronglyMeasurable
  have hs : Function.support φ.1 ⊆ ball y R := (subset_tsupport _).trans φ.2.2.2
  have h13 : (1 : ℝ≥0∞) ≤ 3 / 2 := Fact.out
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball y R)) h13
    hm.restrict
  rw [eLpNorm_restrict_eq_of_support_subset hm hs, eLpNorm_restrict_eq_of_support_subset hm hs,
    Measure.restrict_apply_univ] at h1
  have h2 : ∫ z, ‖φ.1 z‖ = (eLpNorm φ.1 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm, integral_norm_eq_lintegral_eNorm hm]
  have h3 : ‖pulse_toLp y R φ‖ = (eLpNorm φ.1 (3 / 2) volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (pulse_toLp_coe y R φ)]
  have h4 : volume (ball y R) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (3 / 2 : ℝ≥0∞).toReal)
      = ENNReal.ofReal (R * v) := by
    have h5 : volume (ball (0 : E) 1) = ENNReal.ofReal (volume (ball (0 : E) 1)).toReal :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [Measure.addHaar_ball volume y hR.le, h5, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num [v]
  rw [h4] at h1
  have hfin : eLpNorm φ.1 (3 / 2) volume ≠ ⊤ := (pulse_F_memLp φ.2 (3 / 2)).eLpNorm_ne_top
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin (by simp)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← h2, ← h3] at h6
  refine h6.trans ?_
  have : 0 ≤ ‖pulse_toLp y R φ‖ * R := by positivity
  linarith

/-- Powers of the radius for the source. -/
theorem pulse_pow_source {R t : ℝ} (hR : 1 ≤ R) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (R ^ (-(7 / 2) : ℝ) + t ^ (-(1 / 2) : ℝ) * R ^ (-(3 / 2) : ℝ)) * R
      ≤ 2 * (R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have h1 : R ^ (-(7 / 2) : ℝ) * R = R ^ (-(5 / 2) : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]; norm_num
  have h2 : R ^ (-(3 / 2) : ℝ) * R = R ^ (-(1 / 2) : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]; norm_num
  have h3 : R ^ (-(5 / 2) : ℝ) ≤ R ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have h4 : 1 ≤ t ^ (-(1 / 2) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
  have h5 : 0 ≤ R ^ (-(1 / 2) : ℝ) := by positivity
  calc _ = R ^ (-(7 / 2) : ℝ) * R + t ^ (-(1 / 2) : ℝ) * (R ^ (-(3 / 2) : ℝ) * R) := by ring
    _ = R ^ (-(5 / 2) : ℝ) + t ^ (-(1 / 2) : ℝ) * R ^ (-(1 / 2) : ℝ) := by rw [h1, h2]
    _ ≤ R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) + t ^ (-(1 / 2) : ℝ) * R ^ (-(1 / 2) : ℝ) := by
      gcongr
      exact h3.trans (le_mul_of_one_le_right h5 h4)
    _ = _ := by ring

/-- Powers of the radius for the data. -/
theorem pulse_pow_data {R : ℝ} (hR : 1 ≤ R) :
    R ^ (-(7 / 2) : ℝ) + R ^ (-(5 / 2) : ℝ) ≤ 2 * R ^ (-(5 / 2) : ℝ) := by
  have : R ^ (-(7 / 2) : ℝ) ≤ R ^ (-(5 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  linarith

/-- Negative powers of a large radius are small. -/
theorem pulse_pow_small {a b M c : ℝ} (ha : 0 < a) (hb : 0 < b) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ, R ≤ ρ ∧ c * (ρ ^ (-a) + M * ρ ^ (-b)) ≤ ε := by
  have h : Tendsto (fun ρ : ℝ => c * (ρ ^ (-a) + M * ρ ^ (-b))) atTop (𝓝 (c * (0 + M * 0))) :=
    ((tendsto_rpow_neg_atTop ha).add ((tendsto_rpow_neg_atTop hb).const_mul M)).const_mul c
  simp only [mul_zero, add_zero] at h
  obtain ⟨ρ, h1, h2⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop R)).exists
  exact ⟨ρ, h2, h1.le⟩

/-- The element of the energy space with the gradient of `φ`, or zero if there is none. -/
def pulse_cls (D : Set E) (φ : E → E) : Xs D :=
  open scoped Classical in
  if h : ∃ g : Xs D, ⇑(g : L2G) =ᵐ[volume] grad φ then h.choose else 0

theorem pulse_cls_coe {D : Set E} {φ : E → E} (h : IsTestField D φ) :
    ⇑(pulse_cls D φ : L2G) =ᵐ[volume] grad φ := by
  have h' := pulse_exists_Xs h
  rw [pulse_cls, dite_eq_left h']
  exact h'.choose_spec

theorem pulse_grad_linear {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (c : ℝ)
    (x : E) : grad (fun y => c • u y + v y) x = c • grad u x + grad v x := by
  have h1 := (hu.differentiable (by simp) x).hasFDerivAt
  have h2 := (hv.differentiable (by simp) x).hasFDerivAt
  simp only [pulse_grad_eq]
  rw [((h1.fun_const_smul c).fun_add h2).fderiv, map_add, map_smul]

theorem pulse_V_linear {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (c : ℝ) (y : E)
    (ρ : ℝ) : pulse_V (c • u + v) y ρ = fun x => c • pulse_V u y ρ x + pulse_V v y ρ x := by
  have h1 := pulse_contDiff_smul (pulse_chi_smooth y ρ) hu
  have h2 := pulse_contDiff_smul (pulse_chi_smooth y ρ) hv
  funext x
  simp only [pulse_V]
  rw [← pulse_curl_smul h1, ← pulse_curl_add (pulse_contDiff_smul contDiff_const h1) h2]
  congr 1
  funext z
  simp only [Pi.add_apply, Pi.smul_apply]
  module

/-- The class of the localized field is linear in the potential. -/
theorem pulse_cls_linear {D : Set E} {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (c : ℝ) {y : E} {ρ : ℝ} (hρ : 0 < ρ) (hD : closedBall y (3 * ρ) ⊆ D) :
    pulse_cls D (pulse_V (c • u + v) y ρ)
      = c • pulse_cls D (pulse_V u y ρ) + pulse_cls D (pulse_V v y ρ) := by
  have h1 := pulse_cls_coe (pulse_V_test hu hρ hD)
  have h2 := pulse_cls_coe (pulse_V_test hv hρ hD)
  have huv : ContDiff ℝ ∞ (c • u + v) := (pulse_contDiff_smul contDiff_const hu).add hv
  have h3 : ⇑(pulse_cls D (pulse_V (c • u + v) y ρ) : L2G) =ᵐ[volume] grad (pulse_V (c • u + v) y ρ) :=
    pulse_cls_coe (pulse_V_test huv hρ hD)
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add, Submodule.coe_smul]
  filter_upwards [h1, h2, h3, Lp.coeFn_add (c • (pulse_cls D (pulse_V u y ρ) : L2G))
    (pulse_cls D (pulse_V v y ρ) : L2G), Lp.coeFn_smul c (pulse_cls D (pulse_V u y ρ) : L2G)]
    with x e1 e2 e3 e4 e5
  rw [e3, e4, Pi.add_apply, e5, Pi.smul_apply, e1, e2, pulse_V_linear hu hv,
    pulse_grad_linear (pulse_V_smooth hu y ρ) (pulse_V_smooth hv y ρ)]

/-- The localized field is continuous in time in the energy space. -/
theorem pulse_cls_cont {C : ℝ} {f : E → E} {A : ℝ → E → E} (hA : IsHeatPotential C f A)
    {D : Set E} {y : E} {ρ : ℝ} (hρ : 0 < ρ) (hD : closedBall y (3 * ρ) ⊆ D) :
    ContinuousOn (fun t => pulse_cls D (pulse_V (A t) y ρ)) (Icc 0 1) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine pulse_class_cont (F := fun s => grad (pulse_V (pulse_B A s) y ρ))
    (pulse_JC_cont (pulse_JC_grad (pulse_V_JC hA y ρ 1))) (isCompact_closedBall y (5 / 2 * ρ))
    (fun s x hx => image_eq_zero_of_notMem_tsupport
      fun h => hx (pulse_V_support _ hρ (pulse_grad_support _ h))) fun s hs => ?_
  have := pulse_cls_coe (pulse_V_test (pulse_B_smooth hA s) hρ hD)
  simp only [pulse_B_eq A hs.1] at this ⊢
  exact this

/-- The localized field and its gradient vanish off the ball of radius `3ρ`. -/
theorem pulse_cls_off {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {D : Set E} {u : E → E}
    (hu : ContDiff ℝ ∞ u) {y : E} {ρ : ℝ} (hρ : 0 < ρ) (hD : closedBall y (3 * ρ) ⊆ D) :
    VanishesOff (ball y (3 * ρ)) (pulse_cls D (pulse_V u y ρ) : L2G) ∧
      VanishesOff (ball y (3 * ρ)) (vel (pulse_cls D (pulse_V u y ρ))) := by
  have ht := pulse_V_test hu hρ hD
  have h1 := pulse_cls_coe ht
  have hsub : closedBall y (5 / 2 * ρ) ⊆ ball y (3 * ρ) := closedBall_subset_ball (by linarith)
  constructor
  · filter_upwards [h1] with x hx hxB
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport
      fun h => hxB (hsub (pulse_V_support _ hρ (pulse_grad_support _ h)))
  · filter_upwards [hvel.1 _ (pulse_test_univ ht) _ h1] with x hx hxB
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxB (hsub (pulse_V_support _ hρ h))

/-- A map that respects `c • φ + ψ` is linear. -/
theorem pulse_linear_of {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (T : X → Y) (h : ∀ (c : ℝ) (φ ψ : X), T (c • φ + ψ) = c • T φ + T ψ) :
    ∃ L : X →ₗ[ℝ] Y, ∀ φ, L φ = T φ := by
  have h0 : T 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨{ toFun := T, map_add' := fun φ ψ => by simpa using h 1 φ ψ, map_smul' := fun c φ => ?_ },
    fun _ => rfl⟩
  simpa [h0] using h c φ 0

/-- Continuity in time passes from smooth fields to all classes that vanish off the ball. -/
theorem pulse_cont_extend {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {y : E} {R : ℝ}
    (hR : 0 < R) {V : ℝ → L32 →L[ℝ] X} {m : ℝ → ℝ} (hm : ∀ t ∈ Ioc (0 : ℝ) 1, ‖V t‖ ≤ m t)
    (hmono : ∀ s t, 0 < s → s ≤ t → m t ≤ m s)
    (hc : ∀ φ, ContinuousOn (fun t => V t (pulse_toLp y R φ)) (Ioc 0 1)) {f : L32}
    (hf : VanishesOff (ball y R) f) : ContinuousOn (fun t => V t f) (Ioc 0 1) := by
  intro t₀ ht₀
  refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt ht₀ fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  have hm0 : 0 ≤ m (t₀ / 2) :=
    ((norm_nonneg _).trans (hm t₀ ht₀)).trans (hmono _ _ (half_pos ht₀.1) (by linarith [ht₀.1]))
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.1 (pulse_dense hR hf)
    (ε / (m (t₀ / 2) + 1)) (by positivity)
  refine ⟨Ioc 0 1 ∩ Ioi (t₀ / 2), inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [ht₀.1]))),
    fun t => V t (pulse_toLp y R φ), hc φ t₀ ht₀, fun t ht => hεU ?_⟩
  rw [dist_eq_norm] at hφ ⊢
  rw [← map_sub]
  have h1 : ‖V t‖ ≤ m (t₀ / 2) := (hm t ht.1).trans (hmono _ _ (half_pos ht₀.1) (le_of_lt ht.2))
  calc _ ≤ ‖V t‖ * ‖f - pulse_toLp y R φ‖ := (V t).le_opNorm _
    _ ≤ m (t₀ / 2) * ‖f - pulse_toLp y R φ‖ := by gcongr
    _ ≤ (m (t₀ / 2) + 1) * ‖f - pulse_toLp y R φ‖ := by gcongr; linarith
    _ < (m (t₀ / 2) + 1) * (ε / (m (t₀ / 2) + 1)) := by gcongr
    _ = ε := by field_simp

end NoSlip
