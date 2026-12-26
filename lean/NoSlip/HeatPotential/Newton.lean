-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential.HeatEq

/-!
# The time integral of the heat flow

`heatPot_newton g t x = ∫_{s > 0} (heat flow of g at time t + s)(x) ds` is `(-Δ)⁻¹ e^{tΔ} g`. It is
smooth in space, with all space derivatives jointly continuous for `t ≥ 0`, its Laplacian and
its time derivative are minus the heat flow of `g`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The inverse of minus the Laplacian applied to the heat flow. -/
def heatPot_newton {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (t : ℝ)
    (x : E) : F := ∫ s in Ioi (0 : ℝ), heatPot_flow (t + s) g x

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The space of continuous linear maps into a complete space is complete. -/
theorem heatPot_completeSpace_clm [CompleteSpace F] : CompleteSpace (E →L[ℝ] F) :=
  ContinuousLinearMap.instCompleteSpace

theorem heatPot_weight_integrable (K : ℝ) :
    IntegrableOn (fun s : ℝ => K * (s + 1) ^ (-(3 / 2) : ℝ)) (Ioi 0) :=
  (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)).const_mul K

theorem heatPot_flow_shift_bound {g : E → F} (hg : heatPot_Test g) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t, 0 ≤ t → ∀ s, 0 < s → ∀ x, ‖heatPot_flow (t + s) g x‖ ≤ K * (s + 1) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := heatPot_flow_decay hg
  refine ⟨K, hK0, fun t ht s hs x => (hK (t + s) (by positivity) x).trans ?_⟩
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

theorem heatPot_shift_continuous {g : E → F} (hg : heatPot_Test g) (t : ℝ) (x : E) :
    Continuous (fun s => heatPot_flow (t + s) g x) :=
  (heatPot_flow_continuous_time hg x).comp (by fun_prop)

theorem heatPot_shift_integrable {g : E → F} (hg : heatPot_Test g) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    IntegrableOn (fun s => heatPot_flow (t + s) g x) (Ioi 0) := by
  obtain ⟨K, -, hK⟩ := heatPot_flow_shift_bound hg
  refine (heatPot_weight_integrable K).mono'
    (heatPot_shift_continuous hg t x).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => hK t ht s hs x

theorem heatPot_newton_continuousOn {g : E → F} (hg : heatPot_Test g) :
    ContinuousOn (fun z : ℝ × E => heatPot_newton g z.1 z.2) (Ici 0 ×ˢ univ) := by
  obtain ⟨K, -, hK⟩ := heatPot_flow_shift_bound hg
  refine continuousOn_of_dominated (bound := fun s : ℝ => K * (s + 1) ^ (-(3 / 2) : ℝ))
    (fun z _ => (heatPot_shift_continuous hg z.1 z.2).aestronglyMeasurable) (fun z hz => ?_)
    (heatPot_weight_integrable K) (Eventually.of_forall fun s => ?_)
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => hK z.1 hz.1 s hs z.2
  · exact ((heatPot_flow_continuous hg).comp
      (by fun_prop : Continuous fun z : ℝ × E => (z.1 + s, z.2))).continuousOn

theorem heatPot_newton_hasFDerivAt {g : E → F} (hg : heatPot_Test g) {t : ℝ} (ht : 0 ≤ t)
    (x : E) : HasFDerivAt (heatPot_newton g t) (heatPot_newton (fderiv ℝ g) t x) x := by
  obtain ⟨K, -, hK⟩ := heatPot_flow_shift_bound hg.fderiv
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F := fun x s => heatPot_flow (t + s) g x)
    (F' := fun x s => heatPot_flow (t + s) (fderiv ℝ g) x)
    (bound := fun s : ℝ => K * (s + 1) ^ (-(3 / 2) : ℝ)) univ_mem
    (Eventually.of_forall fun y => (heatPot_shift_continuous hg t y).aestronglyMeasurable)
    (heatPot_shift_integrable hg ht x)
    (heatPot_shift_continuous hg.fderiv t x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs y _ => hK t ht s hs y)
    (heatPot_weight_integrable K)
    (Eventually.of_forall fun s y _ => heatPot_flow_hasFDerivAt hg (t + s) y)

theorem heatPot_newton_fderiv {g : E → F} (hg : heatPot_Test g) {t : ℝ} (ht : 0 ≤ t) :
    fderiv ℝ (heatPot_newton g t) = heatPot_newton (fderiv ℝ g) t :=
  funext fun x => (heatPot_newton_hasFDerivAt hg ht x).fderiv

theorem heatPot_newton_contDiff_nat (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (_ : heatPot_Test g) {t : ℝ} (_ : 0 ≤ t),
    ContDiff ℝ n (heatPot_newton g t) := by
  induction n with
  | zero =>
    intro F _ _ g hg t ht
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (heatPot_newton_hasFDerivAt hg ht x).continuousAt)
  | succ n ih =>
    intro F _ _ g hg t ht
    exact_mod_cast contDiff_succ_iff_hasFDerivAt.2
      ⟨_, ih hg.fderiv ht, heatPot_newton_hasFDerivAt hg ht⟩

theorem heatPot_newton_contDiff {g : E → F} (hg : heatPot_Test g) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (heatPot_newton g t) :=
  contDiff_infty.2 fun n => heatPot_newton_contDiff_nat n hg ht

/-- All space derivatives are jointly continuous, time zero included. -/
theorem heatPot_newton_joint (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (_ : heatPot_Test g),
    ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ n (heatPot_newton g z.1) z.2)
      (Ici 0 ×ˢ univ) := by
  induction n with
  | zero =>
    intro F _ _ g hg
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (LinearIsometryEquiv.continuous _).comp_continuousOn (heatPot_newton_continuousOn hg)
  | succ n ih =>
    intro F _ _ g hg
    refine ((LinearIsometryEquiv.continuous
      (continuousMultilinearCurryRightEquiv' ℝ n E F).symm).comp_continuousOn
        (ih hg.fderiv)).congr fun z hz => ?_
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, Function.comp_apply,
      ← heatPot_newton_fderiv hg hz.1]

theorem heatPot_newton_clm [CompleteSpace F] [CompleteSpace F'] {g : E → F} (hg : heatPot_Test g)
    (L : F →L[ℝ] F') {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatPot_newton (fun y => L (g y)) t x = L (heatPot_newton g t x) := by
  unfold heatPot_newton
  rw [← L.integral_comp_comm (heatPot_shift_integrable hg ht x)]
  simp only [heatPot_flow_clm hg]

theorem heatPot_newton_add {g h : E → F} (hg : heatPot_Test g) (hh : heatPot_Test h)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatPot_newton (fun y => g y + h y) t x = heatPot_newton g t x + heatPot_newton h t x := by
  unfold heatPot_newton
  rw [← integral_add (heatPot_shift_integrable hg ht x) (heatPot_shift_integrable hh ht x)]
  simp only [heatPot_flow_add hg hh]

/-- Partial derivatives fall on the field. -/
theorem heatPot_newton_pderiv [CompleteSpace F] {g : E → F} (hg : heatPot_Test g) {t : ℝ}
    (ht : 0 ≤ t) (x v : E) :
    fderiv ℝ (heatPot_newton g t) x v = heatPot_newton (fun y => fderiv ℝ g y v) t x := by
  rw [heatPot_newton_fderiv hg ht]
  exact (heatPot_newton_clm hg.fderiv (ContinuousLinearMap.apply ℝ F v) ht x).symm

theorem heatPot_newton_sum {ι : Type*} [CompleteSpace F] {s : Finset ι} {h : ι → E → F}
    (hh : ∀ i ∈ s, heatPot_Test (h i)) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatPot_newton (fun y => ∑ i ∈ s, h i y) t x = ∑ i ∈ s, heatPot_newton (h i) t x := by
  unfold heatPot_newton
  rw [← integral_finsetSum _ fun i hi => heatPot_shift_integrable (hh i hi) ht x]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [heatPot_flow, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => heatPot_flow_integrable (hh i hi) _ x

theorem heatPot_newton_lap [CompleteSpace F] {g : E → F} (hg : heatPot_Test g) {t : ℝ}
    (ht : 0 ≤ t) (x : E) :
    heatPot_lap (heatPot_newton g t) x = heatPot_newton (heatPot_lap g) t x := by
  unfold heatPot_lap
  rw [heatPot_newton_sum (fun i _ => (hg.pderiv (ee i)).pderiv (ee i)) ht x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => fderiv ℝ (heatPot_newton g t) y (ee i)) =
    heatPot_newton (fun y => fderiv ℝ g y (ee i)) t from
      funext fun y => heatPot_newton_pderiv hg ht y (ee i)]
  exact heatPot_newton_pderiv (hg.pderiv (ee i)) ht x (ee i)

/-- The time integral of the flow of the Laplacian. -/
theorem heatPot_newton_of_lap [CompleteSpace F] {g : E → F} (hg : heatPot_Test g) {t : ℝ}
    (ht : 0 ≤ t) (x : E) : heatPot_newton (heatPot_lap g) t x = -heatPot_flow t g x := by
  obtain ⟨K, -, hK⟩ := heatPot_flow_shift_bound hg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun s => heatPot_flow (t + s) g x)
    (f' := fun s => heatPot_flow (t + s) (heatPot_lap g) x)
    (heatPot_shift_continuous hg t x).continuousWithinAt
    (fun s hs => (heatPot_flow_heat_eq hg (add_pos_of_nonneg_of_pos ht hs) x).comp_const_add t s)
    (heatPot_shift_integrable hg.lap ht x) ?_
  · simpa [heatPot_newton] using h
  · refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun s hs => hK t ht s hs x) ?_
    have h1 : Tendsto (fun s : ℝ => (s + 1) ^ (-(3 / 2) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    simpa using h1.const_mul K

theorem heatPot_newton_eq_shift (g : E → F) (t : ℝ) (x : E) :
    heatPot_newton g t x = ∫ s in Ioi t, heatPot_flow s g x := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_preimage_emb
    (measurableEmbedding_addLeft t) (fun s => heatPot_flow s g x) (Ioi t)
  simpa [heatPot_newton] using h

/-- The time derivative is minus the heat flow, one-sided at time zero. -/
theorem heatPot_newton_hasDerivWithinAt [CompleteSpace F] {g : E → F} (hg : heatPot_Test g)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasDerivWithinAt (fun s => heatPot_newton g s x) (-heatPot_flow t g x) (Ici 0) t := by
  have hc := heatPot_flow_continuous_time hg x
  have h1 := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub
    (heatPot_newton g 0 x)).hasDerivWithinAt (s := Ici 0)
  have hint : ∀ r, 0 ≤ r → IntegrableOn (fun s => heatPot_flow s g x) (Ioi r) := by
    intro r hr
    have h0 : IntegrableOn (fun s => heatPot_flow s g x) (Ioi 0) := by
      simpa using heatPot_shift_integrable hg le_rfl x
    exact h0.mono_set (Ioi_subset_Ioi hr)
  have h2 : ∀ r ∈ Ici (0 : ℝ), heatPot_newton g r x =
      heatPot_newton g 0 x - ∫ s in (0 : ℝ)..r, heatPot_flow s g x := by
    intro r hr
    rw [heatPot_newton_eq_shift, heatPot_newton_eq_shift,
      ← intervalIntegral.integral_interval_add_Ioi (hint 0 le_rfl) (hint r hr)]
    abel
  exact h1.congr h2 (h2 t ht)

end NoSlip
