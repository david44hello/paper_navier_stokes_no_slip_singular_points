-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Weak.Pairing

/-!
# The time derivative of the pairing with a test field

Differentiation under the integral for a field that is smooth in time and space inside.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The time derivative of a smooth function of time and space at an inner point. -/
theorem weak_hasDerivAt_time {Ω : Set E} (hΩ : IsOpen Ω) {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 1 ×ˢ Ω)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {x : E} (hx : x ∈ Ω) :
    HasDerivAt (fun s => u s x) (fderiv ℝ (fun z : ℝ × E => u z.1 z.2) (t, x) (1, 0)) t := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × E => u z.1 z.2) (t, x) :=
    (hu.contDiffAt ((isOpen_Ioo.prod hΩ).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hd.hasFDerivAt.comp_hasDerivAt t h1

/-- Differentiation under the integral of the pairing with a test field. -/
theorem weak_hasDerivAt_pairing {Ω : Set E} (hΩ : IsOpen Ω) {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 1 ×ˢ Ω)) {φ : E → E}
    (hφ : IsTestField Ω φ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ x, inner ℝ (u s x) (φ x))
      (∫ x, inner ℝ (deriv (fun s => u s x) t) (φ x)) t := by
  have h0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ω) := isOpen_Ioo.prod hΩ
  set D : ℝ × E → E := fun z => fderiv ℝ (fun z : ℝ × E => u z.1 z.2) z (1, 0) with hD
  have hDs : ContDiffOn ℝ ∞ D (Ioo 0 1 ×ˢ Ω) :=
    (hu.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hslice : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ f : ℝ × E → E, ContDiffOn ℝ ∞ f (Ioo 0 1 ×ˢ Ω) →
      ContDiff ℝ ∞ (fun x => inner ℝ (f (s, x)) (φ x)) := by
    intro s hs f hf
    refine weak_contDiff_of_off hΩ (isClosed_tsupport φ) hφ.support ?_ fun x hx => by
      simp [h0 x hx]
    exact (hf.comp (contDiff_prodMk_right s).contDiffOn fun x hx => ⟨hs, hx⟩).inner ℝ
      hφ.smooth.contDiffOn
  -- a compact time interval around `t`
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds ht)
  have hcomp : IsCompact (closedBall t δ ×ˢ tsupport φ) :=
    (isCompact_closedBall t δ).prod hφ.compact
  have hsub : closedBall t δ ×ˢ tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ω := prod_mono hδs hφ.support
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (f := fun z : ℝ × E => (inner ℝ (D z) (φ z.2) : ℝ))
    ((hDs.continuousOn.mono hsub).inner
      (hφ.smooth.continuous.comp continuous_snd).continuousOn)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun s x => (inner ℝ (u s x) (φ x) : ℝ)) (F' := fun s x => inner ℝ (D (s, x)) (φ x))
    (x₀ := t) (s := closedBall t δ) (bound := (tsupport φ).indicator fun _ => M)
    (closedBall_mem_nhds t hδ)
    (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hslice s hs _ hu).continuous.aestronglyMeasurable)
    ((hslice t ht _ hu).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφ.compact fun x hx => by simp [h0 x hx]))
    (hslice t ht _ hDs).continuous.aestronglyMeasurable
    (ae_of_all _ fun x s hs => by
      by_cases hx : x ∈ tsupport φ
      · rw [indicator_of_mem hx]
        exact hM (s, x) ⟨hs, hx⟩
      · simp [h0 x hx, indicator_of_notMem hx])
    ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2
      (integrableOn_const hφ.compact.measure_lt_top.ne))
    (ae_of_all _ fun x s hs => by
      by_cases hx : x ∈ tsupport φ
      · have h := (weak_hasDerivAt_time hΩ hu (hδs hs) (hφ.support hx)).inner ℝ
          (hasDerivAt_const s (φ x))
        simpa using h
      · simpa [h0 x hx] using hasDerivAt_const s (0 : ℝ))
  have h2 := key.2
  have h3 : (∫ x, (inner ℝ (D (t, x)) (φ x) : ℝ))
      = ∫ x, inner ℝ (deriv (fun s => u s x) t) (φ x) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [(weak_hasDerivAt_time hΩ hu ht (hφ.support hx)).deriv, hD]
    · simp [h0 x hx]
  rwa [h3] at h2

end NoSlip
