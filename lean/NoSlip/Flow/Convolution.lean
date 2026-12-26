-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Flow.Abstract

/-!
# Convolution in time with an integrable operator singularity
-/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace NoSlip

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {U : ℝ → X →L[ℝ] Y} {c p : ℝ}

/-- A family that is bounded by a negative power of time is locally bounded. -/
theorem flow_local_bound (hc : 0 ≤ c) (hp : 0 ≤ p) (hU : ∀ t, 0 < t → ‖U t‖ ≤ c * t ^ (-p))
    {s t : ℝ} (hs : s < t) : ∀ᶠ r in 𝓝 s, ‖U (t - r)‖ ≤ c * ((t - s) / 2) ^ (-p) := by
  have h1 : s < (s + t) / 2 := by linarith
  filter_upwards [Iio_mem_nhds h1] with r hr
  have h2 : (t - s) / 2 ≤ t - r := by rw [mem_Iio] at hr; linarith
  have h3 : 0 < (t - s) / 2 := by linarith
  refine (hU _ (h3.trans_le h2)).trans ?_
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_nonpos h3 h2 (by linarith)

/-- The convolution integrand is continuous before the singular time. -/
theorem flow_continuousOn_singular (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hU : ∀ t, 0 < t → ‖U t‖ ≤ c * t ^ (-p)) (hUc : ∀ x, ContinuousOn (fun t => U t x) (Ioi 0))
    {f : ℝ → X} {t : ℝ} (hf : ContinuousOn f (Icc 0 t)) :
    ContinuousOn (fun s => U (t - s) (f s)) (Ico 0 t) := by
  intro s hs
  refine flow_continuousWithinAt_apply (U := fun s => U (t - s))
    ((hf s ⟨hs.1, hs.2.le⟩).mono Ico_subset_Icc_self) ?_
    ((flow_local_bound hc hp hU hs.2).filter_mono nhdsWithin_le_nhds)
  have h1 : ContinuousAt (fun r => U r (f s)) (t - s) :=
    (hUc (f s)).continuousAt (Ioi_mem_nhds (sub_pos.2 hs.2))
  exact (h1.comp (f := fun r => t - r) (by fun_prop)).continuousWithinAt

/-- The convolution integrand is integrable up to the singular time. -/
theorem flow_intervalIntegrable_singular (hc : 0 ≤ c) (hp : 0 ≤ p) (hp1 : p < 1)
    (hU : ∀ t, 0 < t → ‖U t‖ ≤ c * t ^ (-p)) (hUc : ∀ x, ContinuousOn (fun t => U t x) (Ioi 0))
    {f : ℝ → X} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    IntervalIntegrable (fun s => U (t - s) (f s)) volume 0 t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h1 : IntervalIntegrable (fun s => c * (t - s) ^ (-p) * M) volume 0 t := by
    have h2 := (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0) (r := -p)
      (by linarith)).comp_sub_left t
    simp only [sub_self, sub_zero] at h2
    exact (h2.const_mul c).mul_const M
  refine h1.mono_fun' ?_ ?_
  · rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
    exact ((flow_continuousOn_singular hc hp hU hUc hf).mono Ioo_subset_Ico_self).aestronglyMeasurable
      measurableSet_Ioo
  · rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_)
    have h3 := hU (t - s) (sub_pos.2 hs.2)
    exact (U (t - s)).le_of_opNorm_le_of_le h3 (hM s ⟨hs.1.le, hs.2.le⟩)

end NoSlip
