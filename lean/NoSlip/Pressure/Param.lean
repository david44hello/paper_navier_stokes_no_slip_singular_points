-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Integrals with a parameter on sets with a wall

A segment integral of a smooth function of a parameter is smooth in the parameter, also when
the parameter ranges over a set that is not open, such as a closed domain with smooth
boundary. The set must have unique derivatives, and nearby points must be joined inside the
set by two segments of comparable length.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace NoSlip

/-- Points near `z₀` in `S` are joined to `z₀` inside `S` by two segments whose length is at
most a constant times the distance. -/
def pressure_Joined {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Set Z) : Prop :=
  ∀ z₀ ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝[S] z₀, ∃ w, segment ℝ z₀ w ⊆ S ∧ segment ℝ w z ⊆ S ∧
    ‖w - z₀‖ ≤ C * ‖z - z₀‖

section

variable {Z Z' F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z'] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pressure_joined_of_convex {S : Set Z} (hS : Convex ℝ S) : pressure_Joined S := by
  intro z₀ hz₀
  refine ⟨0, le_rfl, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  refine ⟨z₀, ?_, hS.segment_subset hz₀ hz, by simp⟩
  simpa using hz₀

theorem pressure_joined_prod {S : Set Z} {S' : Set Z'} (hS : pressure_Joined S)
    (hS' : pressure_Joined S') : pressure_Joined (S ×ˢ S') := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  obtain ⟨C, hC, h⟩ := hS x₀ hx₀
  obtain ⟨C', hC', h'⟩ := hS' y₀ hy₀
  refine ⟨max C C', le_max_of_le_left hC, ?_⟩
  rw [nhdsWithin_prod_eq]
  filter_upwards [h.prod_mk h'] with z hz
  obtain ⟨⟨w, h1, h2, h3⟩, ⟨w', h1', h2', h3'⟩⟩ := hz
  refine ⟨(w, w'), ?_, ?_, ?_⟩
  · exact fun _ hq => prod_mono h1 h1' (Prod.segment_subset _ _ hq)
  · exact fun _ hq => prod_mono h2 h2' (Prod.segment_subset _ _ hq)
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine h3.trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (le_max_of_le_left hC))
      exact norm_fst_le (z - (x₀, y₀))
    · refine h3'.trans (mul_le_mul (le_max_right _ _) ?_ (norm_nonneg _) (le_max_of_le_left hC))
      exact norm_snd_le (z - (x₀, y₀))

theorem pressure_joined_inter {S V : Set Z} (hS : pressure_Joined S) (hV : IsOpen V) :
    pressure_Joined (S ∩ V) := by
  rintro z₀ ⟨hz₀, hzV⟩
  obtain ⟨C, hC, h⟩ := hS z₀ hz₀
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV z₀ hzV
  refine ⟨C, hC, ?_⟩
  have hball : ∀ᶠ z in 𝓝[S ∩ V] z₀, z ∈ ball z₀ (r / (C + 1)) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))
  filter_upwards [h.filter_mono (nhdsWithin_mono _ inter_subset_left), hball] with z hz hzb
  obtain ⟨w, h1, h2, h3⟩ := hz
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hzb
  have hw : w ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (z - z₀)]
  have hz' : z ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (z - z₀)]
  exact ⟨w, subset_inter h1 (((convex_ball z₀ r).segment_subset (mem_ball_self hr) hw).trans hrV),
    subset_inter h2 (((convex_ball z₀ r).segment_subset hw hz').trans hrV), h3⟩

/-- Differentiation under the integral sign, within a set. -/
theorem pressure_hasFDerivWithinAt_integral [CompleteSpace F] {S : Set Z} (hS : pressure_Joined S)
    {f : Z → ℝ → F} {f' : Z → ℝ → Z →L[ℝ] F}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 1))
    (hf' : ContinuousOn (Function.uncurry f') (S ×ˢ Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, HasFDerivWithinAt (fun z => f z s) (f' z s) S z)
    {z₀ : Z} (hz₀ : z₀ ∈ S) :
    HasFDerivWithinAt (fun z => ∫ s in (0 : ℝ)..1, f z s) (∫ s in (0 : ℝ)..1, f' z₀ s) S z₀ := by
  have hint : ∀ z ∈ S, IntervalIntegrable (f z) volume 0 1 := by
    intro z hz
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hf.comp (f := fun s => (z, s)) (by fun_prop) fun s hs => ⟨hz, hs⟩
  have hint' : IntervalIntegrable (f' z₀) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hf'.comp (f := fun s => (z₀, s)) (by fun_prop) fun s hs => ⟨hz₀, hs⟩
  have hint2 : ∀ v, IntervalIntegrable (fun s => f' z₀ s v) volume 0 1 := by
    intro v
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (hf'.comp (f := fun s => (z₀, s)) (by fun_prop) fun s hs => ⟨hz₀, hs⟩).clm_apply
      continuousOn_const
  obtain ⟨C, hC, h⟩ := hS z₀ hz₀
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set e := ε / (2 * C + 1) with he
  have he0 : 0 < e := by positivity
  obtain ⟨v, hv, hvb⟩ := isCompact_Icc.mem_uniformity_of_prod hf' hz₀ (Metric.dist_mem_uniformity he0)
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhdsWithin_iff.1 hv
  have hball : ∀ᶠ z in 𝓝[S] z₀, z ∈ ball z₀ (r / (C + 1)) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))
  filter_upwards [h, hball, self_mem_nhdsWithin] with z hz hzb hzS
  obtain ⟨w, h1, h2, h3⟩ := hz
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hzb
  have hw : w ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (z - z₀)]
  have hz' : z ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (z - z₀)]
  have hb1 := (convex_ball z₀ r).segment_subset (mem_ball_self hr) hw
  have hb2 := (convex_ball z₀ r).segment_subset hw hz'
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ‖f z s - f z₀ s - f' z₀ s (z - z₀)‖ ≤ ε * ‖z - z₀‖ := by
    intro s hs
    have hbd : ∀ y ∈ S, y ∈ ball z₀ r → ‖f' y s - f' z₀ s‖ ≤ e := by
      intro y hy hyb
      have := hvb y (hrv ⟨hyb, hy⟩) s hs
      rw [← dist_eq_norm]
      exact le_of_lt this
    have e1 : ‖f w s - f z₀ s - f' z₀ s (w - z₀)‖ ≤ e * ‖w - z₀‖ :=
      (convex_segment z₀ w).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun y hy => (hd s hs y (h1 hy)).mono h1) (fun y hy => hbd y (h1 hy) (hb1 hy))
        (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    have e2 : ‖f z s - f w s - f' z₀ s (z - w)‖ ≤ e * ‖z - w‖ :=
      (convex_segment w z).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun y hy => (hd s hs y (h2 hy)).mono h2) (fun y hy => hbd y (h2 hy) (hb2 hy))
        (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    have e3 : f z s - f z₀ s - f' z₀ s (z - z₀) = (f z s - f w s - f' z₀ s (z - w))
        + (f w s - f z₀ s - f' z₀ s (w - z₀)) := by
      simp only [map_sub]; abel
    have e4 : ‖z - w‖ ≤ ‖z - z₀‖ + ‖w - z₀‖ := by
      have := norm_sub_le (z - z₀) (w - z₀)
      simpa using this
    have e5 : e * (2 * C + 1) = ε := by rw [he]; field_simp
    calc _ ≤ e * ‖z - w‖ + e * ‖w - z₀‖ := by rw [e3]; exact (norm_add_le _ _).trans (add_le_add e2 e1)
      _ ≤ e * ((2 * C + 1) * ‖z - z₀‖) := by nlinarith
      _ = _ := by rw [← mul_assoc, e5]
  have hsum : (∫ s in (0 : ℝ)..1, f z s) - (∫ s in (0 : ℝ)..1, f z₀ s)
      - (∫ s in (0 : ℝ)..1, f' z₀ s) (z - z₀)
      = ∫ s in (0 : ℝ)..1, (f z s - f z₀ s - f' z₀ s (z - z₀)) := by
    rw [intervalIntegral.integral_sub ((hint z hzS).sub (hint z₀ hz₀)) (hint2 _),
      intervalIntegral.integral_sub (hint z hzS) (hint z₀ hz₀),
      ContinuousLinearMap.intervalIntegral_apply hint']
  rw [hsum]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖z - z₀‖) ?_).trans (by simp)
  intro s hs
  rw [uIoc_of_le zero_le_one] at hs
  exact key s (Ioc_subset_Icc_self hs)

end

/-- The partial derivative in the first variable, within a product set. -/
def pressure_partial {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : Set Z) (f : Z → ℝ → F) (z : Z) (s : ℝ) : Z →L[ℝ] F :=
  (fderivWithin ℝ (Function.uncurry f) (S ×ˢ Icc 0 1) (z, s)).comp (ContinuousLinearMap.inl ℝ Z ℝ)

section

variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pressure_partial_contDiffOn {S : Set Z} (hU : UniqueDiffOn ℝ S) {f : Z → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (S ×ˢ Icc 0 1)) :
    ContDiffOn ℝ ∞ (Function.uncurry (pressure_partial S f)) (S ×ˢ Icc 0 1) := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry f) (S ×ˢ Icc 0 1)) (S ×ˢ Icc 0 1) :=
    hf.fderivWithin (hU.prod (uniqueDiffOn_Icc zero_lt_one)) (by simp)
  exact h1.clm_comp contDiffOn_const

theorem pressure_partial_hasFDerivWithinAt {S : Set Z} {f : Z → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (S ×ˢ Icc 0 1)) {z : Z} (hz : z ∈ S) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasFDerivWithinAt (fun z => f z s) (pressure_partial S f z s) S z := by
  have h1 := ((hf.differentiableOn (by simp)) (z, s) ⟨hz, hs⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : Z => (y, s)) (ContinuousLinearMap.inl ℝ Z ℝ) S z :=
    (hasFDerivAt_prodMk_left z s).hasFDerivWithinAt
  have h3 : MapsTo (fun y : Z => (y, s)) S (S ×ˢ Icc 0 1) := fun y hy => ⟨hy, hs⟩
  exact HasFDerivWithinAt.comp z h1 h2 h3

theorem pressure_hasFDerivWithinAt_integral' [CompleteSpace F] {S : Set Z}
    (hS : pressure_Joined S) (hU : UniqueDiffOn ℝ S) {f : Z → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (S ×ˢ Icc 0 1)) {z₀ : Z} (hz₀ : z₀ ∈ S) :
    HasFDerivWithinAt (fun z => ∫ s in (0 : ℝ)..1, f z s)
      (∫ s in (0 : ℝ)..1, pressure_partial S f z₀ s) S z₀ :=
  pressure_hasFDerivWithinAt_integral hS hf.continuousOn
    (pressure_partial_contDiffOn hU hf).continuousOn
    (fun _ hs _ hz => pressure_partial_hasFDerivWithinAt hf hz hs) hz₀

theorem pressure_contDiffOn_integral_nat {S : Set Z} (hS : pressure_Joined S)
    (hU : UniqueDiffOn ℝ S) (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Z → ℝ → F},
    ContDiffOn ℝ ∞ (Function.uncurry f) (S ×ˢ Icc 0 1) →
    ContDiffOn ℝ n (fun z => ∫ s in (0 : ℝ)..1, f z s) S := by
  induction n with
  | zero =>
    intro F _ _ _ f hf
    exact contDiffOn_zero.2 fun z hz =>
      (pressure_hasFDerivWithinAt_integral' hS hU hf hz).continuousWithinAt
  | succ n ih =>
    intro F _ _ _ f hf
    rw [Nat.cast_add, Nat.cast_one]
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU).2
      ⟨fun h => absurd h (by simp), _, ih (pressure_partial_contDiffOn hU hf), fun z hz =>
        pressure_hasFDerivWithinAt_integral' hS hU hf hz⟩

/-- The integral over `[0,1]` of a function that is smooth in the parameter and in the
integration variable is smooth in the parameter. -/
theorem pressure_contDiffOn_integral [CompleteSpace F] {S : Set Z} (hS : pressure_Joined S)
    (hU : UniqueDiffOn ℝ S) {f : Z → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (S ×ˢ Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun z => ∫ s in (0 : ℝ)..1, f z s) S :=
  contDiffOn_infty.2 fun n => pressure_contDiffOn_integral_nat hS hU n hf

end

end NoSlip
