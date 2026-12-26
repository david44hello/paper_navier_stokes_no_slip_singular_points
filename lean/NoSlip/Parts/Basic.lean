-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Zero extensions of functions on a bounded domain

Derivatives of a function that is smooth on a compact set are bounded in the interior. A
function with bounded derivative that tends to zero at the boundary has a Lipschitz zero
extension, and the integral of a directional derivative of it is zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- A function of class `C^n` on a compact set has a bounded `n`-th derivative on every open
subset. -/
theorem parts_bounded_iteratedFDeriv {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S O : Set X} (hS : IsCompact S) (hO : IsOpen O)
    (hOS : O ⊆ S) {f : X → F} {n : ℕ} (hf : ContDiffOn ℝ n f S) :
    ∃ M : ℝ, ∀ z ∈ O, ‖iteratedFDeriv ℝ n f z‖ ≤ M := by
  have key : ∃ M : ℝ, ∀ z ∈ S, z ∈ O → ‖iteratedFDeriv ℝ n f z‖ ≤ M := by
    refine hS.induction_on (p := fun s => ∃ M : ℝ, ∀ z ∈ s, z ∈ O → ‖iteratedFDeriv ℝ n f z‖ ≤ M)
      ⟨0, by simp⟩ (fun s t hst ⟨M, hM⟩ => ⟨M, fun z hz => hM z (hst hz)⟩) ?_ ?_
    · rintro s t ⟨M, hM⟩ ⟨N, hN⟩
      refine ⟨max M N, fun z hz hzO => ?_⟩
      rcases hz with hz | hz
      · exact (hM z hz hzO).trans (le_max_left _ _)
      · exact (hN z hz hzO).trans (le_max_right _ _)
    · intro z hz
      obtain ⟨u, hu, p, hp⟩ := contDiffWithinAt_nat.1 (hf z hz)
      rw [insert_eq_of_mem hz] at hu
      have hzu : z ∈ u := mem_of_mem_nhdsWithin hz hu
      have h1 : ContinuousWithinAt (fun x => p x n) u z := hp.cont n le_rfl z hzu
      have h2 : ∀ᶠ x in 𝓝[S] z, ‖p x n‖ < ‖p z n‖ + 1 :=
        nhdsWithin_le_of_mem hu (h1.norm.eventually_lt_const (by simp))
      have h3 : ∀ᶠ x in 𝓝[S] z, x ∈ u ∧ ‖p x n‖ < ‖p z n‖ + 1 := (eventually_mem_set.2 hu).and h2
      obtain ⟨V, hV, hzV, hVS⟩ := mem_nhdsWithin.1 h3
      refine ⟨V ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV)) self_mem_nhdsWithin, ‖p z n‖ + 1, fun w hw hwO => ?_⟩
      have hVO : IsOpen (V ∩ O) := hV.inter hO
      have hsub : V ∩ O ⊆ u := fun y hy => (hVS ⟨hy.1, hOS hy.2⟩).1
      have hwV : w ∈ V ∩ O := ⟨hw.1, hwO⟩
      have h4 := (hp.mono hsub).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hVO.uniqueDiffOn hwV
      rw [iteratedFDerivWithin_of_isOpen n hVO hwV] at h4
      rw [← h4]
      exact (hVS hw).2.le
  obtain ⟨M, hM⟩ := key
  exact ⟨M, fun z hz => hM z (hOS hz) hz⟩

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function with bounded derivative in an open set that tends to zero at the boundary is
bounded by that bound times the distance to any point outside. -/
theorem parts_norm_le_of_notMem {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} {M : ℝ}
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (hM : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ M)
    (h0 : ∀ x ∈ frontier Ω, Tendsto f (𝓝[Ω] x) (𝓝 0)) {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    ‖f x‖ ≤ M * ‖y - x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  set c : ℝ → E := fun s => x + s • (y - x) with hc
  have hcc : Continuous c := by fun_prop
  have hcd : ∀ s, HasDerivAt c (y - x) s := fun s => by
    exact (((hasDerivAt_id s).smul_const (y - x)).const_add x).congr_deriv (by simp)
  set A : Set ℝ := Icc 0 1 ∩ c ⁻¹' Ωᶜ with hA
  have hAc : IsClosed A := isClosed_Icc.inter (hΩ.isClosed_compl.preimage hcc)
  have hA1 : (1 : ℝ) ∈ A := ⟨by simp, by simpa [hc] using hy⟩
  have hAb : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  set a := sInf A with ha
  have haA : a ∈ A := hAc.csInf_mem ⟨1, hA1⟩ hAb
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne haA.1.1 fun h => haA.2 ?_
    rw [← h]; simpa [hc] using hx
  have hin : ∀ s ∈ Ico 0 a, c s ∈ Ω := fun s hs => by
    by_contra hcon
    exact absurd (csInf_le hAb (show s ∈ A from ⟨⟨hs.1, hs.2.le.trans haA.1.2⟩, hcon⟩))
      (not_le.2 hs.2)
  have hlim : Tendsto c (𝓝[<] a) (𝓝[Ω] (c a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hcc.tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ico_mem_nhdsLT ha0] with s hs using hin s hs
  have hfr : c a ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨mem_closure_iff_nhdsWithin_neBot.2 (hlim.neBot), haA.2⟩
  have hbd : ∀ s ∈ Ico 0 a, ‖f (c s) - f x‖ ≤ M * ‖y - x‖ := fun s hs => by
    have h1 : ∀ r ∈ Icc 0 s, HasDerivWithinAt (fun r => f (c r)) (fderiv ℝ f (c r) (y - x))
        (Icc 0 s) r := fun r hr =>
      ((hd _ (hin r ⟨hr.1, hr.2.trans_lt hs.2⟩)).hasFDerivAt.comp_hasDerivAt r
        (hcd r)).hasDerivWithinAt
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment' h1 (C := M * ‖y - x‖) (fun r hr =>
      ((fderiv ℝ f (c r)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hM _ (hin r ⟨hr.1, hr.2.le.trans_lt hs.2⟩)) (norm_nonneg _))) s ⟨hs.1, le_rfl⟩
    have h3 : c 0 = x := by simp [hc]
    simp only [h3, sub_zero] at h2
    refine h2.trans (mul_le_of_le_one_right (by positivity) (hs.2.le.trans haA.1.2))
  have h4 : Tendsto (fun s => ‖f (c s) - f x‖) (𝓝[<] a) (𝓝 ‖0 - f x‖) :=
    (((h0 _ hfr).comp hlim).sub_const _).norm
  have h5 := le_of_tendsto h4 (by
    filter_upwards [Ico_mem_nhdsLT ha0] with s hs using hbd s hs)
  simpa using h5

/-- The zero extension of a function with bounded derivative that tends to zero at the boundary
is Lipschitz. -/
theorem parts_lipschitz_extension {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} {M : ℝ}
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (hM : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ M)
    (h0 : ∀ x ∈ frontier Ω, Tendsto f (𝓝[Ω] x) (𝓝 0)) :
    LipschitzWith M.toNNReal (Ω.indicator f) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using LipschitzWith.const' (K := M.toNNReal) (0 : F)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
  have hb : ∀ x y, y ∉ Ω → ‖Ω.indicator f x‖ ≤ M * ‖y - x‖ := fun x y hy => by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact parts_norm_le_of_notMem hΩ hd hM h0 hx hy
    · rw [indicator_of_notMem hx, norm_zero]; positivity
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ hM0, dist_eq_norm, dist_eq_norm]
  by_cases hs : segment ℝ y x ⊆ Ω
  · rw [indicator_of_mem (hs (right_mem_segment ℝ y x)),
      indicator_of_mem (hs (left_mem_segment ℝ y x))]
    exact (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le (fun z hz => hd z (hs hz))
      (fun z hz => hM z (hs hz)) (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  · obtain ⟨z, hz, hzΩ⟩ := not_subset.1 hs
    have h1 := hb x z hzΩ
    have h2 := hb y z hzΩ
    have h3 : dist y z + dist z x = dist y x := dist_add_dist_of_mem_segment hz
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev y z, norm_sub_rev y x] at h3
    calc ‖Ω.indicator f x - Ω.indicator f y‖ ≤ ‖Ω.indicator f x‖ + ‖Ω.indicator f y‖ :=
          norm_sub_le _ _
      _ ≤ M * ‖z - x‖ + M * ‖z - y‖ := add_le_add h1 h2
      _ = M * ‖x - y‖ := by rw [← h3]; ring

end Extension

/-- The boundary of a smooth bounded domain has measure zero. -/
theorem parts_volume_frontier {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    volume (frontier Ω) = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨ρ, U, hU, hxU, hρ, hρ', hΩU⟩ := hΩ.smooth_boundary x hx
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  obtain ⟨K, s, hs, hK⟩ := hρ1.contDiffAt (x := x) |>.exists_lipschitzOnWith
  have hcf : Continuous (fderiv ℝ ρ) := hρ1.continuous_fderiv one_ne_zero
  have hne : ∀ᶠ y in 𝓝 x, fderiv ℝ ρ y ≠ 0 := hcf.continuousAt.eventually_ne hρ'
  obtain ⟨V, hVsub, hV, hxV⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem hs (hU.mem_nhds hxU)) hne)
  refine ⟨frontier Ω ∩ V, inter_mem_nhdsWithin _ (hV.mem_nhds hxV), ?_⟩
  have hL : LipschitzOnWith K (fun y => max (ρ y) 0) V := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have h1 := (hK.mono (fun w hw => (hVsub hw).1.1)).dist_le_mul y hy z hz
    refine le_trans ?_ h1
    simp only [Real.dist_eq]
    exact abs_max_sub_max_le_abs _ _ _
  refine measure_mono_null ?_ (ae_iff.1 (hL.ae_differentiableWithinAt_of_mem (μ := volume)))
  rintro y ⟨hy, hyV⟩ hcon
  have hd : DifferentiableAt ℝ (fun y => max (ρ y) 0) y :=
    (hcon hyV).differentiableAt (hV.mem_nhds hyV)
  have hyU : y ∈ U := (hVsub hyV).1.2
  have hyΩ : y ∉ Ω := by
    rw [hΩ.isOpen.frontier_eq] at hy; exact hy.2
  have hy0 : ρ y = 0 := by
    refine le_antisymm ?_ ?_
    · have h1 : y ∈ closure (Ω ∩ U) := by
        rw [inter_comm]
        exact hU.inter_closure ⟨hyU, frontier_subset_closure hy⟩
      have h2 : Ω ∩ U ⊆ {z | ρ z ≤ 0} := by
        rw [hΩU]; exact fun z hz => (hz.2).le
      exact closure_minimal h2 (isClosed_le hρ.continuous continuous_const) h1
    · by_contra hlt
      have : y ∈ Ω ∩ U := by rw [hΩU]; exact ⟨hyU, not_le.1 hlt⟩
      exact hyΩ this.1
  have hρd : DifferentiableAt ℝ ρ y := hρ1.differentiable one_ne_zero y
  have h1 : fderiv ℝ (fun y => max (ρ y) 0) y = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun z => by simp [hy0])
  have h2 : fderiv ℝ (fun y => max (ρ y) 0 - ρ y) y = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun z => by simp [hy0])
  rw [fderiv_fun_sub hd hρd, h1, zero_sub, neg_eq_zero] at h2
  exact (hVsub hyV).2 h2

end NoSlip
