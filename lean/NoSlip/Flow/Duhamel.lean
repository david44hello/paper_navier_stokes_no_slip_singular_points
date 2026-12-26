-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FormFlow
public import NoSlip.Flow.Graph
public import NoSlip.Flow.Convolution

/-!
# Variation of constants for paths of test fields
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {D : Set E} {S : ℝ → Xs D →L[ℝ] Xs D} {T : ℝ → L2 →L[ℝ] L2} {N : ℝ → L2 →L[ℝ] Xs D}

/-- The pairing of the gradient of a test field with the closed graph is minus the pairing of its
Laplacian. -/
theorem flow_graph_lap {φ : E → E} (hφ : IsTestField D φ) {g : L2G} {ψ : L2}
    (hg : ⇑g =ᵐ[volume] grad φ) (hψ : ⇑ψ =ᵐ[volume] lap φ) {w : WithLp 2 (L2 × L2G)}
    (hw : w ∈ flow_graph D) : inner ℝ g w.snd = - inner ℝ ψ w.fst := by
  refine flow_graph_induction (p := fun w => inner ℝ g w.snd = - inner ℝ ψ w.fst) ?_
    (fun χ => ?_) hw
  · exact isClosed_eq (continuous_const.inner flow_continuous_snd)
      (continuous_const.inner flow_continuous_fst).neg
  · have h1 : inner ℝ g (flow_pair D χ).snd = ∫ x, inner ℝ (grad φ x) (grad χ.1 x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg, flow_gradL_coe χ] with x h1 h2
      have h3 : (flow_pair D χ).snd x = grad χ.1 x := h2
      rw [h1, h3]
    have h2 : inner ℝ ψ (flow_pair D χ).fst = ∫ x, inner ℝ (lap φ x) (χ.1 x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ, flow_vecL_coe 2 χ] with x h1 h2
      have h3 : (flow_pair D χ).fst x = χ.1 x := h2
      rw [h1, h3]
    rw [h1, h2]
    exact flow_parts_lap hφ.smooth hφ.compact χ.2.smooth

theorem flow_N_bound (hF : IsFormFlow (flow_graph D) (Xs D) S T N) (t : ℝ) (ht : 0 < t) :
    ‖N t‖ ≤ 1 * t ^ (-(1 / 2) : ℝ) := by
  rw [one_mul]; exact hF.N_norm t ht

/-- Variation of constants for a path of test fields. -/
theorem flow_duhamel (hF : IsFormFlow (flow_graph D) (Xs D) S T N) (b : ℝ) (V : ℝ → E → E)
    (a a' g : ℝ → L2) (v : ℝ → Xs D) (hV : ∀ t ∈ Icc 0 b, IsTestField D (V t))
    (ha : ∀ t ∈ Icc 0 b, ⇑(a t) =ᵐ[volume] V t)
    (hda : ∀ t ∈ Icc 0 b, HasDerivWithinAt a (a' t) (Icc 0 b) t) (hg : ContinuousOn g (Icc 0 b))
    (hgV : ∀ t ∈ Icc 0 b, ⇑(g t) =ᵐ[volume] fun x => a' t x - lap (V t) x)
    (hv : ContinuousOn v (Icc 0 b))
    (hvV : ∀ t ∈ Icc 0 b, ⇑(v t : L2G) =ᵐ[volume] grad (V t)) :
    ∀ t ∈ Icc 0 b, v t = S t (v 0) + ∫ s in (0 : ℝ)..t, N (t - s) (g s) := by
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hmem : ∀ r ∈ Icc 0 b, WithLp.toLp 2 (a r, (v r : L2G)) ∈ flow_graph D := fun r hr =>
    flow_mem_graph (hV r hr) (ha r hr) (hvV r hr)
  have hder : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => S (t - r) (v r)) (N (t - s) (g s)) s := by
    intro s hs
    have hsb : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hts : 0 < t - s := sub_pos.2 hs.2
    have h1 : HasDerivAt a (a' s) s :=
      (hda s hsb).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hψ : ⇑(a' s - g s) =ᵐ[volume] lap (V s) := by
      filter_upwards [hgV s hsb, Lp.coeFn_sub (a' s) (g s)] with x h1 h2
      rw [h2, Pi.sub_apply, h1, sub_sub_cancel]
    have h2 : HasDerivAt (fun r => N (t - r) (a s)) (-(N (t - s) (a' s - g s))) s := by
      have h3 := (hF.generator (a s) (a' s - g s) (v s) (hmem s hsb)
        fun w hw => flow_graph_lap (hV s hsb) (hvV s hsb) hψ hw).1 (t - s) hts
      have h4 := h3.scomp s ((hasDerivAt_id s).const_sub t)
      rw [neg_one_smul] at h4
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs.2] with r hr
      exact hF.N_of_mem (t - r) (sub_pos.2 hr) _ (hmem s hsb) (v s) rfl
    have h5 := flow_hasDerivAt_apply (U := fun r => N (t - r)) h1 h2
      (flow_local_bound zero_le_one (by norm_num) (flow_N_bound hF) hs.2)
      (((hF.N_cont (a' s)).continuousAt (Ioi_mem_nhds hts)).comp (f := fun r => t - r)
        (by fun_prop))
    have h6 : N (t - s) (a' s) + -(N (t - s) (a' s - g s)) = N (t - s) (g s) := by
      rw [map_sub]; abel
    rw [h6] at h5
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (hF.N_of_mem (t - r) (sub_pos.2 hr.2) _ (hmem r (sub ⟨hr.1.le, hr.2.le⟩)) (v r) rfl).symm
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (flow_continuousOn_conv hF.S_norm hF.S_cont (hv.mono sub)) hder
    (flow_intervalIntegrable_singular zero_le_one (by norm_num) (by norm_num) (flow_N_bound hF)
      hF.N_cont ht.1 (hg.mono sub))
  rw [h]
  simp [hF.S_zero]

end NoSlip
