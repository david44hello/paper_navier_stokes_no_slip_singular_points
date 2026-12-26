-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.FormFlow
public import NoSlip.Flow.Sobolev
public import NoSlip.Flow.Kernel
public import NoSlip.Flow.Duhamel
public import NoSlip.Flow.Mild

/-!
# The Stokes flow of an open set (Lemma 2.1, linear part)

The Sobolev embedding of the energy space, and the existence of the Stokes flow with bounds
that do not depend on the open set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The Sobolev embedding: solenoidal fields are recovered from their gradients in `L⁶`. -/
theorem exists_velocityMap : ∃ vel : L2G →L[ℝ] L6, IsVelocityMap vel :=
  flow_exists_velocityMap

/-- The Stokes flow of `D`, built from the form flow of the closed graph of the gradient. -/
theorem flow_isStokesFlow {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {D : Set E}
    {S : ℝ → Xs D →L[ℝ] Xs D} {T : ℝ → L2 →L[ℝ] L2} {N : ℝ → L2 →L[ℝ] Xs D}
    (hF : IsFormFlow (flow_graph D) (Xs D) S T N) :
    ∃ K, IsStokesFlow (‖vel‖ ^ (1 / 2 : ℝ) + 1) D vel S N K := by
  have hC : 0 ≤ ‖vel‖ ^ (1 / 2 : ℝ) + 1 := by positivity
  obtain ⟨K, hK, hKn⟩ := flow_exists_kernel hvel hF
  exact ⟨K,
    { S_zero := hF.S_zero
      S_add := hF.S_add
      S_norm := hF.S_norm
      S_cont := hF.S_cont
      S_symm := hF.S_symm
      N_norm := hF.N_norm
      N_add := hF.N_add
      N_cont := hF.N_cont
      N_perp := by
        intro t ht h hh
        refine (hF.perp t ht h fun w hw => ?_).1
        refine flow_graph_induction (p := fun w => inner ℝ h w.fst = 0) ?_ (fun φ => ?_) hw
        · exact isClosed_eq (continuous_const.inner flow_continuous_fst) continuous_const
        · rw [L2.inner_def, ← hh φ.1 φ.2]
          refine integral_congr_ae ?_
          filter_upwards [flow_vecL_coe 2 φ] with x hx
          have h1 : (flow_pair D φ).fst x = φ.1 x := hx
          rw [h1]
      N_test := fun t ht φ hφ a g ha hg =>
        hF.N_of_mem t ht _ (flow_mem_graph hφ ha hg) g rfl
      K_norm := hKn
      K_add := flow_kernel_add hF hK
      K_cont := flow_kernel_cont hF hK
      K_eq_N := fun t ht a f h => flow_kernel_eq hK t ht a f h
      duhamel_smooth := fun b V a a' g v _ hV ha hda hg hgV hv hvV =>
        flow_duhamel hF b V a a' g v hV ha hda hg hgV hv hvV
      weak_iff_mild := fun hD b w F _ hw hFc =>
        flow_weak_iff_mild hvel hF hK hC hKn hD b w F hw hFc }⟩

/-- Lemma 2.1, linear part, with a constant that does not depend on the open set. -/
theorem exists_stokesFlow (vel : L2G →L[ℝ] L6) (hvel : IsVelocityMap vel) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set E, IsOpen D → ∃ S N K, IsStokesFlow C D vel S N K := by
  refine ⟨‖vel‖ ^ (1 / 2 : ℝ) + 1, by positivity, fun D _ => ?_⟩
  obtain ⟨S, T, N, hF⟩ := exists_formFlow (flow_graph D) (flow_graph_closed D)
    (fun w hw h0 => flow_graph_injective hw h0) (Xs D) (flow_range_graph D)
  obtain ⟨K, hK⟩ := flow_isStokesFlow hvel hF
  exact ⟨S, N, K, hK⟩

end NoSlip
