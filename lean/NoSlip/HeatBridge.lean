-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.HeatPotential
public import NoSlip.HeatBridge.Pairing

/-!
# The flow of three-space is the Gaussian heat flow

The flow of `D = univ`, tested against solenoidal fields, and the integral equation in
Bochner form.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The flow of three-space on the energy space is the heat flow. -/
theorem flow_univ_pairing {C : ℝ} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {S N K}
    (h : IsStokesFlow C univ vel S N K) {ψ : E → E} (hψ : IsTestField univ ψ) :
    (∀ t, 0 ≤ t → ∀ χ : Xs univ, ∫ x, inner ℝ ((S t χ : L2G) x) (grad ψ x)
        = ∫ x, inner ℝ ((χ : L2G) x) (grad (heat t ψ) x)) ∧
      ∀ t, 0 < t → ∀ F : L32, ∫ x, inner ℝ ((K t F : L2G) x) (grad ψ x)
        = - ∫ x, inner ℝ (F x) (lap (heat t ψ) x) := by
  refine ⟨fun t ht χ => ?_, fun t ht F => ?_⟩
  · rw [← bridge_inner_test _ hψ]
    exact bridge_S_pairing h hψ ht χ
  · rw [← bridge_inner_test _ hψ]
    exact bridge_K_pairing h hψ ht F

/-- The tested integral equation of the cited results gives the integral equation in the
energy space. -/
theorem mild_of_onSpace {C : ℝ} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {S N K}
    (h : IsStokesFlow C univ vel S N K) {r v : ℝ → Xs univ} {χ : Xs univ} {F : ℝ → E → E}
    {f : ℝ → L32} (hf : ContinuousOn f (Ico 0 1)) (hF : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(f t) =ᵐ[volume] F t)
    (hmild : IsMildOnSpace r χ F v) :
    ∀ t ∈ Ico (0 : ℝ) 1, v t = r t + S t χ + ∫ s in (0 : ℝ)..t, K (t - s) (f s) := by
  intro t ht
  refine bridge_ext fun ψ hψ => ?_
  have hsub : Icc 0 t ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right ht.2
  have hint := bridge_K_integrable h ht.1 (hf.mono hsub)
  have h1 : inner ℝ (∫ s in (0 : ℝ)..t, K (t - s) (f s)) (bridge_xcls ψ)
      = ∫ s in (0 : ℝ)..t, inner ℝ (K (t - s) (f s)) (bridge_xcls ψ) := by
    rw [real_inner_comm]
    refine ((innerSL ℝ (bridge_xcls ψ)).intervalIntegral_comp_comm hint).symm.trans ?_
    exact intervalIntegral.integral_congr fun s _ =>
      show inner ℝ (bridge_xcls ψ) (K (t - s) (f s)) = _ from real_inner_comm _ _
  have h2 : ∫ s in (0 : ℝ)..t, inner ℝ (K (t - s) (f s)) (bridge_xcls ψ)
      = ∫ s in (0 : ℝ)..t, - ∫ x, inner ℝ (F s x) (lap (heat (t - s) ψ) x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff]
    filter_upwards [hne] with s hst hs
    rw [uIoc_of_le ht.1] at hs
    have hs0 : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hst)
    rw [bridge_K_pairing h hψ hs0]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [hF s (hsub ⟨hs.1.le, hs.2⟩)] with x hx
    rw [hx]
  rw [inner_add_left, inner_add_left, h1, h2, intervalIntegral.integral_neg,
    bridge_S_pairing h hψ ht.1, bridge_inner_test _ hψ, bridge_inner_test _ hψ,
    (hmild t ht ψ hψ).2, sub_eq_add_neg]

end NoSlip
