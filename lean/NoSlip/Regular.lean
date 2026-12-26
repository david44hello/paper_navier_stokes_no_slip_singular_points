-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FieldSpace
public import NoSlip.Parts
public import NoSlip.Flow
public import NoSlip.Source
public import NoSlip.Regular.Space
public import NoSlip.Regular.Patch

/-!
# Integral solutions are classical solutions (Section 4, first part)

Smoothness up to the wall for positive times, applied to integral solutions on closed time
intervals, gives one classical solution on `[0,1)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Smoothness up to the wall for `0 < t ≤ b` of an integral solution that is continuous on `[0,b]`. -/
theorem regular_piece_exists (hSm : Smoothness_up_to_wall) {Ω : Set E}
    (hΩ : IsSmoothBoundedDomain Ω) {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {C : ℝ}
    {S N K} (hS : IsStokesFlow C Ω vel S N K) {w : ℝ → Xs Ω} {F : ℝ → L32}
    (hw : ContinuousOn w (Ico 0 1)) (hF : ContinuousOn F (Ico 0 1))
    (hFe : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(F t) =ᵐ[volume] pathSource vel (w t) (w t))
    (hmild : ∀ t ∈ Ico (0 : ℝ) 1, w t = S t (w 0) + ∫ s in (0 : ℝ)..t, K (t - s) (F s))
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ u p, regular_Piece Ω (fun t => vel (w t)) b u p := by
  have hsub : Icc 0 b ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hweak := (hS.weak_iff_mild hΩ.isBounded b w F hb.1.le (hw.mono hsub) (hF.mono hsub)).2
    fun t ht => hmild t (hsub ht)
  obtain ⟨u, p, hu, hp, hm, hd, hn, he⟩ := hSm Ω hΩ vel hvel b w hb.1 (hw.mono hsub) (by
    intro φ hφ t ht
    rw [hweak φ hφ t ht]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hs1 : s ∈ Ico (0 : ℝ) 1 := hsub ⟨hs.1, hs.2.trans ht.2⟩
    have h1 : ∫ x, inner ℝ (F s x) (φ x)
        = ∫ x, inner ℝ (pathSource vel (w s) (w s) x) (φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hFe s hs1] with x hx
      rw [hx]
    simp only [h1])
  exact ⟨u, p, hu, hp, hm, hd, hn, he⟩

/-- If the velocity of an element of the energy space is a smooth no-slip field in the domain,
then the element is the gradient of that field. -/
theorem regular_identify {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {f : E → E} (hf : IsNoSlipField Ω f) {g : Xs Ω}
    (hg : ⇑(vel g) =ᵐ[volume.restrict Ω] f) :
    ⇑(g : L2G) =ᵐ[volume] Ω.indicator (grad f) ∧ ⇑(vel g) =ᵐ[volume] Ω.indicator f := by
  have hm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  obtain ⟨k, hk, hkv⟩ := noSlipField_mem hΩ hvel hf
  have hv : ⇑(vel g) =ᵐ[volume] Ω.indicator f := by
    have h1 := (ae_restrict_iff' hm).1 hg
    have h2 := (ae_restrict_iff' hm.compl).1 (regular_vanish_velocity hm hvel g.2)
    filter_upwards [h1, h2] with x h3 h4
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, h3 hx]
    · rw [indicator_of_notMem hx, h4 hx]
  have hgk : g = k := regular_velocity_injective hvel (Lp.ext (hv.trans hkv.symm))
  exact ⟨hgk ▸ hk, hv⟩

/-- A path that is continuous in the energy space is continuous in `H¹`. -/
theorem regular_continuous_h1 {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (vel : L2G →L[ℝ] L6) {w : ℝ → Xs Ω} (hw : ContinuousOn w (Ico 0 1)) {u : ℝ → E → E}
    (hu : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
      ⇑(vel (w t)) =ᵐ[volume] Ω.indicator (u t)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t => ∫⁻ x in Ω, (‖u t x - u t₀ x‖ₑ ^ 2 + ‖grad (u t) x - grad (u t₀) x‖ₑ ^ 2))
      (𝓝[Ico 0 1] t₀) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := regular_h1_bound hΩb vel
  have hlim : Tendsto (fun t => C * ‖((w t : L2G) - (w t₀ : L2G))‖ₑ ^ 2) (𝓝[Ico 0 1] t₀)
      (𝓝 0) := by
    have h1 : Tendsto (fun t => (w t : L2G) - (w t₀ : L2G)) (𝓝[Ico 0 1] t₀) (𝓝 0) := by
      have h2 := ((continuous_subtypeVal.tendsto (w t₀)).comp (hw t₀ ht₀)).sub_const
        (w t₀ : L2G)
      simpa using h2
    have h3 : Tendsto (fun t => ‖((w t : L2G) - (w t₀ : L2G))‖ₑ ^ 2) (𝓝[Ico 0 1] t₀) (𝓝 0) := by
      have h4 := (ENNReal.continuous_pow 2).tendsto 0 |>.comp
        ((continuous_eNorm.tendsto (0 : L2G)).comp h1 |>.trans (by simp))
      simpa [Function.comp_def] using h4
    simpa using ENNReal.Tendsto.const_mul h3 (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine le_trans (le_of_eq ?_) (hbound ((w t : L2G) - (w t₀ : L2G)))
  refine lintegral_congr_ae ?_
  rw [map_sub]
  filter_upwards [ae_restrict_of_ae (hu t ht).1, ae_restrict_of_ae (hu t ht).2,
    ae_restrict_of_ae (hu t₀ ht₀).1, ae_restrict_of_ae (hu t₀ ht₀).2,
    ae_restrict_of_ae (Lp.coeFn_sub (w t : L2G) (w t₀ : L2G)),
    ae_restrict_of_ae (Lp.coeFn_sub (vel (w t)) (vel (w t₀))),
    ae_restrict_mem hΩ.measurableSet] with x h1 h2 h3 h4 h5 h6 hx
  rw [h5, h6, Pi.sub_apply, Pi.sub_apply, h1, h2, h3, h4]
  simp only [indicator_of_mem hx]

/-- A continuous integral solution with a smooth initial velocity is a classical solution. -/
theorem classical_of_mild (hSm : Smoothness_up_to_wall) {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω)
    {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {C : ℝ} {S N K}
    (hS : IsStokesFlow C Ω vel S N K) {w : ℝ → Xs Ω} {F : ℝ → L32}
    (hw : ContinuousOn w (Ico 0 1)) (hF : ContinuousOn F (Ico 0 1))
    (hFe : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(F t) =ᵐ[volume] pathSource vel (w t) (w t))
    (hmild : ∀ t ∈ Ico (0 : ℝ) 1, w t = S t (w 0) + ∫ s in (0 : ℝ)..t, K (t - s) (F s))
    {u₀ : E → E} (h₀ : IsNoSlipField Ω u₀) (hw₀ : ⇑(w 0 : L2G) =ᵐ[volume] Ω.indicator (grad u₀)) :
    ∃ (u : ℝ → E → E) (p : ℝ → E → ℝ), IsNoSlipSolution 1 1 Ω u₀ u p ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
        ⇑(vel (w t)) =ᵐ[volume] Ω.indicator (u t) := by
  obtain ⟨v, p, hv, hp, hmom, hdiv, hslip, hae⟩ := regular_glue hΩ.isOpen hΩ.isConnected
    fun b hb => regular_piece_exists hSm hΩ hvel hS hw hF hFe hmild hb
  let u : ℝ → E → E := fun t => if t = 0 then u₀ else v t
  have hu0 : u 0 = u₀ := ite_eq_left rfl
  have hu : ∀ t ∈ Ioo (0 : ℝ) 1, u t = v t := fun t ht => ite_eq_right ht.1.ne'
  have hrep : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
      ⇑(vel (w t)) =ᵐ[volume] Ω.indicator (u t) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hu0]
      obtain ⟨k, hk, hkv⟩ := noSlipField_mem hΩ hvel h₀
      have hwk : w 0 = k := Subtype.ext (Lp.ext (hw₀.trans hk.symm))
      exact ⟨hw₀, hwk ▸ hkv⟩
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h0, ht.2⟩
      rw [hu t ht']
      exact regular_identify hΩ hvel
        ⟨regular_slice hv ht', hdiv t ht', hslip t ht'⟩ (hae t ht')
  refine ⟨u, p, ⟨?_, hp, ?_, ?_, ?_, ?_, ?_⟩, hrep⟩
  · refine hv.congr fun z hz => ?_
    rw [hu z.1 hz.1]
  · intro t ht x hx
    have hs : (fun s => u s x) =ᶠ[𝓝 t] fun s => v s x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hu s hs]
    rw [hs.deriv_eq, hu t ht, one_smul]
    exact hmom t ht x hx
  · intro t ht x hx
    rw [hu t ht]
    exact hdiv t ht x hx
  · intro t ht x hx
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hu0]
      exact h₀.no_slip x hx
    · rw [hu t ⟨h0, ht.2⟩]
      exact hslip t ⟨h0, ht.2⟩ x hx
  · intro x _
    rw [hu0]
  · exact fun t₀ ht₀ => regular_continuous_h1 hΩ.isOpen hΩ.isBounded vel hw hrep ht₀

end NoSlip
