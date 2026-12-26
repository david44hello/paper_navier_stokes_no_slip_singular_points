-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FieldSpace
public import NoSlip.Parts
public import NoSlip.Flow
public import NoSlip.Evolution
public import NoSlip.Source
public import NoSlip.Weak.Path

/-!
# Classical solutions are integral solutions, and uniqueness

A classical no-slip solution gives a continuous path in the energy space that satisfies the
integral equation. Hence its velocity is determined by its initial velocity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The path of a classical solution in the energy space, and its integral equation. -/
theorem mild_of_classical {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {C : ℝ} {S N K} (hS : IsStokesFlow C Ω vel S N K) {u₀ : E → E}
    (h₀ : IsNoSlipField Ω u₀) {u : ℝ → E → E} {p : ℝ → E → ℝ}
    (h : IsNoSlipSolution 1 1 Ω u₀ u p) : ∃ (w : ℝ → Xs Ω) (F : ℝ → L32),
      ContinuousOn w (Ico 0 1) ∧ ContinuousOn F (Ico 0 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
        ⇑(vel (w t)) =ᵐ[volume] Ω.indicator (u t) ∧
        ⇑(F t) =ᵐ[volume] pathSource vel (w t) (w t)) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, w t = S t (w 0) + ∫ s in (0 : ℝ)..t, K (t - s) (F s) := by
  have hO := hΩ.isOpen
  obtain ⟨w, hw, hwu⟩ := weak_exists_path hΩ hvel h₀ h
  obtain ⟨Q, hQ⟩ := exists_sourceMap vel
  have hw' : ContinuousOn (fun s => (w s : L2G)) (Ico 0 1) :=
    continuous_subtypeVal.comp_continuousOn hw
  have hF : ContinuousOn (fun t => Q (w t) (w t)) (Ico 0 1) :=
    (Q.continuous.comp_continuousOn hw').clm_apply hw'
  have hall : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
      ⇑(vel (w t)) =ᵐ[volume] Ω.indicator (u t) ∧
      ⇑(Q (w t) (w t)) =ᵐ[volume] pathSource vel (w t) (w t) := fun t ht =>
    ⟨(hwu t ht).1, (hwu t ht).2, hQ _ _⟩
  refine ⟨w, fun t => Q (w t) (w t), hw, hF, hall, fun t ht => ?_⟩
  have hsub : Icc 0 t ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact (hS.weak_iff_mild hΩ.isBounded t w (fun s => Q (w s) (w s)) ht.1 (hw.mono hsub)
    (hF.mono hsub)).1 (fun φ hφ s hs => weak_formulation hO h hw hF hall hφ (hsub hs)) t
      ⟨ht.1, le_rfl⟩

/-- Two fields that are continuous on the closed domain and agree almost everywhere inside
agree on the closed domain. -/
theorem weak_eqOn_closure {Ω : Set E} (hΩ : IsOpen Ω) {a b : E → E}
    (ha : ContinuousOn a (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hab : Ω.indicator a =ᵐ[volume] Ω.indicator b) : EqOn a b (closure Ω) := by
  have h1 : a =ᵐ[volume.restrict Ω] b := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hab] with x hx hxΩ
    simpa [hxΩ] using hx
  have h2 : EqOn a b Ω := Measure.eqOn_open_of_ae_eq h1 hΩ (ha.mono subset_closure)
    (hb.mono subset_closure)
  exact h2.of_subset_closure ha hb subset_closure le_rfl

/-- Two classical no-slip solutions with the same smooth initial velocity have the same velocity on
`[0,1)` and the closed domain. -/
theorem classical_unique {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {C : ℝ} {S N K} (hS : IsStokesFlow C Ω vel S N K) {u₀ : E → E}
    (h₀ : IsNoSlipField Ω u₀) {u u' : ℝ → E → E} {p p' : ℝ → E → ℝ}
    (h : IsNoSlipSolution 1 1 Ω u₀ u p) (h' : IsNoSlipSolution 1 1 Ω u₀ u' p') :
    ∀ t ∈ Ico (0 : ℝ) 1, EqOn (u' t) (u t) (closure Ω) := by
  have hO := hΩ.isOpen
  obtain ⟨w, F, hw, -, hwF, hmild⟩ := mild_of_classical hΩ hvel hS h₀ h
  obtain ⟨w', F', hw', -, hwF', hmild'⟩ := mild_of_classical hΩ hvel hS h₀ h'
  obtain ⟨Q, hQ⟩ := exists_sourceMap vel
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hzero : w' 0 = w 0 := by
    refine Subtype.ext (Lp.ext ?_)
    have h1 := (hwF' 0 h00).1
    have h2 := (hwF 0 h00).1
    rw [weak_initial_grad hO h'] at h1
    rw [weak_initial_grad hO h] at h2
    exact h1.trans h2.symm
  -- the source map on the energy space of the domain
  let Q' : Xs Ω →L[ℝ] Xs Ω →L[ℝ] L32 := Q.bilinearComp (Xs Ω).subtypeL (Xs Ω).subtypeL
  have hsrc : ∀ (z : ℝ → Xs Ω) (Φ : ℝ → L32),
      (∀ s ∈ Ico (0 : ℝ) 1, ⇑(Φ s) =ᵐ[volume] pathSource vel (z s) (z s)) →
      ∀ t ∈ Ico (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, K (t - s) (Φ s)
        = ∫ s in (0 : ℝ)..t, K (t - s) (Q' (z s) (z s)) := by
    intro z Φ hΦ t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have : Φ s = Q' (z s) (z s) :=
      Lp.ext ((hΦ s ⟨hs.1, hs.2.trans_lt ht.2⟩).trans (hQ _ _).symm)
    simp only [this]
  have huniq := mild_unique (C := C) (K := K) (fun t ht => hS.K_norm t ht.1)
    (fun z => (hS.K_cont z).mono fun t ht => ht.1) Q' le_rfl (g := fun t => S t (w 0)) hw hw'
    (fun t ht => by
      rw [← hsrc w F (fun s hs => (hwF s hs).2.2) t ht]
      exact hmild t ht)
    (fun t ht => by
      rw [← hsrc w' F' (fun s hs => (hwF' s hs).2.2) t ht, ← hzero]
      exact hmild' t ht)
  intro t ht
  refine weak_eqOn_closure hO (weak_slice hO h₀ h' ht).smooth.continuousOn
    (weak_slice hO h₀ h ht).smooth.continuousOn ?_
  have h1 := (hwF t ht).2.1
  rw [huniq t ht] at h1
  exact (hwF' t ht).2.1.symm.trans h1

end NoSlip
