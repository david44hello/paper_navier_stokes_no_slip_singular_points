-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pulse.Field
public import NoSlip.Pulse.Time

/-!
# The path of the localized field

The potential with frozen negative times, the joint continuity of its truncated curl, and the
time derivative of the truncated curl.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The space derivative of a time derivative is the time derivative of the space derivative. -/
theorem pulse_deriv_fderiv {Φ Ψ : ℝ → E → H} (hΦ : pulse_JC 1 Φ) (hΨ : pulse_JC 1 Ψ)
    (hd : ∀ s, 0 ≤ s → ∀ x, HasDerivWithinAt (fun r => Φ r x) (Ψ s x) (Ici 0) s) {t : ℝ}
    (ht : 0 ≤ t) (x : E) : HasDerivWithinAt (fun r => fderiv ℝ (Φ r) x) (fderiv ℝ (Ψ t) x) (Ici 0) t := by
  have hΨc : ∀ z, Continuous fun r => Ψ r z := fun z =>
    hΨ.1.comp (continuous_id.prodMk continuous_const)
  have hDc : Continuous fun z : ℝ × E => fderiv ℝ (Ψ z.1) z.2 := hΨ.2.2
  have hint : ∀ s, 0 ≤ s → ∀ z, Φ s z = Φ 0 z + ∫ r in (0 : ℝ)..s, Ψ r z := by
    intro s hs z
    have h1 : ∀ r ∈ Icc 0 s, HasDerivWithinAt (fun r => Φ r z) (Ψ r z) (Icc 0 s) r :=
      fun r hr => (hd r hr.1 z).mono Icc_subset_Ici_self
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
      (fun r hr => (h1 r hr).continuousWithinAt)
      (fun r hr => (h1 r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
      ((hΨc z).intervalIntegrable _ _)
    rw [this]; abel
  have hfd : ∀ s, 0 ≤ s → fderiv ℝ (Φ s) x
      = fderiv ℝ (Φ 0) x + ∫ r in (0 : ℝ)..s, fderiv ℝ (Ψ r) x := by
    intro s hs
    obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ Icc 0 s ×ˢ closedBall x 1, ‖fderiv ℝ (Ψ p.1) p.2‖ ≤ M :=
      (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn hDc.continuousOn
    have h1 : HasFDerivAt (fun z => ∫ r in (0 : ℝ)..s, Ψ r z)
        (∫ r in (0 : ℝ)..s, fderiv ℝ (Ψ r) x) x := by
      refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun z r => Ψ r z) (F' := fun z r => fderiv ℝ (Ψ r) z) (bound := fun _ => M)
        (ball_mem_nhds x one_pos) (Eventually.of_forall fun z =>
          (hΨc z).aestronglyMeasurable) ((hΨc x).intervalIntegrable _ _)
        (hDc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun r hr z hz => ?_) (by simp)
        (Eventually.of_forall fun r _ z _ => (hΨ.2.1 r z).hasFDerivAt))
      rw [uIoc_of_le hs] at hr
      exact hM (r, z) ⟨⟨hr.1.le, hr.2⟩, ball_subset_closedBall hz⟩
    have h2 : Φ s = fun z => Φ 0 z + ∫ r in (0 : ℝ)..s, Ψ r z := funext (hint s hs)
    rw [h2]
    exact ((hΦ.2.1 0 x).hasFDerivAt.add h1).fderiv
  have hDc' : Continuous fun r => fderiv ℝ (Ψ r) x :=
    hDc.comp (continuous_id.prodMk continuous_const)
  have h3 : HasDerivAt (fun s => fderiv ℝ (Φ 0) x + ∫ r in (0 : ℝ)..s, fderiv ℝ (Ψ r) x)
      (fderiv ℝ (Ψ t) x) t :=
    (hDc'.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  exact h3.hasDerivWithinAt.congr (fun s hs => hfd s hs) (hfd t ht)

section Pot

variable {C : ℝ} {f : E → E} {A : ℝ → E → E}

/-- The potential with frozen negative times. -/
def pulse_B (A : ℝ → E → E) (s : ℝ) : E → E := A (max s 0)

theorem pulse_B_eq (A : ℝ → E → E) {s : ℝ} (hs : 0 ≤ s) : pulse_B A s = A s := by
  rw [pulse_B, max_eq_left hs]

theorem pulse_B_smooth (hA : IsHeatPotential C f A) (s : ℝ) : ContDiff ℝ ∞ (pulse_B A s) :=
  hA.smooth _ (le_max_right _ _)

theorem pulse_B_JC (hA : IsHeatPotential C f A) (n : ℕ) : pulse_JC n (pulse_B A) := by
  refine pulse_JC_of_joint n (pulse_B_smooth hA) fun m => ?_
  have h1 : Continuous fun z : ℝ × E => (max z.1 0, z.2) :=
    (continuous_fst.max continuous_const).prodMk continuous_snd
  exact (hA.joint m).comp_continuous h1 fun z => ⟨le_max_right _ _, mem_univ _⟩

theorem pulse_B_deriv (hA : IsHeatPotential C f A) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    HasDerivWithinAt (fun r => pulse_B A r x) (lap (pulse_B A s) x) (Ici 0) s := by
  rw [pulse_B_eq A hs]
  exact (hA.heat_eq s hs x).congr (fun r hr => by rw [pulse_B_eq A hr]) (by rw [pulse_B_eq A hs])

/-- The time derivative of the localized field. -/
def pulse_Vt (A : ℝ → E → E) (y : E) (ρ s : ℝ) : E → E :=
  curl fun x => pulse_chi y ρ x • lap (pulse_B A s) x

theorem pulse_V_JC (hA : IsHeatPotential C f A) (y : E) (ρ : ℝ) (n : ℕ) :
    pulse_JC n fun s => pulse_V (pulse_B A s) y ρ :=
  pulse_JC_curl (pulse_JC_smul (pulse_chi_smooth y ρ) (pulse_B_JC hA (n + 1)))

theorem pulse_Vt_JC (hA : IsHeatPotential C f A) (y : E) (ρ : ℝ) (n : ℕ) :
    pulse_JC n fun s => pulse_Vt A y ρ s :=
  pulse_JC_curl (pulse_JC_smul (pulse_chi_smooth y ρ)
    (pulse_JC_lap (pulse_B_smooth hA) (pulse_B_JC hA (n + 1 + 2))))

theorem pulse_V_deriv (hA : IsHeatPotential C f A) (y : E) (ρ : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    HasDerivWithinAt (fun r => pulse_V (pulse_B A r) y ρ x) (pulse_Vt A y ρ s x) (Ici 0) s := by
  have h := pulse_deriv_fderiv (Φ := fun s x => pulse_chi y ρ x • pulse_B A s x)
    (Ψ := fun s x => pulse_chi y ρ x • lap (pulse_B A s) x)
    (pulse_JC_smul (pulse_chi_smooth y ρ) (pulse_B_JC hA 1))
    (pulse_JC_smul (pulse_chi_smooth y ρ) (pulse_JC_lap (pulse_B_smooth hA) (pulse_B_JC hA 3)))
    (fun s hs x => (pulse_B_deriv hA hs x).const_smul (pulse_chi y ρ x)) hs x
  exact pulse_curlL.hasFDerivAt.comp_hasDerivWithinAt s h

/-- The decay of the potential in the form used for products. -/
theorem pulse_pot_dec (hA : IsHeatPotential C f A) {y : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : tsupport f ⊆ closedBall y ρ) {s : ℝ} (hs : 0 ≤ s) {x : E} (hx : 2 * ρ ≤ ‖x - y‖) :
    pulse_Dec 2 2 (C * ∫ z, ‖f z‖) ‖x - y‖ (A s) x := by
  obtain ⟨h0, h1, h2⟩ := hA.decay y ρ hρ hf s hs x hx
  intro j hj
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    calc _ ≤ _ := h0
      _ = _ := by ring
  · calc _ ≤ _ := h1
      _ = _ := by ring
  · calc _ ≤ _ := h2
      _ = _ := by ring

end Pot

end NoSlip
