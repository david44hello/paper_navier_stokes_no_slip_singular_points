-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.HeatPotential.Decay
public import NoSlip.HeatPotential.Curl

/-!
# The vector potential of the projected heat flow (Lemma 2.2, first part)

For a smooth compactly supported field `f` the field `A(t) = curl (-Δ)⁻¹ e^{tΔ} f`, its heat
equation, its relation to the solenoidal projection, and its pointwise decay away from the
support of `f`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- `A` is the vector potential of the projected heat flow of `f`, with decay constant `C`. -/
structure IsHeatPotential (C : ℝ) (f : E → E) (A : ℝ → E → E) : Prop where
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (A t)
  /-- all space derivatives are jointly continuous, time zero included -/
  joint : ∀ n : ℕ, ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ n (A z.1) z.2) (Ici 0 ×ˢ univ)
  heat_eq : ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => A s x) (lap (A t) x) (Ici 0) t
  /-- at time zero the curl of `A` and `f` have the same pairings with solenoidal test fields -/
  initial : ∀ ψ, IsTestField univ ψ → ∫ x, inner ℝ (curl (A 0) x) (ψ x) = ∫ x, inner ℝ (f x) (ψ x)
  /-- for solenoidal `f` the curl of `A` is the heat flow of `f` -/
  solenoidal : (∀ x, divg f x = 0) → ∀ t, 0 ≤ t → ∀ x, curl (A t) x = heat t f x
  /-- the decay away from the support, with the integral of `f` -/
  decay : ∀ (y : E) (R : ℝ), 0 < R → tsupport f ⊆ closedBall y R → ∀ t, 0 ≤ t → ∀ x,
    2 * R ≤ ‖x - y‖ → ‖A t x‖ ≤ C * ‖x - y‖⁻¹ ^ 2 * (∫ z, ‖f z‖) ∧
      ‖iteratedFDeriv ℝ 1 (A t) x‖ ≤ C * ‖x - y‖⁻¹ ^ 3 * (∫ z, ‖f z‖) ∧
      ‖iteratedFDeriv ℝ 2 (A t) x‖ ≤ C * ‖x - y‖⁻¹ ^ 4 * ∫ z, ‖f z‖

/-- The decay of the curl of the time integral, for each order of derivative. -/
theorem heatPot_curl_decay {f : E → E} (hf : heatPot_Test f) {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (x : E) : ‖iteratedFDeriv ℝ k (heatPot_newton (curl f) t) x‖ ≤
      ‖heatPot_curlL‖ * ‖iteratedFDeriv ℝ (k + 1) (heatPot_newton f t) x‖ := by
  rw [show heatPot_newton (curl f) t = fun x => heatPot_curlL (fderiv ℝ (heatPot_newton f t) x)
    from funext fun x => (heatPot_curl_newton hf ht x).symm, ← norm_iteratedFDeriv_fderiv]
  exact heatPot_curlL.norm_iteratedFDeriv_comp_left
    ((heatPot_newton_contDiff hf ht).fderiv_right (m := ∞) (by simp)).contDiffAt
    (by exact_mod_cast le_top)

/-- The vector potential exists for every smooth compactly supported field, linearly in the
field and with one decay constant. -/
theorem exists_heatPotential : ∃ (C : ℝ) (Pot : (E → E) → ℝ → E → E), 0 < C ∧
    (∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → IsHeatPotential C f (Pot f)) ∧
    ∀ (c : ℝ) (f g : E → E), ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g →
      HasCompactSupport g → ∀ t, 0 ≤ t → Pot (c • f + g) t = c • Pot f t + Pot g t := by
  obtain ⟨C₁, hC₁, h₁⟩ := heatPot_newton_decay (F := E) 1
  obtain ⟨C₂, hC₂, h₂⟩ := heatPot_newton_decay (F := E) 2
  obtain ⟨C₃, hC₃, h₃⟩ := heatPot_newton_decay (F := E) 3
  set L := ‖heatPot_curlL‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg heatPot_curlL
  refine ⟨L * (C₁ + C₂ + C₃) + 1, fun f => heatPot_newton (curl f), by positivity, ?_, ?_⟩
  · intro f hs hc
    have hf : heatPot_Test f := ⟨hs, hc⟩
    refine ⟨fun t ht => heatPot_newton_contDiff hf.curl ht,
      fun n => heatPot_newton_joint n hf.curl, fun t ht x => ?_, fun ψ hψ => ?_,
      fun hdiv t ht x => ?_, fun y R hR hsupp t ht x hx => ?_⟩
    · have h := heatPot_newton_lap hf.curl ht x
      change lap (heatPot_newton (curl f) t) x = _ at h
      rw [h, heatPot_newton_of_lap hf.curl ht]
      exact heatPot_newton_hasDerivWithinAt hf.curl ht x
    · have hP := heatPot_newton_contDiff hf.divg le_rfl
      have hψc := hψ.smooth.continuous
      have hi : ∀ g : E → E, Continuous g →
          Integrable (fun x => inner ℝ (g x) (ψ x)) (volume : Measure E) := fun g hg =>
        (hg.inner hψc).integrable_of_hasCompactSupport
          (hψ.compact.mono fun x hx h0 => hx (by simp [h0]))
      have hgc : Continuous (heatPot_gradS (heatPot_newton (divg f) 0)) :=
        heatPot_gradL.continuous.comp (hP.continuous_fderiv (by simp))
      simp only [heatPot_curl_potential hf le_rfl, heatPot_flow_zero, inner_add_left]
      rw [integral_add (hi _ hgc) (hi f hs.continuous), heatPot_gradS_orthogonal hP hψ, zero_add]
    · have h0 : heatPot_newton (divg f) t = 0 := by
        funext z
        simp [heatPot_newton, heatPot_flow, hdiv]
      rw [heatPot_curl_potential hf ht, h0, heatPot_flow_eq_heat ht]
      ext i
      simp [heatPot_gradS]
    · have hI : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun z => norm_nonneg _
      have hmain : ∀ (k : ℕ) (C : ℝ), C ≤ C₁ + C₂ + C₃ →
          ‖iteratedFDeriv ℝ (k + 1) (heatPot_newton f t) x‖ ≤
            C * ‖x - y‖⁻¹ ^ (k + 1 + 1) * ∫ z, ‖f z‖ →
          ‖iteratedFDeriv ℝ k (heatPot_newton (curl f) t) x‖ ≤
            (L * (C₁ + C₂ + C₃) + 1) * ‖x - y‖⁻¹ ^ (k + 2) * ∫ z, ‖f z‖ := by
        intro k C hC h
        calc ‖iteratedFDeriv ℝ k (heatPot_newton (curl f) t) x‖
            ≤ L * (C * ‖x - y‖⁻¹ ^ (k + 1 + 1) * ∫ z, ‖f z‖) :=
              (heatPot_curl_decay hf ht k x).trans (by gcongr)
          _ = L * C * (‖x - y‖⁻¹ ^ (k + 2) * ∫ z, ‖f z‖) := by ring
          _ ≤ (L * (C₁ + C₂ + C₃) + 1) * (‖x - y‖⁻¹ ^ (k + 2) * ∫ z, ‖f z‖) := by
              gcongr
              nlinarith [mul_le_mul_of_nonneg_left hC hL0]
          _ = _ := by ring
      refine ⟨?_, ?_, ?_⟩
      · have h := hmain 0 C₁ (by linarith) (h₁ f hf y R hR hsupp t ht x hx)
        rwa [norm_iteratedFDeriv_zero] at h
      · exact hmain 1 C₂ (by linarith) (h₂ f hf y R hR hsupp t ht x hx)
      · exact hmain 2 C₃ (by linarith) (h₃ f hf y R hR hsupp t ht x hx)
  · intro c f g hf hfc hg hgc t ht
    have hF : heatPot_Test f := ⟨hf, hfc⟩
    have hG : heatPot_Test g := ⟨hg, hgc⟩
    have hcurl : curl (c • f + g) = fun x => c • curl f x + curl g x := by
      funext x
      have h := (((hf.differentiable (by simp) x).hasFDerivAt.const_smul c).add
        (hg.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [heatPot_curl_eq, heatPot_curl_eq, heatPot_curl_eq, h, map_add, map_smul]
    funext x
    simp only [hcurl, Pi.add_apply, Pi.smul_apply]
    rw [heatPot_newton_add (hF.curl.const_smul c) hG.curl ht]
    congr 1
    exact heatPot_newton_clm hF.curl (c • ContinuousLinearMap.id ℝ E) ht x

end NoSlip
