-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pulse.Compare
public import NoSlip.HeatPotential

/-!
# The error of the initial projection

In the proof of Lemma 2.2 the localized field at time zero is compared in `L²` with the projection
of the data onto the solenoidal fields of the domain. The main theorem does not use this bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- A square integrable field whose pairings with all solenoidal test fields of `D` vanish is
orthogonal to `L²_σ(D)`. -/
theorem pulse_mem_Hs_orthogonal {D : Set E} (g : L2)
    (h : ∀ φ, IsTestField D φ → ∫ x, inner ℝ (g x) (φ x) = 0) : g ∈ (Hs D)ᗮ := by
  have h1 : Hs D ≤ LinearMap.ker (innerSL ℝ g).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (innerSL ℝ g).isClosed_ker
    rintro a ⟨φ, hφ, ha⟩
    change inner ℝ g a = 0
    rw [L2.inner_def, ← h φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [ha] with x hx
    rw [hx]
  exact (Submodule.mem_orthogonal' _ _).2 fun a ha => h1 ha

/-- The localized field at time zero and the projection `P_D f` of the data differ in `L²` by at
most `C ρ^(-3/2)` times the integral of `|f|`. The constant does not depend on the open set. -/
theorem pulse_init_projection : ∃ C : ℝ, 0 < C ∧ ∀ {CA : ℝ} {f : E → E} {A : ℝ → E → E}
    (_ : 0 ≤ CA) (_ : ContDiff ℝ ∞ f) (_ : IsHeatPotential CA f A) {D : Set E} {y : E} {ρ : ℝ}
    (_ : 0 < ρ) (_ : closedBall y (3 * ρ) ⊆ D) (_ : tsupport f ⊆ closedBall y ρ) (a a₀ : L2),
    ⇑a =ᵐ[volume] pulse_V (A 0) y ρ → ⇑a₀ =ᵐ[volume] f →
    ‖a - (Hs D).starProjection a₀‖ ≤ C * ρ ^ (-(3 / 2) : ℝ) * (CA * ∫ z, ‖f z‖) := by
  obtain ⟨C, hC, herr⟩ := pulse_errors
  refine ⟨C, hC, ?_⟩
  intro CA f A hCA hfs hA D y ρ hρ hD hf a a₀ ha ha₀
  have hM : 0 ≤ CA * ∫ z, ‖f z‖ := mul_nonneg hCA (integral_nonneg fun _ => norm_nonneg _)
  have hA0 := hA.smooth 0 le_rfl
  have h1 := (herr (A 0) y ρ _ hA0 hρ hM fun x hx => pulse_pot_dec hA hρ hf le_rfl hx).1
  have hmem : MemLp (fun x => pulse_V (A 0) y ρ x - curl (A 0) x) 2 (volume : Measure E) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h1.trans_lt ENNReal.ofReal_lt_top)
  set d : L2 := hmem.toLp _
  have hd : ⇑d =ᵐ[volume] fun x => pulse_V (A 0) y ρ x - curl (A 0) x := hmem.coeFn_toLp
  have hz : (Hs D).starProjection (a - d - a₀) = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 (pulse_mem_Hs_orthogonal _ fun φ hφ => ?_)
    have h2 : (fun x => inner ℝ ((a - d - a₀ : L2) x) (φ x))
        =ᵐ[volume] fun x => inner ℝ (curl (A 0) x) (φ x) - inner ℝ (f x) (φ x) := by
      filter_upwards [Lp.coeFn_sub (a - d) a₀, Lp.coeFn_sub a d, ha, ha₀, hd] with x h2 h3 h4 h5 h6
      rw [h2, Pi.sub_apply, h3, Pi.sub_apply, h4, h5, h6, sub_sub_cancel, inner_sub_left]
    rw [integral_congr_ae h2, integral_sub
      (pulse_inner_integrable (pulse_contDiff_curl hA0).continuous hφ.smooth.continuous hφ.compact)
      (pulse_inner_integrable hfs.continuous hφ.smooth.continuous hφ.compact),
      hA.initial φ (pulse_test_univ hφ), sub_self]
  have haD : (Hs D).starProjection a = a := Submodule.starProjection_eq_self_iff.2
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, pulse_V_test hA0 hρ hD, ha⟩))
  have h3 : a - (Hs D).starProjection a₀ = (Hs D).starProjection d := by
    rw [map_sub, map_sub, haD] at hz
    rw [← sub_eq_zero, ← hz]; abel
  rw [h3]
  calc _ ≤ ‖(Hs D).starProjection‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖d‖ := by gcongr; exact Submodule.starProjection_norm_le _
    _ = ‖d‖ := one_mul _
    _ ≤ _ := pulse_norm_of_eLpNorm hd (by positivity) h1

/-- The bound `‖V(0) f - P_D f‖₂ ≤ C R^(-3/2) ‖f‖₁` from the proof of Lemma 2.2, for smooth `f`
with support in the closed ball of radius `R` about `y`. Here `V(0) f` is the curl of the truncated
vector potential at time zero, a solenoidal test field of `D`. The constant and the potentials do
not depend on the set `D`, the center or the radius. -/
theorem exists_initial_projection_bound : ∃ (C : ℝ) (Pot : (E → E) → ℝ → E → E), 0 < C ∧
    ∀ f : E → E, ContDiff ℝ ∞ f → HasCompactSupport f → IsHeatPotential C f (Pot f) ∧
      ∀ (D : Set E) (y : E) (R : ℝ), 0 < R → closedBall y (3 * R) ⊆ D →
        tsupport f ⊆ closedBall y R → IsTestField D (pulse_V (Pot f 0) y R) ∧
          ∀ a a₀ : L2, ⇑a =ᵐ[volume] pulse_V (Pot f 0) y R → ⇑a₀ =ᵐ[volume] f →
            ‖a - (Hs D).starProjection a₀‖ ≤ C * R ^ (-(3 / 2) : ℝ) * ∫ z, ‖f z‖ := by
  obtain ⟨CA, Pot, hCA, hPot, -⟩ := exists_heatPotential
  obtain ⟨C, hC, hbound⟩ := pulse_init_projection
  refine ⟨CA + C * CA, Pot, by positivity, fun f hf hfc => ⟨?_, ?_⟩⟩
  · have hA := hPot f hf hfc
    have hI : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun _ => norm_nonneg _
    have hle : CA ≤ CA + C * CA := le_add_of_nonneg_right (by positivity)
    refine ⟨hA.smooth, hA.joint, hA.heat_eq, hA.initial, hA.solenoidal, ?_⟩
    intro y R hR hs t ht x hx
    obtain ⟨h0, h1, h2⟩ := hA.decay y R hR hs t ht x hx
    exact ⟨h0.trans (by gcongr), h1.trans (by gcongr), h2.trans (by gcongr)⟩
  · intro D y R hR hD hs
    have hA := hPot f hf hfc
    have hI : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun _ => norm_nonneg _
    refine ⟨pulse_V_test (hA.smooth 0 le_rfl) hR hD, fun a a₀ ha ha₀ => ?_⟩
    refine (hbound hCA.le hf hA hR hD hs a a₀ ha ha₀).trans ?_
    have hP : 0 ≤ R ^ (-(3 / 2) : ℝ) := by positivity
    calc _ = C * CA * R ^ (-(3 / 2) : ℝ) * ∫ z, ‖f z‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hCA.le

end NoSlip
