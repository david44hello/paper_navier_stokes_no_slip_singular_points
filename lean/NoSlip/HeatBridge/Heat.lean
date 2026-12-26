-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatBridge.Ops

/-!
# Derivatives of the heat flow, and integration by parts

The heat flow commutes with derivatives, the Laplacian of a solenoidal test field is a
solenoidal test field, and the pairing of two gradients is minus the pairing of the field with
the Laplacian.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Convolution
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

theorem bridge_gaussian_continuous (t : ℝ) : Continuous (gaussian t) := by
  unfold gaussian; fun_prop

theorem bridge_heat_conv {t : ℝ} (ht : 0 < t) (ψ : E → E) :
    heat t ψ = (gaussian t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ : E → E) := by
  funext x
  rw [convolution_lsmul_swap, heat, ite_eq_right (not_le.2 ht)]

/-- The heat flow commutes with partial derivatives. -/
theorem bridge_heat_partial (t : ℝ) {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (v x : E) : fderiv ℝ (heat t ψ) x v = heat t (fun y => fderiv ℝ ψ y v) x := by
  rcases le_or_gt t 0 with ht | ht
  · have h0 : ∀ φ : E → E, heat t φ = φ := fun φ => funext fun x => ite_eq_left ht
    rw [h0, h0]
  · have hl : LocallyIntegrable (gaussian t) volume :=
      (bridge_gaussian_continuous t).locallyIntegrable
    rw [bridge_heat_conv ht, bridge_heat_conv ht,
      (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hl
        (hψ.of_le (by exact_mod_cast le_top)) x).fderiv]
    exact convolution_precompR_apply _ hl (hc.fderiv (𝕜 := ℝ))
      (bridge_smooth_fderiv hψ).continuous x v

theorem bridge_partial_compact {ψ : E → E} (hc : HasCompactSupport ψ) (v : E) :
    HasCompactSupport (fun y => fderiv ℝ ψ y v) :=
  (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] E => L v) rfl

/-- The heat flow of a finite sum of continuous fields with compact support. -/
theorem bridge_heat_sum (t : ℝ) {ψ : Fin 3 → E → E} (hψ : ∀ i, Continuous (ψ i))
    (hc : ∀ i, HasCompactSupport (ψ i)) (x : E) :
    heat t (fun y => ∑ i, ψ i y) x = ∑ i, heat t (ψ i) x := by
  unfold heat
  split_ifs with ht
  · rfl
  · simp only [Finset.smul_sum]
    refine integral_finsetSum _ fun i _ => ?_
    exact (((bridge_gaussian_continuous t).comp (by fun_prop)).smul
      (hψ i)).integrable_of_hasCompactSupport ((hc i).smul_left)

/-- The heat flow commutes with the Laplacian. -/
theorem bridge_lap_heat (t : ℝ) {ψ : E → E} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (x : E) : lap (heat t ψ) x = heat t (lap ψ) x := by
  have h1 : ∀ i, (fun y => fderiv ℝ (heat t ψ) y (ee i)) = heat t (fun y => fderiv ℝ ψ y (ee i)) :=
    fun i => funext fun y => bridge_heat_partial t hψ hc (ee i) y
  have h2 : lap ψ = fun y => ∑ i, fderiv ℝ (fun z => fderiv ℝ ψ z (ee i)) y (ee i) := rfl
  rw [h2, bridge_heat_sum t
    (fun i => (bridge_smooth_partial (bridge_smooth_partial hψ (ee i)) (ee i)).continuous)
    (fun i => bridge_partial_compact (bridge_partial_compact hc (ee i)) (ee i))]
  simp only [lap, h1]
  exact Finset.sum_congr rfl fun i _ => bridge_heat_partial t (bridge_smooth_partial hψ (ee i))
    (bridge_partial_compact hc (ee i)) (ee i) x

/-- The Laplacian of a solenoidal test field is a solenoidal test field. -/
theorem bridge_lap_test {D : Set E} {ψ : E → E} (hψ : IsTestField D ψ) :
    IsTestField D (lap ψ) := by
  have hs : tsupport (lap ψ) ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
    by_contra h
    refine hx ?_
    rw [bridge_lap_eq hψ.smooth, image_eq_zero_of_notMem_tsupport
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h'))), map_zero]
  refine ⟨bridge_lap_smooth hψ.smooth, hψ.compact.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hψ.support, fun x => ?_⟩
  have hp : ∀ j, ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z (ee j)) := fun j =>
    bridge_smooth_partial hψ.smooth (ee j)
  have hq : ∀ j : Fin 3, ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z (ee j) j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hp j)
  have h1 : ∀ i j : Fin 3, (fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (ee j)) y (ee i))
      x (ee i)) j = fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y (ee i))
      x (ee i) := by
    intro i j
    have e1 : ∀ y, fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y (ee i)
        = (fderiv ℝ (fun z => fderiv ℝ ψ z (ee j)) y (ee i)) j := fun y =>
      bridge_fderiv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) (hp j) y (ee i)
    simp only [e1]
    exact (bridge_fderiv_clm (EuclideanSpace.proj (𝕜 := ℝ) j)
      (bridge_smooth_partial (hp j) (ee i)) x (ee i)).symm
  have h2 : ∀ i : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ
      (fun z => fderiv ℝ ψ z (ee j) j) y (ee i)) x (ee i) = 0 := by
    intro i
    have e2 : ∀ y, ∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y (ee i) = 0 := by
      intro y
      have e3 : fderiv ℝ (fun z => ∑ j : Fin 3, fderiv ℝ ψ z (ee j) j) y
          = ∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y :=
        fderiv_fun_sum fun j _ => bridge_smooth_diff (hq j) y
      have e4 : (fun z => ∑ j : Fin 3, fderiv ℝ ψ z (ee j) j) = fun _ => (0 : ℝ) :=
        funext hψ.div_free
      rw [e4, fderiv_fun_const] at e3
      have := congrArg (fun T : E →L[ℝ] ℝ => T (ee i)) e3
      simpa using this.symm
    have e5 : fderiv ℝ (fun y => ∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y (ee i)) x
        = ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y (ee i)) x :=
      fderiv_fun_sum fun j _ => bridge_smooth_diff (bridge_smooth_partial (hq j) (ee i)) x
    rw [show (fun y => ∑ j : Fin 3, fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y (ee i))
      = fun _ => (0 : ℝ) from funext e2, fderiv_fun_const] at e5
    have := congrArg (fun T : E →L[ℝ] ℝ => T (ee i)) e5
    simpa using this.symm
  have h3 : ∀ j : Fin 3, (fderiv ℝ (lap ψ) x (ee j)) j = ∑ i : Fin 3, fderiv ℝ (fun y =>
      fderiv ℝ (fun z => fderiv ℝ ψ z (ee j) j) y (ee i)) x (ee i) := by
    intro j
    rw [← bridge_lap_partial hψ.smooth]
    simp only [← h1, lap]
    simp
  simp only [divg, h3]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => h2 i

/-- Integration by parts for a field with compact support. -/
theorem bridge_parts {φ u : E → E} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hu : ContDiff ℝ ∞ u) :
    ∫ x, inner ℝ (grad φ x) (grad u x) = - ∫ x, inner ℝ (φ x) (lap u x) := by
  have c1 : ∀ i, Continuous (fun x => fderiv ℝ φ x (ee i)) := fun i =>
    (bridge_smooth_partial hφ (ee i)).continuous
  have c2 : ∀ i, Continuous (fun x => fderiv ℝ u x (ee i)) := fun i =>
    (bridge_smooth_partial hu (ee i)).continuous
  have c3 : ∀ i, Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)) :=
    fun i => (bridge_smooth_partial (bridge_smooth_partial hu (ee i)) (ee i)).continuous
  have i1 : ∀ i, Integrable (fun x => inner ℝ (fderiv ℝ φ x (ee i)) (fderiv ℝ u x (ee i)))
      volume := fun i => ((c1 i).inner (c2 i)).integrable_of_hasCompactSupport
    ((bridge_partial_compact hc (ee i)).mono fun x hx h => hx (by simp only [h, inner_zero_left]))
  have i2 : ∀ i, Integrable (fun x => inner ℝ (φ x)
      (fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i))) volume := fun i =>
    (hφ.continuous.inner (c3 i)).integrable_of_hasCompactSupport
      (hc.mono fun x hx h => hx (by simp only [h, inner_zero_left]))
  have i3 : ∀ i, Integrable (fun x => inner ℝ (φ x) (fderiv ℝ u x (ee i))) volume := fun i =>
    (hφ.continuous.inner (c2 i)).integrable_of_hasCompactSupport
      (hc.mono fun x hx h => hx (by simp only [h, inner_zero_left]))
  have h1 : ∀ i, ∫ x, inner ℝ (φ x) (fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i))
      = - ∫ x, inner ℝ (fderiv ℝ φ x (ee i)) (fderiv ℝ u x (ee i)) := fun i =>
    integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (B := innerSL ℝ)
      (f' := fderiv ℝ φ) (i1 i) (i2 i) (i3 i)
      (fun x _ => (bridge_smooth_diff hφ x).hasFDerivAt)
      (fun x _ => (bridge_smooth_diff (bridge_smooth_partial hu (ee i)) x).hasFDerivAt)
  have h2 : ∀ x, inner ℝ (grad φ x) (grad u x)
      = ∑ i, inner ℝ (fderiv ℝ φ x (ee i)) (fderiv ℝ u x (ee i)) := fun x => by
    rw [PiLp.inner_apply]; rfl
  have h3 : ∀ x, inner ℝ (φ x) (lap u x)
      = ∑ i, inner ℝ (φ x) (fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)) := fun x =>
    inner_sum _ _ _
  simp only [h2, h3]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  simp only [h1, Finset.sum_neg_distrib, neg_neg]

end NoSlip
