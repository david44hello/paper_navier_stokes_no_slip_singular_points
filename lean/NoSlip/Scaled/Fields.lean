-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Solenoidal test fields: sums, translates, gradients and their classes

Elementary facts used in the proof of Proposition 4.1.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The gradient of a translate. -/
theorem scaled_grad_translate (f : E → E) (y x : E) :
    grad (fun z => f (z - y)) x = grad f (x - y) := by
  unfold grad
  rw [fderiv_comp_sub]

/-- The gradient of a sum. -/
theorem scaled_grad_add {f g : E → E} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : grad (fun z => f z + g z) x = grad f x + grad g x := by
  unfold grad
  rw [fderiv_fun_add hf hg]
  ext i : 1
  simp

/-- The gradient of a finite sum. -/
theorem scaled_grad_sum {ι : Type*} (s : Finset ι) {f : ι → E → E} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    grad (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, grad (f i) x := by
  unfold grad
  rw [fderiv_fun_sum hf]
  ext i : 1
  simp

/-- The divergence of a translate. -/
theorem scaled_divg_translate (f : E → E) (y x : E) :
    divg (fun z => f (z - y)) x = divg f (x - y) := by
  unfold divg
  rw [fderiv_comp_sub]

/-- The divergence of a sum. -/
theorem scaled_divg_add {f g : E → E} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : divg (fun z => f z + g z) x = divg f x + divg g x := by
  unfold divg
  rw [fderiv_fun_add hf hg, ← Finset.sum_add_distrib]
  simp

/-- The divergence of a finite sum. -/
theorem scaled_divg_sum {ι : Type*} (s : Finset ι) {f : ι → E → E} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    divg (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, divg (f i) x := by
  unfold divg
  rw [fderiv_fun_sum hf, Finset.sum_comm]
  simp

/-- The gradient vanishes off the closed support. -/
theorem scaled_grad_eq_zero {f : E → E} {x : E} (hx : x ∉ tsupport f) : grad f x = 0 := by
  have h : fderiv ℝ f x = 0 := by
    by_contra hne
    exact hx (support_fderiv_subset ℝ hne)
  unfold grad
  rw [h]
  ext i : 1
  simp

/-- The gradient of a smooth field is continuous. -/
theorem scaled_grad_continuous {f : E → E} (hf : ContDiff ℝ ∞ f) : Continuous (grad f) := by
  unfold grad
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem scaled_testField_mono {D D' : Set E} {φ : E → E} (h : IsTestField D φ) (hD : D ⊆ D') :
    IsTestField D' φ :=
  ⟨h.smooth, h.compact, h.support.trans hD, h.div_free⟩

theorem scaled_testField_add {D : Set E} {φ ψ : E → E} (h : IsTestField D φ)
    (h' : IsTestField D ψ) : IsTestField D (fun x => φ x + ψ x) where
  smooth := h.smooth.add h'.smooth
  compact := h.compact.add h'.compact
  support := (tsupport_add φ ψ).trans (union_subset h.support h'.support)
  div_free x := by
    rw [scaled_divg_add (h.smooth.differentiable (by simp) x)
      (h'.smooth.differentiable (by simp) x), h.div_free, h'.div_free, add_zero]

/-- The closed support of a translate. -/
theorem scaled_tsupport_translate (φ : E → E) (y : E) :
    tsupport (fun x => φ (x - y)) = (fun x => x - y) ⁻¹' tsupport φ :=
  (tsupport_comp_eq_preimage φ (Homeomorph.subRight y))

theorem scaled_testField_translate {D D' : Set E} {φ : E → E} (h : IsTestField D φ) (y : E)
    (hD : ∀ x, x - y ∈ D → x ∈ D') : IsTestField D' (fun x => φ (x - y)) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  compact := h.compact.comp_homeomorph (Homeomorph.subRight y)
  support := by
    rw [scaled_tsupport_translate]
    exact fun x hx => hD x (h.support hx)
  div_free x := by rw [scaled_divg_translate, h.div_free]

theorem scaled_testField_memLp {D : Set E} {φ : E → E} (h : IsTestField D φ) (q : ℝ≥0∞) :
    MemLp φ q (volume : Measure E) :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

theorem scaled_grad_hasCompactSupport {φ : E → E} (h : HasCompactSupport φ) :
    HasCompactSupport (grad φ) :=
  h.mono' fun x hx => by
    by_contra hne
    exact hx (scaled_grad_eq_zero hne)

theorem scaled_testField_memLp_grad {D : Set E} {φ : E → E} (h : IsTestField D φ) (q : ℝ≥0∞) :
    MemLp (grad φ) q (volume : Measure E) :=
  (scaled_grad_continuous h.smooth).memLp_of_hasCompactSupport
    (scaled_grad_hasCompactSupport h.compact)

/-- The velocity of a sum of gradients of test fields and an element of the energy space. -/
theorem scaled_vel_sum {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {N : ℕ}
    {φ : Fin N → E → E} (hφ : ∀ j, IsTestField univ (φ j)) {w v : L2G}
    (h : ⇑w =ᵐ[volume] fun x => ∑ j, grad (φ j) x + v x) :
    ⇑(vel w) =ᵐ[volume] fun x => ∑ j, φ j x + vel v x := by
  have hw : w = ∑ j, (scaled_testField_memLp_grad (hφ j) 2).toLp + v := by
    refine Lp.ext (h.trans ?_)
    have h1 : ∀ᵐ x ∂(volume : Measure E), ∀ j,
        ((scaled_testField_memLp_grad (hφ j) 2).toLp : L2G) x = grad (φ j) x :=
      ae_all_iff.2 fun j => (scaled_testField_memLp_grad (hφ j) 2).coeFn_toLp
    filter_upwards [h1, Lp.coeFn_add (∑ j, (scaled_testField_memLp_grad (hφ j) 2).toLp) v,
      Lp.coeFn_fun_finsetSum Finset.univ fun j => (scaled_testField_memLp_grad (hφ j) 2).toLp]
      with x h1 h2 h3
    rw [h2, Pi.add_apply, h3]
    simp [h1]
  have h1 : ∀ᵐ x ∂(volume : Measure E), ∀ j,
      vel ((scaled_testField_memLp_grad (hφ j) 2).toLp) x = φ j x :=
    ae_all_iff.2 fun j => hvel.1 _ (hφ j) _ (scaled_testField_memLp_grad (hφ j) 2).coeFn_toLp
  rw [hw, map_add, map_sum]
  filter_upwards [h1, Lp.coeFn_add (∑ j, vel (scaled_testField_memLp_grad (hφ j) 2).toLp) (vel v),
    Lp.coeFn_fun_finsetSum Finset.univ fun j => vel (scaled_testField_memLp_grad (hφ j) 2).toLp]
    with x h1 h2 h3
  rw [h2, Pi.add_apply, h3]
  simp [h1]

end NoSlip
