-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Wall.Pointwise

/-!
# The local energy equality up to the wall
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace NoSlip

/-- A classical flow with viscosity one on an open time interval, smooth up to the wall and
zero on the wall. -/
structure wall_IsFlow (a b : ℝ) (Ω : Set E) (u : ℝ → E → E) (p : ℝ → E → ℝ) : Prop where
  smooth_u : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo a b ×ˢ closure Ω)
  smooth_p : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo a b ×ˢ closure Ω)
  momentum : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
    deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x + gradient (p t) x = 0
  div_free : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, divg (u t) x = 0
  no_slip : ∀ t ∈ Ioo a b, ∀ x ∈ frontier Ω, u t x = 0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem wall_D_space2 {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) (v w : E) :
    wall_D a b Ω (wall_D a b Ω g (0, v)) (0, w) (t, x)
      = fderiv ℝ (fun y => fderiv ℝ (fun y' => g (t, y')) y v) x w := by
  rw [wall_D_space hΩ (wall_D_contDiffOn hΩ hg _) ht hx]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
  exact wall_D_space hΩ hg ht hy v

theorem wall_contDiffAt_slice {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ (fun y => g (t, y)) x :=
  (wall_slice_contDiffOn hg ht).contDiffAt
    (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)

/-- The energy flux, smooth up to the wall. -/
def wall_fluxExt (a b : ℝ) (Ω : Set E) (u : ℝ × E → E) (p ζ : ℝ × E → ℝ) (i : Fin 3)
    (z : ℝ × E) : ℝ :=
  2 * ζ z * ⟪u z, wall_D a b Ω u (0, ee i) z⟫ - ‖u z‖ ^ 2 * wall_D a b Ω ζ (0, ee i) z
    - ζ z * ‖u z‖ ^ 2 * u z i - 2 * (ζ z * p z * u z i)

theorem wall_component_contDiffOn {S : Set (ℝ × E)} {u : ℝ × E → E} (hu : ContDiffOn ℝ ∞ u S)
    (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => u z i) S :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp_contDiffOn hu

theorem wall_fluxExt_contDiffOn {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {u : ℝ × E → E} {p ζ : ℝ × E → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioo a b ×ˢ closure Ω))
    (hp : ContDiffOn ℝ ∞ p (Ioo a b ×ˢ closure Ω))
    (hζ : ContDiffOn ℝ ∞ ζ (Ioo a b ×ˢ closure Ω)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (wall_fluxExt a b Ω u p ζ i) (Ioo a b ×ˢ closure Ω) := by
  have hui := wall_component_contDiffOn hu i
  have hn := hu.norm_sq ℝ
  exact ((((contDiffOn_const.mul hζ).mul (hu.inner ℝ (wall_D_contDiffOn hΩ hu _))).sub
    (hn.mul (wall_D_contDiffOn hΩ hζ _))).sub ((hζ.mul hn).mul hui)).sub
    (contDiffOn_const.mul ((hζ.mul hp).mul hui))

/-- The divergence of the flux integrates to zero, because the velocity vanishes on the
wall. -/
theorem wall_integral_flux {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a b Ω u p) {ζ : ℝ → E → ℝ}
    (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × E => ζ z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) :
    IntegrableOn (fun x => ∑ i, fderiv ℝ (wall_flux (u t) (p t) (ζ t) i) x (ee i)) Ω ∧
    ∫ x in Ω, ∑ i, fderiv ℝ (wall_flux (u t) (p t) (ζ t) i) x (ee i) = 0 := by
  have key : ∀ i : Fin 3, IntegrableOn
      (fun x => fderiv ℝ (wall_flux (u t) (p t) (ζ t) i) x (ee i)) Ω ∧
      ∫ x in Ω, fderiv ℝ (wall_flux (u t) (p t) (ζ t) i) x (ee i) = 0 := by
    intro i
    have hsm := wall_slice_contDiffOn
      (wall_fluxExt_contDiffOn hΩ h.smooth_u h.smooth_p hζ i) ht
    have h0 : ∀ x ∈ frontier Ω, wall_fluxExt a b Ω (fun z : ℝ × E => u z.1 z.2)
        (fun z : ℝ × E => p z.1 z.2) (fun z : ℝ × E => ζ z.1 z.2) i (t, x) = 0 := by
      intro x hx
      simp [wall_fluxExt, h.no_slip t ht x hx]
    obtain ⟨h1, h2⟩ := integral_partial_eq_zero hΩ (hsm.of_le (by simp)) h0 i
    have heq : EqOn (fun x => fderiv ℝ (fun x => wall_fluxExt a b Ω (fun z : ℝ × E => u z.1 z.2)
        (fun z : ℝ × E => p z.1 z.2) (fun z : ℝ × E => ζ z.1 z.2) i (t, x)) x (ee i))
        (fun x => fderiv ℝ (wall_flux (u t) (p t) (ζ t) i) x (ee i)) Ω := by
      intro x hx
      simp only
      congr 1
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      simp only [wall_fluxExt, wall_flux]
      rw [wall_D_space hΩ h.smooth_u ht hy, wall_D_space hΩ hζ ht hy]
    exact ⟨h1.congr_fun heq hΩ.isOpen.measurableSet,
      by rw [← setIntegral_congr_fun hΩ.isOpen.measurableSet heq, h2]⟩
  refine ⟨integrable_finsetSum _ fun i _ => (key i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (key i).1]
  simp [fun i => (key i).2]

/-- The right side of the local energy equality. -/
def wall_A (u : ℝ → E → E) (p ζ : ℝ → E → ℝ) (s : ℝ) (x : E) : ℝ :=
  ‖u s x‖ ^ 2 * (deriv (fun r => ζ r x) s
      + ∑ i, fderiv ℝ (fun y => fderiv ℝ (ζ s) y (ee i)) x (ee i))
    + (‖u s x‖ ^ 2 + 2 * p s x) * fderiv ℝ (ζ s) x (u s x)

theorem wall_A_ext {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a b Ω u p) {ζ : ℝ → E → ℝ}
    (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × E => ζ z.1 z.2) (Ioo a b ×ˢ closure Ω)) :
    ∃ g : ℝ × E → ℝ, ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω) ∧
      ∀ t ∈ Ioo a b, ∀ x ∈ Ω, g (t, x) = wall_A u p ζ t x := by
  let ζ' : ℝ × E → ℝ := fun z => ζ z.1 z.2
  let u' : ℝ × E → E := fun z => u z.1 z.2
  let p' : ℝ × E → ℝ := fun z => p z.1 z.2
  have hn := h.smooth_u.norm_sq ℝ
  refine ⟨fun z => ‖u' z‖ ^ 2 * (wall_D a b Ω ζ' (1, 0) z
      + ∑ i, wall_D a b Ω (wall_D a b Ω ζ' (0, ee i)) (0, ee i) z)
    + (‖u' z‖ ^ 2 + 2 * p' z) * ∑ i, u' z i * wall_D a b Ω ζ' (0, ee i) z, ?_, ?_⟩
  · refine (hn.mul ((wall_D_contDiffOn hΩ hζ _).add (ContDiffOn.sum fun i _ => ?_))).add
      ((hn.add (contDiffOn_const.mul h.smooth_p)).mul (ContDiffOn.sum fun i _ => ?_))
    · exact wall_D_contDiffOn hΩ (wall_D_contDiffOn hΩ hζ _) _
    · exact (wall_component_contDiffOn h.smooth_u i).mul (wall_D_contDiffOn hΩ hζ _)
  · intro t ht x hx
    simp only [wall_A]
    rw [wall_map_eq_sum (fderiv ℝ (ζ t) x)]
    simp only [smul_eq_mul]
    simp only [ζ', wall_D_space2 hΩ hζ ht hx, wall_D_space hΩ hζ ht hx,
      ← (wall_D_time hΩ hζ ht hx).deriv]
    rfl

theorem wall_B_ext {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a b Ω u p) {ζ : ℝ → E → ℝ}
    (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × E => ζ z.1 z.2) (Ioo a b ×ˢ closure Ω)) :
    ∃ g : ℝ × E → ℝ, ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω) ∧
      ∀ t ∈ Ioo a b, ∀ x ∈ Ω, g (t, x) = ζ t x * ‖grad (u t) x‖ ^ 2 := by
  let u' : ℝ × E → E := fun z => u z.1 z.2
  refine ⟨fun z => ζ z.1 z.2 * ∑ i, ‖wall_D a b Ω u' (0, ee i) z‖ ^ 2, ?_, ?_⟩
  · exact hζ.mul (ContDiffOn.sum fun i _ => (wall_D_contDiffOn hΩ h.smooth_u _).norm_sq ℝ)
  · intro t ht x hx
    simp only [u', wall_D_space hΩ h.smooth_u ht hx]
    rw [wall_norm_grad_sq]

/-- Integrals over the domain are continuous in time when the integrand is smooth up to the
wall. -/
theorem wall_continuousOn_of_ext {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {f : ℝ → E → ℝ} (h : ∃ g : ℝ × E → ℝ, ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω) ∧
      ∀ t ∈ Ioo a b, ∀ x ∈ Ω, g (t, x) = f t x) :
    ContinuousOn (fun t => ∫ x in Ω, f t x) (Ioo a b) ∧
      ∀ t ∈ Ioo a b, IntegrableOn (f t) Ω := by
  obtain ⟨g, hg, hgf⟩ := h
  refine ⟨(wall_integral_contDiffOn hΩ hg).continuousOn.congr fun t ht => ?_, fun t ht => ?_⟩
  · exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx => (hgf t ht x hx).symm
  · exact (wall_integrable_slice hΩ hg.continuousOn ht).congr_fun (hgf t ht)
      hΩ.isOpen.measurableSet

theorem wall_solve {V : Type*} [AddCommGroup V] {d c l q : V} (h : d + c - l + q = 0) :
    d = l - c - q := by
  rw [← sub_eq_zero, ← h]; abel

/-- The local energy equality in differential form. -/
theorem wall_energy {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a b Ω u p) {ζ : ℝ → E → ℝ}
    (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × E => ζ z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x in Ω, ζ s x * ‖u s x‖ ^ 2)
      ((∫ x in Ω, wall_A u p ζ t x) - 2 * ∫ x in Ω, ζ t x * ‖grad (u t) x‖ ^ 2) t := by
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × E => ζ z.1 z.2 * ‖u z.1 z.2‖ ^ 2)
      (Ioo a b ×ˢ closure Ω) := hζ.mul (h.smooth_u.norm_sq ℝ)
  have hd := wall_hasDerivAt_integral hΩ hg ht
  have hA := (wall_continuousOn_of_ext hΩ (wall_A_ext hΩ h hζ)).2 t ht
  have hB := (wall_continuousOn_of_ext hΩ (wall_B_ext hΩ h hζ)).2 t ht
  obtain ⟨hF, hF0⟩ := wall_integral_flux hΩ h hζ ht
  have hpt : EqOn (fun x => wall_D a b Ω (fun z : ℝ × E => ζ z.1 z.2 * ‖u z.1 z.2‖ ^ 2)
      (1, 0) (t, x)) (fun x => (wall_A u p ζ t x - 2 * (ζ t x * ‖grad (u t) x‖ ^ 2))
        + ∑ i, fderiv ℝ (wall_flux (u t) (p t) (ζ t) i) x (ee i)) Ω := by
    intro x hx
    simp only
    have hut := wall_D_time hΩ h.smooth_u ht hx
    have hζt := wall_D_time hΩ hζ ht hx
    have hgt := (wall_D_time hΩ hg ht hx).unique (hζt.mul hut.norm_sq)
    rw [hgt, wall_flux_divergence
      (by exact_mod_cast contDiffAt_infty.1 (wall_contDiffAt_slice hΩ h.smooth_u ht hx) 2)
      ((wall_contDiffAt_slice hΩ h.smooth_p ht hx).differentiableAt (by simp))
      (by exact_mod_cast contDiffAt_infty.1 (wall_contDiffAt_slice hΩ hζ ht hx) 2)
      (h.div_free t ht x hx)]
    have hm := h.momentum t ht x hx
    rw [hut.deriv] at hm
    have hm' : wall_D a b Ω (fun z : ℝ × E => u z.1 z.2) (1, 0) (t, x)
        = lap (u t) x - adv (u t) (u t) x - gradient (p t) x := wall_solve hm
    rw [hm', wall_A, ← hζt.deriv]
    ring
  have hint : ∫ x in Ω, ((wall_A u p ζ t x - 2 * (ζ t x * ‖grad (u t) x‖ ^ 2))
      + ∑ i, fderiv ℝ (wall_flux (u t) (p t) (ζ t) i) x (ee i))
      = (∫ x in Ω, wall_A u p ζ t x) - 2 * ∫ x in Ω, ζ t x * ‖grad (u t) x‖ ^ 2 := by
    have hAB : IntegrableOn (fun x => wall_A u p ζ t x - 2 * (ζ t x * ‖grad (u t) x‖ ^ 2)) Ω :=
      hA.sub (hB.const_mul 2)
    rw [integral_add hAB hF, hF0, add_zero,
      integral_sub hA (hB.const_mul 2), integral_const_mul]
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt, hint] at hd
  exact hd

end NoSlip
