-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Translate
public import NoSlip.Glue.Path

/-!
# Classes of test fields and the source

The gradients of test fields as elements of the energy space, and the behaviour of the
quadratic source under support conditions and translations.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

theorem glue_grad_continuous {φ : E → E} (h : ContDiff ℝ ∞ φ) : Continuous (grad φ) := by
  unfold grad
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (h.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem glue_grad_eq_zero {φ : E → E} {x : E} (h : x ∉ tsupport φ) : grad φ x = 0 := by
  unfold grad
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h]
  rfl

theorem glue_exists_class {D : Set E} {φ : E → E} (h : IsTestField D φ) :
    ∃ g : Xs D, ⇑(g : L2G) =ᵐ[volume] grad φ := by
  have hc : HasCompactSupport (grad φ) :=
    HasCompactSupport.intro h.compact fun x hx => glue_grad_eq_zero hx
  have hm : MemLp (grad φ) 2 (volume : Measure E) :=
    (glue_grad_continuous h.smooth).memLp_of_hasCompactSupport hc
  exact ⟨⟨hm.toLp _, glue_class_mem h hm.coeFn_toLp⟩, hm.coeFn_toLp⟩

theorem glue_class_ext {D : Set E} {g h : Xs D} {f : E → G} (hg : ⇑(g : L2G) =ᵐ[volume] f)
    (hh : ⇑(h : L2G) =ᵐ[volume] f) : g = h :=
  Subtype.ext (Lp.ext (hg.trans hh.symm))

theorem glue_class_vanishes {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {A : Set E}
    {φ : E → E} (h : IsTestField A φ) {g : L2G} (hg : ⇑g =ᵐ[volume] grad φ) :
    VanishesOff A g ∧ VanishesOff A (vel g) := by
  constructor
  · filter_upwards [hg] with x hx hxA
    rw [hx, glue_grad_eq_zero fun h1 => hxA (h.support h1)]
  · filter_upwards [hvel.1 φ (glue_testField_mono h (subset_univ A)) g hg] with x hx hxA
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h1 => hxA (h.support h1)

/-- The gradient norm of a field is the norm of its class. -/
theorem glue_gradNorm_eq {g : L2G} {φ : E → E} (h : ⇑g =ᵐ[volume] grad φ) :
    gradNorm φ = ENNReal.ofReal ‖g‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), eLpNorm_congr_ae h,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      ((Lp.aestronglyMeasurable g).congr h)]
  simp [gradNorm]

theorem glue_Xs_mono {D D' : Set E} (h : D ⊆ D') : Xs D ≤ Xs D' :=
  glue_Xs_le (Submodule.isClosed_topologicalClosure _) fun _ hφ _ hg =>
    glue_class_mem (glue_testField_mono hφ h) hg

/-- The inclusion of the energy space of a domain into the energy space of three-space. -/
def glue_incl (D : Set E) : Xs D →ₗᵢ[ℝ] Xs univ where
  toLinearMap := Submodule.inclusion (glue_Xs_mono (subset_univ D))
  norm_map' _ := rfl

theorem glue_incl_coe {D : Set E} (g : Xs D) : ((glue_incl D g : Xs univ) : L2G) = g := rfl

section Source

variable {vel : L2G →L[ℝ] L6} {Q : L2G →L[ℝ] L2G →L[ℝ] L32}

theorem glue_Q_symm (hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h) (g h : L2G) :
    Q g h = Q h g := by
  refine Lp.ext ((hQ g h).trans (EventuallyEq.trans ?_ (hQ h g).symm))
  refine Eventually.of_forall fun x => ?_
  simp only [pathSource, source]
  congr 1
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

theorem glue_Q_vanishes (hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h) {A : Set E}
    {f : L2G} (hf : VanishesOff A f) (hf' : VanishesOff A (vel f)) (g : L2G) :
    VanishesOff A (Q f g) := by
  filter_upwards [hQ f g, hf, hf'] with x h1 h2 h3 hx
  rw [h1]
  simp [pathSource, source, h2 hx, h3 hx]

theorem glue_Q_eq_zero (hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h) {A B : Set E}
    (hAB : Disjoint A B) {f g : L2G} (hf : VanishesOff A f) (hf' : VanishesOff A (vel f))
    (hg : VanishesOff B g) (hg' : VanishesOff B (vel g)) : Q f g = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [glue_Q_vanishes hQ hf hf' g, glue_Q_vanishes hQ hg hg' f] with x h1 h2
  rw [glue_Q_symm hQ g f] at h2
  by_cases hx : x ∈ A
  · exact h2 (disjoint_left.1 hAB hx)
  · exact h1 hx

theorem glue_Q_shift (hvel : IsVelocityMap vel)
    (hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h) (y : E) (g h : Xs univ) :
    Q (glue_shift y (g : L2G)) (glue_shift y (h : L2G)) = glue_shift y (Q g h) := by
  refine Lp.ext ((hQ _ _).trans (EventuallyEq.trans ?_ (glue_shift_coe_of_ae y (hQ g h)).symm))
  have h1 := glue_shift_coe y (g : L2G)
  have h2 := glue_shift_coe y (h : L2G)
  have h3 := glue_shift_coe y (vel g)
  have h4 := glue_shift_coe y (vel h)
  rw [← glue_vel_shift hvel] at h3 h4
  filter_upwards [h1, h2, h3, h4] with x e1 e2 e3 e4
  simp only [pathSource, source, e1, e2, e3, e4]

theorem glue_Q_norm (g h : L2G) : ‖Q g h‖ ≤ ‖Q‖ * ‖g‖ * ‖h‖ := Q.le_opNorm₂ g h

theorem glue_Q_continuousOn {f g : ℝ → L2G} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun t => Q (f t) (g t)) s :=
  (Q.continuous.comp_continuousOn hf).clm_apply hg

end Source

end NoSlip
