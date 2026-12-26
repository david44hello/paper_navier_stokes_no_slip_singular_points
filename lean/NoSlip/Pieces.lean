-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Spaces

/-!
# Interfaces between the steps of the proof

Definitions that are shared by several steps: the localized cutoff of the profile, the
localized heat response, and support conditions for classes of functions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- **Smoothness up to the wall for positive times** of weak solutions that are continuous
into the energy space on a closed time interval, with a smooth pressure. It is derived in
`NoSlip.Smoothness` from the cited theorem on the velocity. -/
def Smoothness_up_to_wall : Prop :=
  ∀ Ω, IsSmoothBoundedDomain Ω → ∀ (vel : L2G →L[ℝ] L6), IsVelocityMap vel →
    ∀ (b : ℝ) (w : ℝ → Xs Ω), 0 < b → ContinuousOn w (Icc 0 b) →
    (∀ φ, IsTestField Ω φ → ∀ t ∈ Icc 0 b,
      (∫ x, inner ℝ (vel (w t) x) (φ x)) - ∫ x, inner ℝ (vel (w 0) x) (φ x)
        = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (pathSource vel (w s) (w s) x) (φ x))
            - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x))) →
    ∃ (u : ℝ → E → E) (p : ℝ → E → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioc 0 b ×ˢ closure Ω) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioc 0 b ×ˢ closure Ω) ∧
      (∀ t ∈ Ioo 0 b, ∀ x ∈ Ω,
        deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x + gradient (p t) x = 0) ∧
      (∀ t ∈ Ioc 0 b, ∀ x ∈ Ω, divg (u t) x = 0) ∧
      (∀ t ∈ Ioc 0 b, ∀ x ∈ frontier Ω, u t x = 0) ∧
      ∀ t ∈ Ioc 0 b, ⇑(vel (w t)) =ᵐ[volume.restrict Ω] u t

/-- The `L²` norm of the gradient over the whole space, with values in `[0,∞]`. -/
def gradNorm (f : E → E) : ℝ≥0∞ := (∫⁻ x, ‖grad f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- A smooth solenoidal cutoff at radius `R` of the field `U` of a profile: equal to `U` on
the ball of radius `R/2`, supported in the ball of radius `R`, with bounds that do not depend
on `R`. -/
structure IsCutoff (P : Profile) (C R : ℝ) (a : ℝ → E → E) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × E => a z.1 z.2) (Iio 1 ×ˢ univ)
  test : ∀ t < 1, IsTestField (ball 0 R) (a t)
  /-- one compact subset of the open ball contains all supports -/
  support : ∃ r < R, ∀ t < 1, tsupport (a t) ⊆ closedBall 0 r
  eq_U : ∀ t < 1, ∀ x ∈ closedBall (0 : E) (R / 2), a t x = P.U t x
  bound : ∀ t < 1, ∀ x ≠ 0, ‖a t x‖ ≤ C * ‖x‖⁻¹ ∧ ‖grad (a t) x‖ ≤ C * ‖x‖⁻¹ ^ 2
  close : ∀ t < 1, ∫⁻ x, ‖grad (a t) x - grad (P.U t) x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * R⁻¹)

/-- A class of functions vanishes almost everywhere outside a set. -/
def VanishesOff {F : Type*} [Zero F] (A : Set E) (f : E → F) : Prop :=
  ∀ᵐ x ∂(volume : Measure E), x ∉ A → f x = 0

/-- The localized whole-space response of Lemma 2.2 in the ball of radius `3R` about `y`, for
the flow `S, K` of `D` and the flow `S', K'` of three-space. `V t` acts on sources and `V₀ t`
on smooth solenoidal data, both supported in the ball of radius `R`. -/
structure IsPulse (C R : ℝ) (D : Set E) (y : E) (vel : L2G →L[ℝ] L6) (S : ℝ → Xs D →L[ℝ] Xs D)
    (K : ℝ → L32 →L[ℝ] Xs D) (S' : ℝ → Xs univ →L[ℝ] Xs univ) (K' : ℝ → L32 →L[ℝ] Xs univ)
    (V : ℝ → L32 →L[ℝ] Xs D) (V₀ : ℝ → (E → E) → Xs D) : Prop where
  source_support : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : L32, VanishesOff (ball y R) f →
    VanishesOff (ball y (3 * R)) (V t f : L2G) ∧ VanishesOff (ball y (3 * R)) (vel (V t f))
  source_agree : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : L32, VanishesOff (ball y R) f →
    ∀ᵐ x ∂(volume : Measure E), x ∈ ball y (2 * R) →
      (V t f : L2G) x = (K' t f : L2G) x ∧ vel (V t f) x = vel (K' t f) x
  source_bound : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : L32, VanishesOff (ball y R) f →
    ‖(V t f : L2G) - K' t f‖ + ‖V t f - K t f‖
      ≤ C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * ‖f‖
  source_cont : ∀ f : L32, VanishesOff (ball y R) f →
    ContinuousOn (fun t => V t f) (Ioc 0 1)
  data_linear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : ℝ) (d e : E → E), IsTestField (ball y R) d →
    IsTestField (ball y R) e → V₀ t (c • d + e) = c • V₀ t d + V₀ t e
  data_support : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d, IsTestField (ball y R) d →
    VanishesOff (ball y (3 * R)) (V₀ t d : L2G) ∧ VanishesOff (ball y (3 * R)) (vel (V₀ t d))
  data_agree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d, IsTestField (ball y R) d → ∀ g : Xs univ,
    ⇑(g : L2G) =ᵐ[volume] grad d → ∀ᵐ x ∂(volume : Measure E), x ∈ ball y (2 * R) →
      (V₀ t d : L2G) x = (S' t g : L2G) x ∧ vel (V₀ t d) x = vel (S' t g) x
  data_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d, IsTestField (ball y R) d → ∀ (g : Xs univ) (k : Xs D),
    ⇑(g : L2G) =ᵐ[volume] grad d → ⇑(k : L2G) =ᵐ[volume] grad d →
    ‖(V₀ t d : L2G) - S' t g‖ + ‖V₀ t d - S t k‖ ≤ C * R ^ (-(5 / 2) : ℝ) * ∫ x, ‖d x‖
  data_cont : ∀ d, IsTestField (ball y R) d → ContinuousOn (fun t => V₀ t d) (Icc 0 1)

end NoSlip
