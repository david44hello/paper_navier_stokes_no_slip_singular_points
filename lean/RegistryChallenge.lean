-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# No-slip Navier-Stokes flow given a backward profile: the statement of Theorem 1.2

This file holds every definition that the compared theorem uses, in the order of the library file
`NoSlip/Defs.lean`, and then the statement of the theorem with an open proof. The proof is in the
library `NoSlip`.

1. The objects of the theorem.
2. The energy space, the heat flow and the quadratic source, which the cited results need.
3. The cited results of others that the proof uses, each as a proposition with its source.
   The theorem takes them as named hypotheses. They are not proved here.
4. Theorem 1.2.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-! ## The objects of the theorem -/

/-- Three-dimensional Euclidean space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Values of velocity gradients: the three partial derivatives, with the Euclidean
(Frobenius) norm. -/
abbrev G := PiLp 2 (fun _ : Fin 3 => E)

/-- The `i`-th coordinate vector. -/
def ee (i : Fin 3) : E := EuclideanSpace.single i 1

/-- The gradient of a vector field: `(grad u x) i = ∂ᵢ u (x)`. -/
def grad (u : E → E) (x : E) : G := WithLp.toLp 2 fun i => fderiv ℝ u x (ee i)

/-- The divergence of a vector field. -/
def divg (u : E → E) (x : E) : ℝ := ∑ i, fderiv ℝ u x (ee i) i

/-- The Laplacian of a vector field, the sum of the second partial derivatives. -/
def lap (u : E → E) (x : E) : E := ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)

/-- The transport term `(u · ∇) v`. -/
def adv (u v : E → E) (x : E) : E := fderiv ℝ v x (u x)

/-- A bounded connected open set with smooth boundary. Near each boundary point the set is
the region where a smooth function with nonzero derivative is negative. -/
structure IsSmoothBoundedDomain (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  isConnected : IsConnected Ω
  isBounded : Bornology.IsBounded Ω
  smooth_boundary : ∀ x ∈ frontier Ω, ∃ (ρ : E → ℝ) (U : Set E), IsOpen U ∧ x ∈ U ∧
    ContDiff ℝ ∞ ρ ∧ fderiv ℝ ρ x ≠ 0 ∧ Ω ∩ U = {y ∈ U | ρ y < 0}

/-- Hypothesis 1.1: a smooth nonzero backward discretely self-similar profile, up to an
orthogonal map at each return, with velocity and gradient bounded by multiples of the inverse
first and second power of the distance. Its existence is an assumption of the paper. -/
structure Profile where
  /-- the velocity profile in self-similar variables -/
  W : ℝ → E → E
  /-- the pressure profile -/
  q : ℝ → E → ℝ
  /-- the period in logarithmic time -/
  s₀ : ℝ
  /-- the orthogonal map applied after one period -/
  O : E ≃ₗᵢ[ℝ] E
  /-- the constant in the decay bound -/
  C : ℝ
  s₀_pos : 0 < s₀
  smooth_W : ContDiff ℝ ∞ (fun z : ℝ × E => W z.1 z.2)
  smooth_q : ContDiff ℝ ∞ (fun z : ℝ × E => q z.1 z.2)
  ne_zero : ∃ σ y, W σ y ≠ 0
  momentum : ∀ σ y, deriv (fun s => W s y) σ + (1 / 2 : ℝ) • W σ y
    + (1 / 2 : ℝ) • fderiv ℝ (W σ) y y - lap (W σ) y + adv (W σ) (W σ) y
    + gradient (q σ) y = 0
  div_free : ∀ σ y, divg (W σ) y = 0
  periodic : ∀ σ y, W (σ + s₀) y = O (W σ (O.symm y))
  decay : ∀ σ y, ‖W σ y‖ + (1 + ‖y‖) * ‖grad (W σ) y‖ ≤ C * (1 + ‖y‖)⁻¹

/-- The backward self-similar field `U(t,x) = (1-t)^(-1/2) W(-log(1-t), x/√(1-t))` of a
profile, with viscosity one and terminal time one. -/
def Profile.U (P : Profile) (t : ℝ) (x : E) : E :=
  (√(1 - t))⁻¹ • P.W (-Real.log (1 - t)) ((√(1 - t))⁻¹ • x)

/-- Smooth solenoidal fields on the closed domain that vanish on the wall. -/
structure IsNoSlipField (Ω : Set E) (b : E → E) : Prop where
  smooth : ContDiffOn ℝ ∞ b (closure Ω)
  div_free : ∀ x ∈ Ω, divg b x = 0
  no_slip : ∀ x ∈ frontier Ω, b x = 0

/-- `(u, p)` is a solution on `[0, T)` of the unforced incompressible Navier-Stokes equations
with viscosity `ν` in `Ω`, zero velocity on the wall and initial velocity `u₀`: smooth up to
the wall for `0 < t < T`, and continuous into `H¹` on `[0, T)`, time zero included. -/
structure IsNoSlipSolution (ν T : ℝ) (Ω : Set E) (u₀ : E → E) (u : ℝ → E → E)
    (p : ℝ → E → ℝ) : Prop where
  smooth_u : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 T ×ˢ closure Ω)
  smooth_p : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo 0 T ×ˢ closure Ω)
  momentum : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
    deriv (fun s => u s x) t + adv (u t) (u t) x - ν • lap (u t) x + gradient (p t) x = 0
  div_free : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, divg (u t) x = 0
  no_slip : ∀ t ∈ Ico 0 T, ∀ x ∈ frontier Ω, u t x = 0
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x
  continuous_H1 : ∀ t₀ ∈ Ico 0 T, Tendsto
    (fun t => ∫⁻ x in Ω, ‖u t x - u t₀ x‖ₑ ^ 2 + ‖grad (u t) x - grad (u t₀) x‖ₑ ^ 2)
    (𝓝[Ico 0 T] t₀) (𝓝 0)

/-- A point is singular at time `T` if the velocity is unbounded in every relative backward
cylinder `(T - r², T) × (Ω ∩ B_r(x))` with `0 < r < √T`. -/
def IsSingularAt (Ω : Set E) (T : ℝ) (u : ℝ → E → E) (x : E) : Prop :=
  ∀ r, 0 < r → r < √T → ¬ ∃ M : ℝ, ∀ t ∈ Ioo (T - r ^ 2) T, ∀ y ∈ Ω ∩ ball x r, ‖u t y‖ ≤ M

/-- The square of the norm of `H^s(Ω)`: the square integral, and for `s ≠ 0` also the
Gagliardo double integral. Used for `0 ≤ s < 1/2`. -/
def sobolevSq (s : ℝ) (Ω : Set E) (f : E → E) : ℝ≥0∞ :=
  (∫⁻ x in Ω, ‖f x‖ₑ ^ 2) + if s = 0 then 0 else
    ∫⁻ x in Ω, ∫⁻ y in Ω, ‖f x - f y‖ₑ ^ 2 / ENNReal.ofReal (‖x - y‖ ^ (3 + 2 * s))

/-- The norm of `H^s(Ω)` for `0 ≤ s < 1`. -/
def sobolevNorm (s : ℝ) (Ω : Set E) (f : E → E) : ℝ≥0∞ := sobolevSq s Ω f ^ (1 / 2 : ℝ)

/-- The square integral of the velocity gradient over `Ω`. -/
def gradSq (Ω : Set E) (f : E → E) : ℝ≥0∞ := ∫⁻ x in Ω, ‖grad f x‖ₑ ^ 2

/-! ## The energy space, the heat flow and the quadratic source

An element of the energy space of a domain is a field on three-space that is zero off the domain,
so the zero extension of the paper is an inclusion
of closed subspaces. -/

/-- Smooth divergence-free fields with compact support in `D`. -/
structure IsTestField (D : Set E) (φ : E → E) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ D
  div_free : ∀ x, divg φ x = 0

/-- Square integrable fields of 3 by 3 matrices on three-space, the space in which gradients lie. -/
abbrev L2G := Lp G 2 (volume : Measure E)

/-- Vector fields with integrable sixth power. -/
abbrev L6 := Lp E 6 (volume : Measure E)

instance fact_one_le_six : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

/-- `X_D`: the completion of the solenoidal test fields of `D` in the gradient norm,
realized as the closure of their gradients in `L²`. The norm of an element is the `L²` norm
of the gradient. For `D = univ` this is the homogeneous space of the whole space. -/
def Xs (D : Set E) : Submodule ℝ L2G :=
  (Submodule.span ℝ {g : L2G | ∃ φ, IsTestField D φ ∧ ⇑g =ᵐ[volume] grad φ}).topologicalClosure

/-- `f` recovers a field from its gradient: it sends the gradient of a solenoidal test field
to the field, and it vanishes on the orthogonal complement of the gradients. -/
def IsVelocityMap (f : L2G →L[ℝ] L6) : Prop :=
  (∀ φ, IsTestField univ φ → ∀ g : L2G, ⇑g =ᵐ[volume] grad φ → ⇑(f g) =ᵐ[volume] φ) ∧
    ∀ g ∈ (Xs univ)ᗮ, f g = 0

/-- The Gaussian heat kernel of three-space at time `t > 0`. -/
def gaussian (t : ℝ) (x : E) : ℝ :=
  (4 * Real.pi * t) ^ (-(3 / 2) : ℝ) * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- The heat flow on three-space, `heat t ψ = e^{tΔ} ψ`, by convolution with the Gaussian. -/
def heat (t : ℝ) (ψ : E → E) (x : E) : E :=
  if t ≤ 0 then ψ x else ∫ y, gaussian t (x - y) • ψ y

/-- The quadratic source `-((v · ∇) w + (w · ∇) v) / 2` of two elements of the energy space,
given by their velocities `v, w` and their gradients `g, h`. -/
def source (v w : E → E) (g h : E → G) (x : E) : E :=
  -(1 / 2 : ℝ) • ∑ i, (v x i • h x i + w x i • g x i)

/-- The value at time `t` of the path stored in `V` with weight exponent `α`. -/
def ev {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ)
    (V : Ico (0 : ℝ) 1 →ᵇ X) (t : ℝ) : X :=
  if h : t ∈ Ico (0 : ℝ) 1 then (1 - t) ^ (α - 1 / 4) • V ⟨t, h⟩ else 0

/-! ## The cited results of others that the proof uses -/

/-! ### Alpöge and Buckmaster, *Finite-time blow-up for the Navier-Stokes equations* -/

/-- The velocity field `U` of a profile as a path in the energy space of three-space. -/
structure IsProfilePath (P : Profile) (vel : L2G →L[ℝ] L6) (𝒰 : ℝ → Xs univ) : Prop where
  cont : ContinuousOn 𝒰 (Ico 0 1)
  gradient_eq : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(𝒰 t : L2G) =ᵐ[volume] grad (P.U t)
  velocity_eq : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(vel (𝒰 t)) =ᵐ[volume] P.U t

/-- The source of two paths in the energy space. -/
def pathSource (vel : L2G →L[ℝ] L6) (g h : L2G) : E → E := source (vel g) (vel h) g h

/-- `v(t) = r(t) + e^{tΔ} χ + ∫₀ᵗ e^{(t-s)Δ} P F(s) ds` for `0 ≤ t < 1` in the energy space of
three-space, tested against the gradients of solenoidal test fields. The heat flow and the
projection `P` are self-adjoint and commute with derivatives, which moves them to the test
field. The gradient pairing of `P F` with `ψ` is minus the pairing of `F` with `Δψ`. For
`0 ≤ t < 1` the values `r t`, `v t` and `χ` lie in the energy space, so the pairings determine `v t`.
It is used for sources that are products of a velocity in `L⁶` and a gradient in `L²`, for which
all pairings converge. -/
def IsMildOnSpace (r : ℝ → Xs univ) (χ : Xs univ) (F : ℝ → E → E) (v : ℝ → Xs univ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ ψ, IsTestField univ ψ →
    IntervalIntegrable (fun s => ∫ x, inner ℝ (F s x) (lap (heat (t - s) ψ) x)) volume 0 t ∧
    ∫ x, inner ℝ ((v t : L2G) x) (grad ψ x) = (∫ x, inner ℝ ((r t : L2G) x) (grad ψ x))
      + (∫ x, inner ℝ ((χ : L2G) x) (grad (heat t ψ) x))
      - ∫ s in (0 : ℝ)..t, ∫ x, inner ℝ (F s x) (lap (heat (t - s) ψ) x)

/-- **Alpöge and Buckmaster, Proposition 4.1 and Lemma 4.2 (4.4).** The field of a profile is
a continuous path in the energy space, a mild solution on `[0,1)`, and its gradient norm is
comparable to `(1-t)^(-1/4)`. -/
def AlpogeBuckmaster_4_1_and_4_2 : Prop :=
  ∀ (P : Profile) (vel : L2G →L[ℝ] L6), IsVelocityMap vel → ∃ 𝒰 : ℝ → Xs univ,
    IsProfilePath P vel 𝒰 ∧
    IsMildOnSpace 0 (𝒰 0) (fun s => pathSource vel (𝒰 s) (𝒰 s)) 𝒰 ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ t ∈ Ico (0 : ℝ) 1,
      c * (1 - t) ^ (-(1 / 4) : ℝ) ≤ ‖𝒰 t‖ ∧ ‖𝒰 t‖ ≤ C * (1 - t) ^ (-(1 / 4) : ℝ)

/-- **Alpöge and Buckmaster, Proposition 4.3.** The equation linearized about the field of a
profile has a bounded linear right inverse `g ↦ (γ, z)` in the weighted space with some
exponent `0 < κ < 1/4`, where the datum `γ` ranges over a finite-dimensional space of
solenoidal test fields: `z - 2 B(U, z) - e^{tΔ} γ = g`. -/
def AlpogeBuckmaster_4_3 : Prop :=
  ∀ (P : Profile) (vel : L2G →L[ℝ] L6) (𝒰 : ℝ → Xs univ), IsVelocityMap vel →
    IsProfilePath P vel 𝒰 →
    ∃ (κ : ℝ) (Es : Submodule ℝ (E → E)) (C : ℝ)
      (R : (Ico (0 : ℝ) 1 →ᵇ Xs univ) →ₗ[ℝ] Es × (Ico (0 : ℝ) 1 →ᵇ Xs univ)),
      0 < κ ∧ κ < 1 / 4 ∧ FiniteDimensional ℝ Es ∧ (∀ e ∈ Es, IsTestField univ e) ∧
      ∀ g : Ico (0 : ℝ) 1 →ᵇ Xs univ, ∃ χ : Xs univ,
        ⇑(χ : L2G) =ᵐ[volume] grad ((R g).1 : E → E) ∧
        IsMildOnSpace (fun t => ev κ g t) χ
          (fun s x => (2 : ℝ) • pathSource vel (𝒰 s) ((ev κ (R g).2 s : Xs univ) : L2G) x)
          (fun t => ev κ (R g).2 t) ∧
        ‖χ‖ ≤ C * ‖g‖ ∧ ‖(R g).2‖ ≤ C * ‖g‖

/-! ### Estimates up to the wall -/

/-- The sum of the norms of the second partial derivatives. -/
def hessNorm (u : E → E) (x : E) : ℝ≥0∞ :=
  ∑ i, ∑ j, ‖fderiv ℝ (fun y => fderiv ℝ u y (ee j)) x (ee i)‖ₑ

/-- **Solonnikov, Russian Math. Surveys 58 (2003), Theorem 1.1**, for exponents
`q = r = 3/2`, viscosity one, zero initial velocity, and fields that are smooth up to the
wall. The constant does not depend on the length of the time interval. -/
def Solonnikov_1_1 : Prop :=
  ∀ Ω, IsSmoothBoundedDomain Ω → ∃ C : ℝ≥0, ∀ (a b : ℝ) (v f : ℝ → E → E) (p : ℝ → E → ℝ),
    a < b →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (Icc a b ×ˢ closure Ω) →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Icc a b ×ˢ closure Ω) →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => f z.1 z.2) (Icc a b ×ˢ closure Ω) →
    (∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s => v s x) t - lap (v t) x + gradient (p t) x = f t x) →
    (∀ t ∈ Ioo a b, ∀ x ∈ Ω, divg (v t) x = 0) →
    (∀ t ∈ Icc a b, ∀ x ∈ frontier Ω, v t x = 0) →
    (∀ x ∈ closure Ω, v a x = 0) →
    ∫⁻ t in Ioo a b, ∫⁻ x in Ω, (‖deriv (fun s => v s x) t‖ₑ ^ (3 / 2 : ℝ)
        + hessNorm (v t) x ^ (3 / 2 : ℝ) + ‖gradient (p t) x‖ₑ ^ (3 / 2 : ℝ))
      ≤ C * ∫⁻ t in Ioo a b, ∫⁻ x in Ω, ‖f t x‖ₑ ^ (3 / 2 : ℝ)

/-- The power of the mixed norm with space exponent `9/8` and time exponent `3/2`. -/
def mixedNorm (T : ℝ) (Ω : Set E) (g : ℝ → E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, (∫⁻ x in Ω, g t x ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)

/-- Boundary suitable weak solutions of Seregin, Shilkin and Solonnikov, Definition 1.1, with
the whole boundary as the boundary portion, for pairs that are smooth up to the wall before
the final time: the function classes, the equations and the local energy inequality. -/
structure IsBoundarySuitable (T : ℝ) (Ω : Set E) (v : ℝ → E → E) (p : ℝ → E → ℝ) : Prop where
  smooth_v : ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (Ioo 0 T ×ˢ closure Ω)
  smooth_p : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo 0 T ×ˢ closure Ω)
  momentum : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
    deriv (fun s => v s x) t + adv (v t) (v t) x - lap (v t) x + gradient (p t) x = 0
  div_free : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, divg (v t) x = 0
  no_slip : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, v t x = 0
  energy_sup : ∃ M : ℝ≥0, ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖v t x‖ₑ ^ 2 ≤ M
  energy_grad : ∫⁻ t in Ioo 0 T, gradSq Ω (v t) < ⊤
  mixed_v : mixedNorm T Ω (fun t x => ‖v t x‖ₑ + ‖grad (v t) x‖ₑ + hessNorm (v t) x
    + ‖deriv (fun s => v s x) t‖ₑ) < ⊤
  pressure : ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖p t x‖ₑ ^ (3 / 2 : ℝ) < ⊤
  mixed_p : mixedNorm T Ω (fun t x => ‖p t x‖ₑ + ‖gradient (p t) x‖ₑ) < ⊤
  local_energy : ∀ ζ : ℝ → E → ℝ, ContDiff ℝ ∞ (fun z : ℝ × E => ζ z.1 z.2) →
    HasCompactSupport (fun z : ℝ × E => ζ z.1 z.2) →
    tsupport (fun z : ℝ × E => ζ z.1 z.2) ⊆ Ioo 0 T ×ˢ univ → (∀ t x, 0 ≤ ζ t x) →
    ∀ t ∈ Ioo 0 T,
      (∫ x in Ω, ζ t x * ‖v t x‖ ^ 2)
          + 2 * ∫ s in Ioo 0 t, ∫ x in Ω, ζ s x * ‖grad (v s) x‖ ^ 2
        ≤ ∫ s in Ioo 0 t, ∫ x in Ω, (‖v s x‖ ^ 2 * (deriv (fun r => ζ r x) s
              + ∑ i, fderiv ℝ (fun y => fderiv ℝ (ζ s) y (ee i)) x (ee i))
            + (‖v s x‖ ^ 2 + 2 * p s x) * fderiv ℝ (ζ s) x (v s x))

/-- **Seregin, Shilkin and Solonnikov, Zap. Nauchn. Sem. POMI 310 (2004), Theorem 1.2**, at
the final time. If the scaled gradient integral of a boundary suitable weak solution is small
in the limit at a boundary point, the velocity is Hölder continuous in a relative backward
neighborhood of that point. -/
def SereginShilkinSolonnikov_1_2 : Prop :=
  ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ (Ω : Set E) (T : ℝ) (v : ℝ → E → E) (p : ℝ → E → ℝ),
    IsSmoothBoundedDomain Ω → 0 < T → IsBoundarySuitable T Ω v p → ∀ x₀ ∈ frontier Ω,
    limsup (fun ρ : ℝ => (ENNReal.ofReal ρ)⁻¹ *
      ∫⁻ t in Ioo (T - ρ ^ 2) T, ∫⁻ x in Ω ∩ ball x₀ ρ, ‖grad (v t) x‖ₑ ^ 2) (𝓝[>] 0) < ε₀ →
    ∃ ρ α C : ℝ, 0 < ρ ∧ ρ ^ 2 < T ∧ 0 < α ∧ ∀ s ∈ Ioo (T - ρ ^ 2) T, ∀ t ∈ Ioo (T - ρ ^ 2) T,
      ∀ x ∈ Ω ∩ ball x₀ ρ, ∀ y ∈ Ω ∩ ball x₀ ρ,
        ‖v s x - v t y‖ ≤ C * (‖x - y‖ + √|s - t|) ^ α

/-- Solenoidal fields that are smooth in space and time, with compact support in `Ω` for the
times before `T`. They need not vanish at time zero. -/
structure IsTimeTestField (T : ℝ) (Ω : Set E) (φ : ℝ → E → E) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × E => φ z.1 z.2)
  compact : HasCompactSupport (fun z : ℝ × E => φ z.1 z.2)
  support : tsupport (fun z : ℝ × E => φ z.1 z.2) ⊆ Iio T ×ˢ Ω
  div_free : ∀ t x, divg (φ t) x = 0

/-- **Galdi, *An introduction to the Navier-Stokes initial-boundary value problem* (2000),
Theorem 5.2 (ii)**, for viscosity one, zero force and a bounded domain with smooth boundary: a
weak solution on `[0,T]` in the sense of Definition 2.1 there, continuous in time with values
in `L³`, is smooth on the closed domain for `0 < t ≤ T`. Stated for paths that are continuous
in the energy space, which embeds in `L³`. The equation is (2.2) there. -/
def Galdi_5_2 : Prop :=
  ∀ Ω, IsSmoothBoundedDomain Ω → ∀ (vel : L2G →L[ℝ] L6), IsVelocityMap vel →
    ∀ (T : ℝ) (w : ℝ → Xs Ω), 0 < T → ContinuousOn w (Icc 0 T) →
    (∀ φ, IsTimeTestField T Ω φ →
      ∫ t in (0 : ℝ)..T, ((∫ x, inner ℝ (vel (w t) x) (deriv (fun s => φ s x) t))
          - (∫ x, inner ℝ ((w t : L2G) x) (grad (φ t) x))
          + ∫ x, inner ℝ (pathSource vel (w t) (w t) x) (φ t x))
        = - ∫ x, inner ℝ (vel (w 0) x) (φ 0 x)) →
    ∃ u : ℝ → E → E, ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioc 0 T ×ˢ closure Ω) ∧
      ∀ t ∈ Ioc 0 T, ⇑(vel (w t)) =ᵐ[volume.restrict Ω] u t

/-! ## The theorem -/

/-- **Theorem 1.2.** Let `P` be a profile (Hypothesis 1.1) and `N ≥ 1`. Five hypotheses are
cited results of others: `hAB1` is Proposition 4.1 with Lemma 4.2 and `hAB3` is Proposition 4.3
of Alpöge and Buckmaster, `hSol` is Theorem 1.1 of Solonnikov (2003), `hSSS` is Theorem 1.2 of
Seregin, Shilkin and Solonnikov (2004), and `hGaldi` is
Theorem 5.2 (ii) of Galdi (2000). There are `K ≥ 1`, `0 < θ < 1` and comparison constants
that depend only on `P` and `N`, and constants `Cp q`, `Cs s`, with the following property. For
every bounded connected open set `Ω` with smooth boundary, every viscosity `ν > 0` and every
smooth solenoidal field `b` on the closed domain that vanishes on the wall there is `T₀ > 0` such
that for all `0 < T < T₀` and all points `x 1, …, x N` of `Ω` at distance at least `K √(ν T)` from
the wall and from each other there is an initial velocity `u₀` with these properties: it is
smooth on the closed domain, solenoidal and zero on the wall; the unforced equations have a
solution `(u, p)` on `[0, T)` with this initial velocity, in the sense of `IsNoSlipSolution`, and
its velocity is unique among such solutions; the points
of the closed domain that are singular at time `T` are exactly the points `x j`; the change
`u₀ - b` is supported in the balls of radius `K √(ν T) / 4` about these points and satisfies the
bounds in `L^q` for `1 ≤ q < 3` and in `H^s` for `0 ≤ s < 1/2`; and the `L²` norm of the velocity
gradient is comparable to `ν^(3/4) (T - t)^(-1/4)` for `θ T ≤ t < T`. -/
theorem theorem_1_2 (hAB1 : AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : AlpogeBuckmaster_4_3) (hSol : Solonnikov_1_1) (hSSS : SereginShilkinSolonnikov_1_2) (hGaldi : Galdi_5_2) (P : Profile) (N : ℕ)
    (hN : 1 ≤ N) : ∃ (K θ c₁ c₂ : ℝ) (Cp Cs : ℝ → ℝ), 1 ≤ K ∧ 0 < θ ∧ θ < 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (Ω : Set E) (ν : ℝ) (b : E → E), IsSmoothBoundedDomain Ω → 0 < ν → IsNoSlipField Ω b →
      ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ) (x : Fin N → E), 0 < T → T < T₀ → (∀ j, x j ∈ Ω) →
      (∀ j, K * √(ν * T) ≤ infDist (x j) (frontier Ω)) →
      (∀ i j, i ≠ j → K * √(ν * T) ≤ dist (x i) (x j)) →
      ∃ (u₀ : E → E) (u : ℝ → E → E) (p : ℝ → E → ℝ),
        IsNoSlipField Ω u₀ ∧ IsNoSlipSolution ν T Ω u₀ u p ∧
        (∀ u' p', IsNoSlipSolution ν T Ω u₀ u' p' →
          ∀ t ∈ Ico 0 T, EqOn (u' t) (u t) (closure Ω)) ∧
        {z | z ∈ closure Ω ∧ IsSingularAt Ω T u z} = range x ∧
        closure {z | z ∈ closure Ω ∧ u₀ z - b z ≠ 0} ⊆ ⋃ j, ball (x j) (K * √(ν * T) / 4) ∧
        (∀ q, 1 ≤ q → q < 3 → eLpNorm (fun z => u₀ z - b z) (ENNReal.ofReal q) (volume.restrict Ω)
          ≤ ENNReal.ofReal (Cp q * ν * √(ν * T) ^ (3 / q - 1))) ∧
        (∀ s, 0 ≤ s → s < 1 / 2 → sobolevNorm s Ω (fun z => u₀ z - b z)
          ≤ ENNReal.ofReal (Cs s * ν * √(ν * T) ^ (1 / 2 - s))) ∧
        ∀ t, θ * T ≤ t → t < T →
          ENNReal.ofReal (c₁ * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ))
              ≤ gradSq Ω (u t) ^ (1 / 2 : ℝ) ∧
            gradSq Ω (u t) ^ (1 / 2 : ℝ)
              ≤ ENNReal.ofReal (c₂ * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ)) := by
  sorry

end NoSlip
