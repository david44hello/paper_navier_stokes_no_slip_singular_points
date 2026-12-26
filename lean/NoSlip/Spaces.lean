-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Defs

/-!
# Function spaces and the Stokes flow of an open set

The curl, the closed spaces of solenoidal fields, the space of weighted paths, and the
properties of the Stokes flow that the proof uses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The curl of a vector field. -/
def curl (u : E → E) (x : E) : E :=
  WithLp.toLp 2 ![fderiv ℝ u x (ee 1) 2 - fderiv ℝ u x (ee 2) 1,
    fderiv ℝ u x (ee 2) 0 - fderiv ℝ u x (ee 0) 2,
    fderiv ℝ u x (ee 0) 1 - fderiv ℝ u x (ee 1) 0]

/-- Square integrable vector fields on three-space. -/
abbrev L2 := Lp E 2 (volume : Measure E)

/-- Vector fields with integrable power `3/2`, the space of the quadratic source. -/
abbrev L32 := Lp E (3 / 2) (volume : Measure E)

instance fact_one_le_three_halves : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

/-- `L²_σ(D)`: the closure in `L²` of the solenoidal test fields of `D`. -/
def Hs (D : Set E) : Submodule ℝ L2 :=
  (Submodule.span ℝ {g : L2 | ∃ φ, IsTestField D φ ∧ ⇑g =ᵐ[volume] φ}).topologicalClosure

instance (D : Set E) : CompleteSpace (Xs D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance (D : Set E) : CompleteSpace (Hs D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The space of continuous paths on `[0,1)` with a finite weighted norm. The path `v` is
stored as `V t = (1-t)^(1/4-α) v(t)`, so that the norm of `V` is the supremum of
`(1-t)^(1/4-α) ‖v(t)‖`. -/
abbrev Traj (X : Type*) [TopologicalSpace X] [PseudoMetricSpace X] := Ico (0 : ℝ) 1 →ᵇ X

/-- What the paper uses of the Stokes flow of an open set `D`: `S t` is `e^{-tA_D}` on `X_D`,
`N t` is `e^{-tA_D} P_D` from `L²` to `X_D`, and `K t` is its extension to `L^{3/2}`. The
constant `C` does not depend on `D`. -/
structure IsStokesFlow (C : ℝ) (D : Set E) (vel : L2G →L[ℝ] L6) (S : ℝ → Xs D →L[ℝ] Xs D)
    (N : ℝ → L2 →L[ℝ] Xs D) (K : ℝ → L32 →L[ℝ] Xs D) : Prop where
  S_zero : S 0 = 1
  S_add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s ∘L S t
  S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1
  S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)
  S_symm : ∀ t, 0 ≤ t → ∀ x y : Xs D, inner ℝ (S t x) y = inner ℝ x (S t y)
  N_norm : ∀ t, 0 < t → ‖N t‖ ≤ t ^ (-(1 / 2) : ℝ)
  N_add : ∀ s t, 0 ≤ s → 0 < t → N (s + t) = S s ∘L N t
  N_cont : ∀ x, ContinuousOn (fun t => N t x) (Ioi 0)
  /-- `N` does not see the part of its input that is orthogonal to the test fields -/
  N_perp : ∀ t, 0 < t → ∀ h : L2, (∀ φ, IsTestField D φ → ∫ x, inner ℝ (h x) (φ x) = 0) →
    N t h = 0
  N_test : ∀ t, 0 < t → ∀ φ, IsTestField D φ → ∀ (a : L2) (g : Xs D), ⇑a =ᵐ[volume] φ →
    ⇑(g : L2G) =ᵐ[volume] grad φ → N t a = S t g
  K_norm : ∀ t, 0 < t → ‖K t‖ ≤ C * t ^ (-(3 / 4) : ℝ)
  K_add : ∀ s t, 0 ≤ s → 0 < t → K (s + t) = S s ∘L K t
  K_cont : ∀ x, ContinuousOn (fun t => K t x) (Ioi 0)
  K_eq_N : ∀ t, 0 < t → ∀ (a : L2) (f : L32), ⇑a =ᵐ[volume] f → K t f = N t a
  /-- Variation of constants for a path of solenoidal test fields that is differentiable in
  time in `L²`, with residual `g = ∂ₜV - ΔV`. -/
  duhamel_smooth : ∀ (b : ℝ) (V : ℝ → E → E) (a a' g : ℝ → L2) (v : ℝ → Xs D), 0 ≤ b →
    (∀ t ∈ Icc 0 b, IsTestField D (V t)) → (∀ t ∈ Icc 0 b, ⇑(a t) =ᵐ[volume] V t) →
    (∀ t ∈ Icc 0 b, HasDerivWithinAt a (a' t) (Icc 0 b) t) → ContinuousOn g (Icc 0 b) →
    (∀ t ∈ Icc 0 b, ⇑(g t) =ᵐ[volume] fun x => a' t x - lap (V t) x) →
    ContinuousOn v (Icc 0 b) → (∀ t ∈ Icc 0 b, ⇑(v t : L2G) =ᵐ[volume] grad (V t)) →
    ∀ t ∈ Icc 0 b, v t = S t (v 0) + ∫ s in (0 : ℝ)..t, N (t - s) (g s)
  /-- In a bounded set the weak formulation against solenoidal test fields is equivalent to
  the integral equation. -/
  weak_iff_mild : Bornology.IsBounded D → ∀ (b : ℝ) (w : ℝ → Xs D) (F : ℝ → L32), 0 ≤ b → ContinuousOn w (Icc 0 b) →
    ContinuousOn F (Icc 0 b) →
    ((∀ φ, IsTestField D φ → ∀ t ∈ Icc 0 b,
      (∫ x, inner ℝ (vel (w t) x) (φ x)) - ∫ x, inner ℝ (vel (w 0) x) (φ x)
        = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (F s x) (φ x))
            - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x))) ↔
      ∀ t ∈ Icc 0 b, w t = S t (w 0) + ∫ s in (0 : ℝ)..t, K (t - s) (F s))

end NoSlip
