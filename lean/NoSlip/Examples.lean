-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Paper.Statements

/-!
# An example: a swirling flow in the unit ball

The unit ball is a smooth bounded domain, and `b x = (1 - |x|²) (-x₂, x₁, 0)` is a nonzero smooth
solenoidal field that vanishes on the sphere. Theorem 1.2 applies to this background with one
prescribed singular point, the center. So the conditions on the domain, the background and the
points can be met together by a background that is not at rest. That the singular flow exists still
rests on the profile and the five cited results.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The function `|x|² - 1` that defines the unit ball. -/
def ballFun (x : E) : ℝ := ‖x‖ ^ 2 - 1

theorem ballFun_contDiff : ContDiff ℝ ∞ ballFun := (contDiff_norm_sq ℝ).sub contDiff_const

theorem ballFun_hasFDerivAt (x : E) :
    HasFDerivAt ballFun ((2 : ℝ) • (innerSL ℝ x : E →L[ℝ] ℝ)) x := by
  change HasFDerivAt (fun y : E => ‖y‖ ^ 2 - 1) _ x
  simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt

/-- The unit ball is a bounded connected open set with smooth boundary. -/
theorem unitBall_isSmoothBoundedDomain : IsSmoothBoundedDomain (ball (0 : E) 1) where
  isOpen := isOpen_ball
  isConnected := (convex_ball (0 : E) 1).isConnected ⟨0, mem_ball_self one_pos⟩
  isBounded := isBounded_ball
  smooth_boundary x hx := by
    rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hx
    refine ⟨ballFun, univ, isOpen_univ, mem_univ x, ballFun_contDiff, fun h => ?_, ?_⟩
    · have h1 := congrArg (fun L : E →L[ℝ] ℝ => L x) h
      rw [(ballFun_hasFDerivAt x).fderiv] at h1
      simp [hx] at h1
    · ext y
      simp only [inter_univ, mem_ball_zero_iff, mem_univ, true_and, mem_ofPred_eq, ballFun]
      rw [sub_neg, sq_lt_one_iff₀ (norm_nonneg y)]

/-- The rotation field `(-x₂, x₁, 0)`. -/
def rotation : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![-x 1, x 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem rotation_apply (x : E) : rotation x = WithLp.toLp 2 ![-x 1, x 0, 0] := rfl

/-- The swirling background `(1 - |x|²) (-x₂, x₁, 0)`. -/
def swirl (x : E) : E := (-ballFun x) • rotation x

theorem swirl_contDiff : ContDiff ℝ ∞ swirl := ballFun_contDiff.neg.smul rotation.contDiff

theorem swirl_divg (x : E) : divg swirl x = 0 := by
  have h : HasFDerivAt swirl ((-ballFun x) • rotation
      + (-((2 : ℝ) • (innerSL ℝ x : E →L[ℝ] ℝ))).smulRight (rotation x)) x :=
    (ballFun_hasFDerivAt x).neg.smul rotation.hasFDerivAt
  unfold divg
  rw [h.fderiv]
  simp [Fin.sum_univ_three, ee, rotation_apply, EuclideanSpace.inner_single_right]
  ring

/-- The swirling background is a smooth solenoidal field on the closed unit ball and vanishes on
the sphere. -/
theorem swirl_isNoSlipField : IsNoSlipField (ball (0 : E) 1) swirl where
  smooth := swirl_contDiff.contDiffOn
  div_free x _ := swirl_divg x
  no_slip x hx := by
    rw [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hx
    simp [swirl, ballFun, hx]

/-- The swirling background is not zero. -/
theorem swirl_ne_zero : ∃ x ∈ ball (0 : E) 1, swirl x ≠ 0 := by
  refine ⟨(1 / 2 : ℝ) • ee 0, ?_, fun h => ?_⟩
  · rw [mem_ball_zero_iff, norm_smul]
    simp [ee]
    norm_num
  · have h1 := congrArg (fun v : E => v 1) h
    simp [swirl, ballFun, rotation_apply, ee, norm_smul] at h1
    norm_num at h1

/-- Theorem 1.2 for the swirling background in the unit ball and one prescribed point, the center.
The hypotheses are those of Theorem 1.2. For every viscosity and all small times `T` there is a
no-slip flow whose singular set at time `T` is the center alone, and its initial velocity agrees
with the swirling background outside a ball about the center that shrinks with `T`. -/
theorem swirl_example (hAB1 : AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : AlpogeBuckmaster_4_3) (hSol : Solonnikov_1_1) (hSSS : SereginShilkinSolonnikov_1_2) (hGaldi : Galdi_5_2) (P : Profile) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ν : ℝ, 0 < ν → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, 0 < T → T < T₀ →
      ∃ (u₀ : E → E) (u : ℝ → E → E) (p : ℝ → E → ℝ),
        IsNoSlipSolution ν T (ball 0 1) u₀ u p ∧
        {z | z ∈ closure (ball (0 : E) 1) ∧ IsSingularAt (ball 0 1) T u z} = {0} ∧
        closure {z | z ∈ closure (ball (0 : E) 1) ∧ u₀ z - swirl z ≠ 0}
          ⊆ ball 0 (K * √(ν * T) / 4) := by
  obtain ⟨K, θ, c₁, c₂, Cp, Cs, hK, -, -, -, -, h⟩ :=
    theorem_1_2 hAB1 hAB3 hSol hSSS hGaldi P 1 le_rfl
  refine ⟨K, hK, fun ν hν => ?_⟩
  obtain ⟨T₀, hT₀, h⟩ := h (ball 0 1) ν swirl unitBall_isSmoothBoundedDomain hν swirl_isNoSlipField
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨min T₀ (1 / (ν * K ^ 2)), by positivity, fun T hT hTT => ?_⟩
  have hsmall : K * √(ν * T) ≤ 1 := by
    have h1 : T * (ν * K ^ 2) < 1 := (lt_div_iff₀ (by positivity)).1 (hTT.trans_le (min_le_right _ _))
    have h2 : √(ν * T) ≤ 1 / K := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      nlinarith
    calc K * √(ν * T) ≤ K * (1 / K) := by gcongr
      _ = 1 := by field_simp
  have hdist : infDist (0 : E) (frontier (ball (0 : E) 1)) = 1 := by
    rw [frontier_ball (0 : E) one_ne_zero]
    have hne : (sphere (0 : E) 1).Nonempty := ⟨ee 0, by simp [ee]⟩
    refine le_antisymm ?_ ((le_infDist hne).2 fun y hy => ?_)
    · refine (infDist_le_dist_of_mem (y := ee 0) (by simp [ee])).trans_eq ?_
      simp [ee]
    · rw [mem_sphere_zero_iff_norm] at hy
      rw [dist_zero_left, hy]
  obtain ⟨u₀, u, p, -, hsol, -, hsing, hsupp, -⟩ := h T (fun _ => 0) hT (hTT.trans_le (min_le_left _ _))
    (fun _ => mem_ball_self one_pos) (fun _ => by rw [hdist]; exact hsmall)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  refine ⟨u₀, u, p, hsol, ?_, ?_⟩
  · rw [hsing]
    ext z
    simp
  · refine hsupp.trans (iUnion_subset fun _ => le_rfl)

end NoSlip
