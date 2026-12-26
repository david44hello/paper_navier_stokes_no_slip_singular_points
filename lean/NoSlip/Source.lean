-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# The quadratic source is a bounded bilinear map

Hölder's inequality with the exponents `6`, `2` and `3/2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- One half and one sixth add up to two thirds. -/
theorem response_holderTriple : ENNReal.HolderTriple 6 2 (3 / 2) := by
  refine ⟨?_⟩
  rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp))]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness),
    ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- The contraction `(v, h) ↦ ∑ i, v i • h i` of a vector with a gradient. -/
def response_contract : E →L[ℝ] G →L[ℝ] E :=
  ∑ i : Fin 3, ((ContinuousLinearMap.lsmul ℝ ℝ).comp
    (EuclideanSpace.proj i : E →L[ℝ] ℝ)).bilinearComp (ContinuousLinearMap.id ℝ E)
      (PiLp.proj 2 (fun _ : Fin 3 => E) i : G →L[ℝ] E)

theorem response_contract_apply (v : E) (h : G) :
    response_contract v h = ∑ i, v i • h i := by
  simp [response_contract]

/-- The symmetrization of a bounded bilinear map, with the factor of the source. -/
theorem response_symmetrize {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] X →L[ℝ] Z) :
    ∃ Q : X →L[ℝ] X →L[ℝ] Z, ∀ g h, Q g h = (-(1 / 2) : ℝ) • (B g h + B h g) :=
  ⟨(-(1 / 2) : ℝ) • (B + B.flip), fun g h => by simp⟩

/-- The source as a bounded bilinear map from the energy space to `L^(3/2)`. -/
theorem exists_sourceMap (vel : L2G →L[ℝ] L6) : ∃ Q : L2G →L[ℝ] L2G →L[ℝ] L32,
    ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h := by
  have := response_holderTriple
  let B : L2G →L[ℝ] L2G →L[ℝ] L32 :=
    (response_contract.holderL (volume : Measure E) 6 2 (3 / 2)).comp vel
  have hB : ∀ g h, ⇑(B g h) =ᵐ[volume] fun x => ∑ i, vel g x i • h x i := by
    intro g h
    filter_upwards [response_contract.coeFn_holder (r := 3 / 2) (vel g) h] with x hx
    rw [← response_contract_apply]
    exact hx
  obtain ⟨Q, hQ⟩ := response_symmetrize B
  refine ⟨Q, fun g h => ?_⟩
  rw [hQ]
  filter_upwards [Lp.coeFn_smul (-(1 / 2) : ℝ) (B g h + B h g), Lp.coeFn_add (B g h) (B h g),
    hB g h, hB h g] with x h2 h3 h4 h5
  rw [h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, pathSource, source, Finset.sum_add_distrib]

end NoSlip
