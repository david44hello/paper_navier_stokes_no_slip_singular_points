-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Paper.Statements

/-!
# Theorem 1.2 for a fixed finite set of points

The abstract of the paper and the remark after Theorem 1.2 speak about one fixed nonempty finite
set of interior points and small final times. The separation and wall conditions of the theorem
then hold by themselves, and the initial velocities converge to the background.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The wall of a smooth bounded domain is not empty. -/
theorem frontier_nonempty {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) : (frontier Ω).Nonempty := by
  refine nonempty_frontier_iff.2 ⟨hΩ.isConnected.nonempty, fun h => ?_⟩
  exact NormedSpace.unbounded_univ ℝ E (h ▸ hΩ.isBounded)

/-- Finitely many different points of a domain have a positive distance from the wall and from
each other. -/
theorem exists_separation {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {N : ℕ} {x : Fin N → E}
    (hx : ∀ j, x j ∈ Ω) (hinj : Function.Injective x) :
    ∃ d : ℝ, 0 < d ∧ (∀ j, d ≤ infDist (x j) (frontier Ω)) ∧ ∀ i j, i ≠ j → d ≤ dist (x i) (x j) := by
  have hwall : ∀ j, (0 : Fin N → ℝ) j < infDist (x j) (frontier Ω) := fun j => by
    refine (isClosed_frontier.notMem_iff_infDist_pos (frontier_nonempty hΩ)).1 fun h => ?_
    rw [hΩ.isOpen.frontier_eq] at h
    exact h.2 (hx j)
  have hpair : ∀ q : {q : Fin N × Fin N // q.1 ≠ q.2},
      (0 : {q : Fin N × Fin N // q.1 ≠ q.2} → ℝ) q < dist (x q.1.1) (x q.1.2) := fun q =>
    dist_pos.2 fun h => q.2 (hinj h)
  obtain ⟨d₁, hd₁, h₁⟩ := Pi.exists_forall_pos_add_lt hwall
  obtain ⟨d₂, hd₂, h₂⟩ := Pi.exists_forall_pos_add_lt hpair
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun j => ?_, fun i j hij => ?_⟩
  · have := h₁ j
    simp only [Pi.zero_apply, zero_add] at this
    exact (min_le_left _ _).trans this.le
  · have := h₂ ⟨(i, j), hij⟩
    simp only [Pi.zero_apply, zero_add] at this
    exact (min_le_right _ _).trans this.le

/-- A positive power of the diffusion length tends to zero with the final time. -/
theorem tendsto_length_rpow (C ν : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T : ℝ => ENNReal.ofReal (C * ν * √(ν * T) ^ r)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun T : ℝ => ENNReal.ofReal (C * ν * √(ν * T) ^ r) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ => Or.inr hr.le))
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [Real.zero_rpow hr.ne'] using h

/-- **Theorem 1.2 for a fixed set of points,** as in the abstract. The hypotheses are those of
Theorem 1.2. The number `K` depends only on the profile and on the number of points. Let `s` be a
finite set of `N ≥ 1` points of the domain `Ω`, and let `b` be a smooth solenoidal field on the
closed domain that vanishes on the wall. For all small `T > 0` there is an initial velocity
`u₀ T` for which the unforced no-slip equations have a solution on `[0, T)` whose singular set at
time `T` is exactly `s`. It agrees with `b` outside the balls of radius `K √(ν T) / 4` about the
points of `s`, and for `1 ≤ q < 3` it converges to `b` in `L^q` as `T` decreases to zero. -/
theorem prescribed_points (hAB1 : AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : AlpogeBuckmaster_4_3) (hSol : Solonnikov_1_1) (hSSS : SereginShilkinSolonnikov_1_2) (hGaldi : Galdi_5_2) (P : Profile) (N : ℕ) (hN : 1 ≤ N) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Ω : Set E) (ν : ℝ) (b : E → E) (s : Finset E),
      IsSmoothBoundedDomain Ω → 0 < ν → IsNoSlipField Ω b → s.card = N → ↑s ⊆ Ω →
      ∃ (T₀ : ℝ) (u₀ : ℝ → E → E), 0 < T₀ ∧
        (∀ T, 0 < T → T < T₀ → IsNoSlipField Ω (u₀ T) ∧
          (∃ (u : ℝ → E → E) (p : ℝ → E → ℝ), IsNoSlipSolution ν T Ω (u₀ T) u p ∧
            {z | z ∈ closure Ω ∧ IsSingularAt Ω T u z} = ↑s) ∧
          ∀ z ∈ closure Ω, (∀ y ∈ s, K * √(ν * T) / 4 ≤ dist z y) → u₀ T z = b z) ∧
        ∀ q, 1 ≤ q → q < 3 → Tendsto (fun T => eLpNorm (fun z => u₀ T z - b z) (ENNReal.ofReal q)
          (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨K, θ, c₁, c₂, Cp, Cs, hK, -, -, -, -, h⟩ :=
    theorem_1_2 hAB1 hAB3 hSol hSSS hGaldi P N hN
  refine ⟨K, hK, fun Ω ν b s hΩ hν hb hs hsΩ => ?_⟩
  obtain ⟨T₁, hT₁, h⟩ := h Ω ν b hΩ hν hb
  set x : Fin N → E := fun j => (s.equivFinOfCardEq hs).symm j with hx
  have hxs : range x = ↑s := by
    rw [hx, show (fun j => ((s.equivFinOfCardEq hs).symm j : E))
      = Subtype.val ∘ (s.equivFinOfCardEq hs).symm from rfl, range_comp,
      (s.equivFinOfCardEq hs).symm.range_eq_univ, image_univ, Subtype.range_coe_subtype]
    rfl
  have hxΩ : ∀ j, x j ∈ Ω := fun j => hsΩ (hxs ▸ mem_range_self j)
  have hinj : Function.Injective x :=
    Subtype.val_injective.comp (s.equivFinOfCardEq hs).symm.injective
  obtain ⟨d, hd, hwall, hpair⟩ := exists_separation hΩ hxΩ hinj
  have hK0 : 0 < K := one_pos.trans_le hK
  have hsmall : ∀ T, 0 < T → T < d ^ 2 / (ν * K ^ 2) → K * √(ν * T) ≤ d := by
    intro T hT hTd
    have h1 : T * (ν * K ^ 2) < d ^ 2 := (lt_div_iff₀ (by positivity)).1 hTd
    have h2 : √(ν * T) ≤ d / K := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    calc K * √(ν * T) ≤ K * (d / K) := by gcongr
      _ = d := by field_simp
  have hT₀ : 0 < min T₁ (d ^ 2 / (ν * K ^ 2)) := lt_min hT₁ (by positivity)
  have hall : ∀ T, 0 < T ∧ T < min T₁ (d ^ 2 / (ν * K ^ 2)) → _ := fun T hT =>
    h T x hT.1 (hT.2.trans_le (min_le_left _ _)) hxΩ
      (fun j => (hsmall T hT.1 (hT.2.trans_le (min_le_right _ _))).trans (hwall j))
      (fun i j hij => (hsmall T hT.1 (hT.2.trans_le (min_le_right _ _))).trans (hpair i j hij))
  choose! u₀ u p hu using hall
  refine ⟨min T₁ (d ^ 2 / (ν * K ^ 2)), u₀, hT₀, fun T hT hTT => ?_, fun q hq hq3 => ?_⟩
  · obtain ⟨h1, h2, -, h4, h5, -⟩ := hu T ⟨hT, hTT⟩
    refine ⟨h1, ⟨u T, p T, h2, h4.trans hxs⟩, fun z hz hzs => ?_⟩
    by_contra hne
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h5 (subset_closure ⟨hz, sub_ne_zero.2 hne⟩))
    exact absurd (hzs (x j) (Finset.mem_coe.1 (hxs ▸ mem_range_self j))) (not_le.2 hj)
  · have hr : 0 < 3 / q - 1 := by
      rw [sub_pos, lt_div_iff₀ (by linarith)]
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_length_rpow (Cp q) ν hr) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hT₀] with T hT
    exact (hu T hT).2.2.2.2.2.1 q hq hq3

end NoSlip
