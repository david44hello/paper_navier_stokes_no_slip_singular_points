-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Dilation
public import NoSlip.Norms
public import NoSlip.Scaled
public import NoSlip.Smoothness

/-!
# Theorem 1.2

Any nonempty finite set of interior points is the entire singular set, at the first singular
time, of an unforced no-slip Navier-Stokes flow, given a profile and five cited results.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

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
  classical
  obtain ⟨R, θ, c₁, c₂, η, A, hR, hθ, hθ1, hc₁, hc₂, hη, hA, hscaled⟩ :=
    scaled_solution hAB1 hAB3 hSol hSSS (smoothness_up_to_wall hGaldi) P N hN
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨hLp, hHs⟩ := change_bounds (N := N) hR0 hA
  choose! Cp hCp using hLp
  choose! Cs hCs using hHs
  refine ⟨10 * R, θ, c₁, c₂, Cp, Cs, by linarith, hθ, hθ1, hc₁, hc₂, ?_⟩
  intro Ω ν b hΩ hν hb
  -- the choice of `T₀`
  have hGfin : gradSq Ω b < ⊤ := main_gradSq_lt_top hΩ.isOpen hΩ.isBounded hb.smooth
  obtain ⟨m, hm, hm1, hmG⟩ := main_small_length hν hη hGfin
  refine ⟨m ^ 2 / ν, by positivity, ?_⟩
  intro T x hT hTT hxΩ hxwall hxx
  obtain ⟨l, hl⟩ : ∃ l, l = √(ν * T) := ⟨_, rfl⟩
  rw [← hl] at hxwall hxx ⊢
  have hνT : 0 < ν * T := mul_pos hν hT
  have hl0 : 0 < l := hl ▸ Real.sqrt_pos.2 hνT
  have hlm : l ≤ m := by
    rw [hl]
    refine Real.sqrt_le_iff.2 ⟨hm.le, ?_⟩
    rw [lt_div_iff₀ hν] at hTT
    linarith
  have hl1 : l ≤ 1 := hlm.trans hm1
  -- the scaled problem
  obtain ⟨D, hD⟩ : ∃ D, D = (fun z : E => l • z) ⁻¹' Ω := ⟨_, rfl⟩
  have hDdom : IsSmoothBoundedDomain D := hD ▸ domain_smul hΩ hl0
  have hDback : (fun z : E => l⁻¹ • z) ⁻¹' D = Ω := by
    ext z
    simp [hD, smul_smul, hl0.ne']
  have hhfield : IsNoSlipField D (fun z => (l / ν) • b (l • z)) :=
    hD ▸ main_field_dilate hb hl0.ne' _
  have hhgrad : gradSq D (fun z => (l / ν) • b (l • z)) ≤ ENNReal.ofReal (η ^ 2) := by
    rw [hD, main_gradSq_dilate b hl0]
    have h1 : (l / ν) ^ 2 / l = l / ν ^ 2 := by field_simp
    rw [h1]
    exact hmG l hl0 hlm
  have hballs : ∀ j, closedBall (l⁻¹ • x j) (4 * R) ⊆ D := by
    intro j z hz
    rw [hD]
    refine main_closedBall_subset hΩ.isOpen (hxΩ j) (r := 4 * R * l) (by positivity)
      (lt_of_lt_of_le ?_ (hxwall j)) ?_
    · nlinarith [mul_pos hR0 hl0]
    · rw [mem_closedBall, ← main_dist_dilate hl0]
      rw [mem_closedBall] at hz
      nlinarith
  have hdisj : Pairwise fun i j =>
      Disjoint (closedBall (l⁻¹ • x i) (4 * R)) (closedBall (l⁻¹ • x j) (4 * R)) := by
    intro i j hij
    refine closedBall_disjoint_closedBall ?_
    have h1 := hxx i j hij
    rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hl0).le, inv_mul_eq_div, lt_div_iff₀ hl0]
    nlinarith [mul_pos hR0 hl0]
  obtain ⟨e, u, p, he, hfield, hsol, huniq, hsing, hrate⟩ :=
    hscaled D (fun j => l⁻¹ • x j) _ hDdom hballs hdisj hhfield hhgrad
  -- the initial velocity in the physical variables
  obtain ⟨d, hd⟩ : ∃ d : E → E, d = fun z =>
    (l / ν) • b (l • z) + ∑ j, e j (z - l⁻¹ • x j) := ⟨_, rfl⟩
  rw [← hd] at hfield hsol huniq
  have hdz : ∀ z, (ν / l) • d (l⁻¹ • z) = b z + (ν / l) • ∑ j, e j (l⁻¹ • z - l⁻¹ • x j) := by
    intro z
    have h1 : ν / l * (l / ν) = 1 := by field_simp
    rw [hd]
    simp only
    rw [smul_add, smul_smul, h1, one_smul, smul_inv_smul₀ hl0.ne']
  have hchange : (fun z => (ν / l) • d (l⁻¹ • z) - b z)
      = fun z => (ν / l) • ∑ j, e j (l⁻¹ • z - l⁻¹ • x j) := by
    funext z
    rw [hdz, add_sub_cancel_left]
  have hebound : ∀ j, ContDiff ℝ 1 (e j) ∧ tsupport (e j) ⊆ closedBall 0 R ∧
      ∀ z, ‖e j z‖ ≤ A ∧ ‖grad (e j) z‖ ≤ A := fun j =>
    ⟨(he j).1.smooth.of_le (by simp), (he j).1.support.trans ball_subset_closedBall, (he j).2⟩
  obtain ⟨hsol', hsing', hgrad'⟩ := solution_rescale hΩ hν hT hl (hD ▸ hsol)
  refine ⟨fun z => (ν / l) • d (l⁻¹ • z), fun t z => (ν / l) • u (t / T) (l⁻¹ • z),
    fun t z => (ν / l) ^ 2 * p (t / T) (l⁻¹ • z), ?_, hsol', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := main_field_dilate hfield (inv_ne_zero hl0.ne') (ν / l)
    rwa [hDback] at h1
  · -- uniqueness
    intro u' p' h' t ht z hz
    have h1 := solution_unscale hΩ hν hT hl h'
    have h2 : (fun z : E => (l / ν) • (ν / l) • d (l⁻¹ • l • z)) = d := by
      funext w
      have h3 : l / ν * (ν / l) = 1 := by field_simp
      rw [inv_smul_smul₀ hl0.ne', smul_smul, h3, one_smul]
    rw [h2, ← hD] at h1
    have h4 : t / T ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).2 ht.2⟩
    have h5 : l⁻¹ • z ∈ closure D := by
      rw [hD, main_closure_dilate hl0.ne', mem_preimage, smul_inv_smul₀ hl0.ne']
      exact hz
    have h6 := huniq _ _ h1 _ h4 h5
    simp only at h6 ⊢
    rw [← h6, smul_inv_smul₀ hl0.ne', mul_div_cancel₀ _ hT.ne', smul_smul]
    have h7 : ν / l * (l / ν) = 1 := by field_simp
    rw [h7, one_smul]
  · -- the singular set
    have hiff : ∀ z, (z ∈ closure Ω ∧
        IsSingularAt Ω T (fun t z => (ν / l) • u (t / T) (l⁻¹ • z)) z) ↔
        l⁻¹ • z ∈ range fun j => l⁻¹ • x j := by
      intro z
      have h2 := hsing' z
      rw [← hD] at h2
      rw [← hsing]
      change _ ↔ (l⁻¹ • z ∈ closure D ∧ IsSingularAt D 1 u (l⁻¹ • z))
      have h1 : l⁻¹ • z ∈ closure D ↔ z ∈ closure Ω := by
        rw [hD, main_closure_dilate hl0.ne', mem_preimage, smul_inv_smul₀ hl0.ne']
      rw [h1, h2]
    ext z
    refine (hiff z).trans ?_
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, smul_right_injective E (inv_ne_zero hl0.ne') hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  · -- the support of the change
    have hclosed : IsClosed (⋃ j, closedBall (x j) (R * l)) :=
      isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have hsub : {z | z ∈ closure Ω ∧ (ν / l) • d (l⁻¹ • z) - b z ≠ 0}
        ⊆ ⋃ j, closedBall (x j) (R * l) := by
      rintro z ⟨-, hz⟩
      rw [congrFun hchange z] at hz
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hz)
      refine mem_iUnion.2 ⟨j, ?_⟩
      have h1 := (hebound j).2.1 (subset_tsupport _ hj)
      rw [mem_closedBall_zero_iff, ← dist_eq_norm] at h1
      rw [mem_closedBall]
      rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hl0).le, inv_mul_eq_div,
        div_le_iff₀ hl0] at h1
      exact h1
    refine (closure_minimal hsub hclosed).trans (iUnion_mono fun j => ?_)
    refine closedBall_subset_ball ?_
    nlinarith [mul_pos hR0 hl0]
  · intro q hq _
    simp only
    rw [hchange]
    exact hCp q hq Ω ν l e _ hν hl0 hebound
  · intro s hs hs1
    simp only
    rw [hchange]
    exact hCs s hs hs1 Ω ν l e _ hν hl0 hl1 hebound
  · -- the rate of the gradient
    intro t ht htT
    have h1 : t / T ∈ Ico θ 1 := ⟨(le_div_iff₀ hT).2 ht, (div_lt_one hT).2 htT⟩
    have h2 := hrate _ h1
    rw [hgrad' t, ← hD, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    have hc : ∀ c : ℝ, 0 < c → ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ))
        = ENNReal.ofReal ((ν ^ 2 / l) ^ (1 / 2 : ℝ))
          * ENNReal.ofReal (c * (1 - t / T) ^ (-(1 / 4) : ℝ)) := by
      intro c _
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, main_rate hν hT hl htT, mul_left_comm]
    rw [hc c₁ hc₁, hc c₂ hc₂]
    exact ⟨mul_le_mul_right h2.1 _, mul_le_mul_right h2.2 _⟩

end NoSlip
