-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pressure.Param
public import NoSlip.Defs

/-!
# The closed domain near its wall

Near each point of the closed domain there is a ball inside the domain that sees all nearby
points of the closed domain: the half-open segments towards the ball lie in the domain. This
gives unique derivatives up to the wall and short connections inside the closed domain.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace NoSlip

/-- The ball of radius `r` about `x₁` sees all points of the closed domain near `x₀`. -/
def pressure_Sees (Ω : Set E) (x₀ x₁ : E) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x ∈ closure Ω ∩ ball x₀ r, ∀ y ∈ ball x₁ r, ∀ s ∈ Ioc (0 : ℝ) 1, x + s • (y - x) ∈ Ω

theorem pressure_exists_sees {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {x₀ : E}
    (hx₀ : x₀ ∈ closure Ω) : ∃ x₁ r, pressure_Sees Ω x₀ x₁ r := by
  by_cases hin : x₀ ∈ Ω
  · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hin
    exact ⟨x₀, r, hr, fun x hx y hy s hs =>
      hrΩ ((convex_ball x₀ r).add_smul_sub_mem hx.2 hy ⟨hs.1.le, hs.2⟩)⟩
  obtain ⟨ρ, U, hU, hxU, hρ, hρ', hΩU⟩ :=
    hΩ.smooth_boundary x₀ (by rw [hΩ.isOpen.frontier_eq]; exact ⟨hx₀, hin⟩)
  set A := fderiv ℝ ρ x₀ with hA
  obtain ⟨v₀, hv₀⟩ : ∃ v, A v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hρ' (ContinuousLinearMap.ext hcon)
  obtain ⟨v, hv⟩ : ∃ v, A v = -1 := ⟨-(A v₀)⁻¹ • v₀, by simp [hv₀]⟩
  set M := ‖v‖ + 1 with hM
  have hM1 : 1 ≤ M := by have := norm_nonneg v; linarith
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hst : HasStrictFDerivAt ρ A x₀ := (hρ.contDiffAt (x := x₀)).hasStrictFDerivAt_fderiv hinf
  have hlo := hst.isLittleO.def (c := 1 / (4 * M)) (by positivity)
  rw [nhds_prod_eq] at hlo
  obtain ⟨R, hR, hRb⟩ : ∃ R > 0, ball x₀ R ⊆ U ∧ ∀ y ∈ ball x₀ R, ∀ z ∈ ball x₀ R,
      ‖ρ y - ρ z - A (y - z)‖ ≤ 1 / (4 * M) * ‖y - z‖ := by
    obtain ⟨V, hV, hVb⟩ := Filter.mem_prod_self_iff.1 hlo
    obtain ⟨R, hR, hRb⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hU.mem_nhds hxU))
    exact ⟨R, hR, fun y hy => (hRb hy).2, fun y hy z hz => hVb (mk_mem_prod (hRb hy).1 (hRb hz).1)⟩
  obtain ⟨hRU, hRb⟩ := hRb
  -- the ball about `x₀ + τ v` with radius `c τ`
  set τ := R / (2 * M) with hτ
  have hτ0 : 0 < τ := by positivity
  set c := 1 / (4 * (‖A‖ + 1)) with hc
  have hA0 := norm_nonneg A
  have hc0 : 0 < c := by positivity
  have hc4 : c ≤ 1 / 4 := by
    rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcA : ‖A‖ * c ≤ 1 / 4 := by
    rw [hc, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hτM : τ * M = R / 2 := by rw [hτ]; field_simp
  refine ⟨x₀ + τ • v, c * τ, by positivity, ?_⟩
  rintro x ⟨hx, hxb⟩ y hyb s hs
  rw [mem_ball, dist_eq_norm] at hxb hyb
  have hv1 : ‖τ • v‖ = τ * (M - 1) := by rw [norm_smul, Real.norm_of_nonneg hτ0.le, hM]; ring
  have hxR : x ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm]; nlinarith
  have hyR : y ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm]
    have : y - x₀ = (y - (x₀ + τ • v)) + τ • v := by abel
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hv1]; nlinarith
  have hsR : x + s • (y - x) ∈ ball x₀ R :=
    (convex_ball x₀ R).add_smul_sub_mem hxR hyR ⟨hs.1.le, hs.2⟩
  have hρx : ρ x ≤ 0 := by
    have hx' : x ∈ closure (Ω ∩ U) := by
      rw [inter_comm]
      exact hU.inter_closure ⟨hRU hxR, hx⟩
    refine closure_minimal (fun y hy => ?_) (isClosed_le hρ.continuous continuous_const) hx'
    rw [hΩU] at hy
    exact hy.2.le
  have hdec : y - x = τ • v + ((y - (x₀ + τ • v)) - (x - x₀)) := by abel
  have hnorm : ‖y - x‖ ≤ τ * M := by
    rw [hdec]
    have h1 := norm_add_le (τ • v) ((y - (x₀ + τ • v)) - (x - x₀))
    have h2 := norm_sub_le (y - (x₀ + τ • v)) (x - x₀)
    rw [hv1] at h1
    nlinarith
  have hAy : A (y - x) ≤ -τ / 2 := by
    rw [hdec, map_add, map_smul, hv]
    have h1 := A.le_opNorm ((y - (x₀ + τ • v)) - (x - x₀))
    have h2 := norm_sub_le (y - (x₀ + τ • v)) (x - x₀)
    have h3 := (Real.le_norm_self _).trans h1
    have h4 : ‖A‖ * ‖(y - (x₀ + τ • v)) - (x - x₀)‖ ≤ ‖A‖ * (2 * (c * τ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    have h5 : ‖A‖ * (2 * (c * τ)) = (‖A‖ * c) * (2 * τ) := by ring
    have h6 : (‖A‖ * c) * (2 * τ) ≤ 1 / 4 * (2 * τ) :=
      mul_le_mul_of_nonneg_right hcA (by positivity)
    simp only [smul_eq_mul]
    linarith
  have hmain := hRb _ hsR x hxR
  have hsub : x + s • (y - x) - x = s • (y - x) := by abel
  rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg hs.1.le, smul_eq_mul] at hmain
  have h7 := (Real.le_norm_self _).trans hmain
  have h8 : 1 / (4 * M) * (s * ‖y - x‖) ≤ s * (τ / 4) := by
    have : 1 / (4 * M) * (s * ‖y - x‖) ≤ 1 / (4 * M) * (s * (τ * M)) := by
      have := hs.1.le
      gcongr
    refine this.trans (le_of_eq ?_)
    field_simp
  have hneg : ρ (x + s • (y - x)) < 0 := by nlinarith [mul_pos hs.1 hτ0, mul_le_mul_of_nonneg_left hAy hs.1.le]
  have : x + s • (y - x) ∈ Ω ∩ U := by rw [hΩU]; exact ⟨hRU hsR, hneg⟩
  exact this.1

theorem pressure_uniqueDiffOn_closure {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x₀ hx₀
  obtain ⟨x₁, r, hr, h⟩ := pressure_exists_sees hΩ hx₀
  have hsub : convexHull ℝ (insert x₀ (ball x₁ r)) ⊆ closure Ω := by
    rw [convexHull_insert ⟨x₁, mem_ball_self hr⟩, (convex_ball x₁ r).convexHull_eq]
    intro z hz
    obtain ⟨x, hx, y, hy, hzxy⟩ := mem_convexJoin.1 hz
    rw [mem_singleton_iff] at hx
    subst hx
    rw [segment_eq_image'] at hzxy
    obtain ⟨s, hs, rfl⟩ := hzxy
    rcases hs.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hx₀
    · exact subset_closure (h x ⟨hx₀, mem_ball_self hr⟩ y hy s ⟨h0, hs.2⟩)
  refine (uniqueDiffWithinAt_convex (convex_convexHull ℝ _) ?_ ?_).mono hsub
  · exact ⟨x₁, interior_mono ((subset_insert _ _).trans (subset_convexHull ℝ _))
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩
  · exact subset_closure (subset_convexHull ℝ _ (mem_insert _ _))

theorem pressure_joined_closure {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    pressure_Joined (closure Ω) := by
  intro x₀ hx₀
  obtain ⟨x₁, r, hr, h⟩ := pressure_exists_sees hΩ hx₀
  have hseg : ∀ x ∈ closure Ω ∩ ball x₀ r, ∀ y ∈ ball x₁ r, ∀ s ∈ Icc (0 : ℝ) 1,
      segment ℝ x (x + s • (y - x)) ⊆ closure Ω := by
    intro x hx y hy s hs z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have : x + t • (x + s • (y - x) - x) = x + (t * s) • (y - x) := by
      rw [add_sub_cancel_left, smul_smul]
    simp only [this]
    rcases (mul_nonneg ht.1 hs.1).eq_or_lt with h0 | h0
    · simpa [← h0] using hx.1
    · exact subset_closure (h x hx y hy _ ⟨h0, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩)
  set L := ‖x₁ - x₀‖ + r with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 / r * L + 1, by positivity, ?_⟩
  have hball : ∀ᶠ z in 𝓝[closure Ω] x₀, z ∈ ball x₀ (r / 2) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))
  filter_upwards [hball, self_mem_nhdsWithin] with z hzb hz
  rw [mem_ball, dist_eq_norm] at hzb
  by_cases hzx : z = x₀
  · subst hzx
    exact ⟨z, by simpa using hz, by simpa using hz, by simp⟩
  have hd : 0 < ‖z - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  set s := 2 / r * ‖z - x₀‖ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_mul_eq_mul_div, div_le_one hr]; linarith
  have hzr : z ∈ closure Ω ∩ ball x₀ r := ⟨hz, by rw [mem_ball, dist_eq_norm]; linarith⟩
  -- the common point of the two segments
  set y₀ := x₀ + s⁻¹ • (z + s • (x₁ - z) - x₀) with hy₀
  have hy₀b : y₀ ∈ ball x₁ r := by
    have e1 : y₀ - x₁ = (s⁻¹ * (1 - s)) • (z - x₀) := by
      have e2 : z + s • (x₁ - z) - x₀ = (1 - s) • (z - x₀) + s • (x₁ - x₀) := by module
      rw [hy₀, e2, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
      abel
    rw [mem_ball, dist_eq_norm, e1, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.2 hs0.le) (by linarith))]
    have e3 : s⁻¹ * ‖z - x₀‖ = r / 2 := by rw [hs]; field_simp
    have e4 : s⁻¹ * (1 - s) * ‖z - x₀‖ = (1 - s) * (r / 2) := by rw [← e3]; ring
    rw [e4]
    nlinarith
  have hw : x₀ + s • (y₀ - x₀) = z + s • (x₁ - z) := by
    rw [hy₀, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]; abel
  refine ⟨z + s • (x₁ - z), ?_, ?_, ?_⟩
  · rw [← hw]
    exact hseg x₀ ⟨hx₀, mem_ball_self hr⟩ y₀ hy₀b s ⟨hs0.le, hs1⟩
  · rw [segment_symm]
    exact hseg z hzr x₁ (mem_ball_self hr) s ⟨hs0.le, hs1⟩
  · have e5 : z + s • (x₁ - z) - x₀ = (z - x₀) + s • (x₁ - z) := by abel
    have e6 : ‖x₁ - z‖ ≤ L := by
      have : x₁ - z = (x₁ - x₀) - (z - x₀) := by abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith
    rw [e5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    have : s * ‖x₁ - z‖ ≤ s * L := mul_le_mul_of_nonneg_left e6 hs0.le
    calc _ ≤ ‖z - x₀‖ + s * L := by linarith
      _ = _ := by rw [hs]; ring

end NoSlip
