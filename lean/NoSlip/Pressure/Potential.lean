-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pressure.Domain
public import NoSlip.Pressure.Chain

/-!
# The potential of a field orthogonal to the solenoidal test fields

The potential at a point is the line integral along a polygon from a fixed base point. It is
extended to the wall by its limit. Near each point of the closed domain it is a constant in
space plus the line integral along one segment, which is smooth up to the wall.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace NoSlip

/-- `v t` is the line integral of `g t` along a polygon in `Ω` from `a` to the given point. -/
inductive pressure_Chain (Ω : Set E) (g : ℝ → E → E) (a : E) : E → (ℝ → ℝ) → Prop
  | refl : pressure_Chain Ω g a a fun _ => 0
  | step {x y : E} {v : ℝ → ℝ} : pressure_Chain Ω g a x v → segment ℝ x y ⊆ Ω →
      pressure_Chain Ω g a y fun t => v t + pressure_seg (g t) x y

theorem pressure_exists_chain {Ω : Set E} (ho : IsOpen Ω) (hc : IsConnected Ω) (g : ℝ → E → E)
    {a x : E} (ha : a ∈ Ω) (hx : x ∈ Ω) : ∃ v, pressure_Chain Ω g a x v := by
  have h1 : Relation.ReflTransGen (fun x y => segment ℝ x y ⊆ Ω) a x := by
    refine hc.isPreconnected.induction₂ (Relation.ReflTransGen fun x y => segment ℝ x y ⊆ Ω)
      ?_ (fun _ _ _ _ _ _ h h' => h.trans h') ?_ ha hx
    · intro y hy
      obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 ho y hy
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr)] with z hz
      exact .single (((convex_ball y r).segment_subset (mem_ball_self hr) hz).trans hrΩ)
    · intro y z _ hz h
      clear hz
      induction h with
      | refl => exact .refl
      | tail _ h' ih => exact .head (by rwa [segment_symm]) ih
  induction h1 with
  | refl => exact ⟨_, .refl⟩
  | tail _ h' ih =>
    obtain ⟨v, hv⟩ := ih (h' (left_mem_segment _ _ _))
    exact ⟨_, hv.step h'⟩

theorem pressure_chain_carries {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {g : ℝ → E → E} {t : ℝ} (hg : ContinuousOn (g t) (closure Ω)) {a x : E} {v : ℝ → ℝ}
    (h : pressure_Chain Ω g a x v) : pressure_Carries Ω (g t) a x (v t) := by
  induction h with
  | refl => exact pressure_carries_refl Ω (g t) a
  | step _ hs ih => exact pressure_carries_trans hb hg ih (pressure_carries_seg ho hb hg hs)

/-- Smoothness of line integrals along segments that depend smoothly on a parameter. -/
theorem pressure_seg_contDiffOn {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}
    (hS : pressure_Joined S) (hU : UniqueDiffOn ℝ S) {J : Set ℝ} {K : Set E} {g : ℝ → E → E}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × E => g z.1 z.2) (J ×ˢ K)) {τ : Z → ℝ} {ξ : Z → E}
    (hτ : ContDiff ℝ ∞ τ) (hξ : ContDiff ℝ ∞ ξ) (x : E) (hτJ : ∀ z ∈ S, τ z ∈ J)
    (hK : ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (ξ z - x) ∈ K) :
    ContDiffOn ℝ ∞ (fun z => pressure_seg (g (τ z)) x (ξ z)) S := by
  refine pressure_contDiffOn_integral hS hU
    (f := fun z s => inner ℝ (g (τ z) (x + s • (ξ z - x))) (ξ z - x)) ?_
  have hτ' : ContDiff ℝ ∞ fun q : Z × ℝ => τ q.1 := hτ.comp contDiff_fst
  have hξ' : ContDiff ℝ ∞ fun q : Z × ℝ => ξ q.1 := hξ.comp contDiff_fst
  have h1 : ContDiffOn ℝ ∞ (fun q : Z × ℝ => g (τ q.1) (x + q.2 • (ξ q.1 - x)))
      (S ×ˢ Icc 0 1) :=
    hg.comp (f := fun q : Z × ℝ => (τ q.1, x + q.2 • (ξ q.1 - x)))
      (hτ'.prodMk (contDiff_const.add (contDiff_snd.smul (hξ'.sub contDiff_const)))).contDiffOn
      fun q hq => ⟨hτJ _ hq.1, hK _ hq.1 _ hq.2⟩
  exact h1.inner ℝ (hξ'.sub contDiff_const).contDiffOn

theorem pressure_chain_contDiffOn {Ω : Set E} {b : ℝ} {g : ℝ → E → E}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × E => g z.1 z.2) (Ioc 0 b ×ˢ closure Ω)) {a x : E}
    {v : ℝ → ℝ} (h : pressure_Chain Ω g a x v) : ContDiffOn ℝ ∞ v (Ioc 0 b) := by
  induction h with
  | refl => exact contDiffOn_const
  | step _ hs ih =>
    exact ih.add (pressure_seg_contDiffOn (pressure_joined_of_convex (convex_Ioc 0 b))
      (uniqueDiffOn_Ioc 0 b) hg (τ := fun t => t) contDiff_id contDiff_const _ (fun _ ht => ht)
      fun _ _ s hs' => subset_closure (hs (pressure_point_mem hs')))

open Classical in
/-- The potential with base point `a`: the line integral along some polygon from `a`. -/
def pressure_pot (Ω : Set E) (g : ℝ → E → E) (a : E) (t : ℝ) (x : E) : ℝ :=
  if h : ∃ v, pressure_Chain Ω g a x v then h.choose t else 0

theorem pressure_pot_chain {Ω : Set E} (ho : IsOpen Ω) (hc : IsConnected Ω) (g : ℝ → E → E)
    {a x : E} (ha : a ∈ Ω) (hx : x ∈ Ω) :
    pressure_Chain Ω g a x fun t => pressure_pot Ω g a t x := by
  have h := pressure_exists_chain ho hc g ha hx
  have h1 : (fun t => pressure_pot Ω g a t x) = h.choose := by
    funext t; simp only [pressure_pot, dite_eq_left h]
  rw [h1]
  exact h.choose_spec

theorem pressure_pot_seg {Ω : Set E} (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) {g : ℝ → E → E} {t : ℝ} (hg : ContinuousOn (g t) (closure Ω))
    (horth : ∀ φ, IsTestField Ω φ → ∫ x in Ω, inner ℝ (g t x) (φ x) = 0) {a x y : E}
    (ha : a ∈ Ω) (hxy : segment ℝ x y ⊆ Ω) :
    pressure_pot Ω g a t y = pressure_pot Ω g a t x + pressure_seg (g t) x y :=
  pressure_carries_unique hb hg horth
    (pressure_chain_carries ho hb hg
      (pressure_pot_chain ho hc g ha (hxy (right_mem_segment _ _ _))))
    (pressure_chain_carries ho hb hg
      ((pressure_pot_chain ho hc g ha (hxy (left_mem_segment _ _ _))).step hxy))

/-- The segment integral from `x` is differentiable at `x`, and its gradient is the field. -/
theorem pressure_seg_hasGradientAt {G : E → E} {x : E} (hG : ∀ᶠ y in 𝓝 x, ContinuousAt G y) :
    HasGradientAt (fun y => pressure_seg G x y) (G x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro e he
  have h1 : ∀ᶠ y in 𝓝 x, ‖G y - G x‖ ≤ e := by
    have := (hG.self_of_nhds).eventually (Metric.closedBall_mem_nhds (G x) he)
    simpa [mem_closedBall, dist_eq_norm] using this
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hG)
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ∈ ball x r := fun s hs =>
    (convex_ball x r).add_smul_sub_mem (mem_ball_self hr) hy hs
  have h0 : pressure_seg G x x = 0 := by simp [pressure_seg]
  have hi : IntervalIntegrable (fun s : ℝ => (inner ℝ (G (x + s • (y - x))) (y - x) : ℝ))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.inner (fun s hs => ?_) continuousOn_const
    exact ((hrb _ (hmem s hs)).2.comp (f := fun s : ℝ => x + s • (y - x))
      (by fun_prop)).continuousWithinAt
  have h2 : pressure_seg G x y - (inner ℝ (G x) (y - x) : ℝ)
      = ∫ s in (0 : ℝ)..1, (inner ℝ (G (x + s • (y - x)) - G x) (y - x) : ℝ) := by
    simp only [inner_sub_left]
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const]
    simp [pressure_seg]
  rw [h0, sub_zero, InnerProductSpace.toDual_apply_apply, h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e * ‖y - x‖) ?_).trans
    (by simp)
  intro s hs
  rw [uIoc_of_le zero_le_one] at hs
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (hrb _ (hmem s (Ioc_subset_Icc_self hs))).1 (norm_nonneg _)

theorem pressure_sees_mem {Ω : Set E} {x₀ x₁ : E} {r : ℝ} (h : pressure_Sees Ω x₀ x₁ r)
    (hx₀ : x₀ ∈ closure Ω) : x₁ ∈ Ω := by
  have := h.2 x₀ ⟨hx₀, mem_ball_self h.1⟩ x₁ (mem_ball_self h.1) 1 ⟨one_pos, le_rfl⟩
  simpa using this

theorem pressure_sees_point {Ω : Set E} {x₀ x₁ : E} {r : ℝ} (h : pressure_Sees Ω x₀ x₁ r) {x : E}
    (hx : x ∈ closure Ω ∩ ball x₀ r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    x₁ + s • (x - x₁) = x ∨ x₁ + s • (x - x₁) ∈ Ω := by
  rcases hs.2.eq_or_lt with h1 | h1
  · left; simp [h1]
  · right
    have h2 := h.2 x hx x₁ (mem_ball_self h.1) (1 - s) ⟨by linarith, by linarith [hs.1]⟩
    have h3 : x + (1 - s) • (x₁ - x) = x₁ + s • (x - x₁) := by module
    rwa [h3] at h2

theorem pressure_sees_segment {Ω : Set E} {x₀ x₁ : E} {r : ℝ} (h : pressure_Sees Ω x₀ x₁ r) {x : E}
    (hx : x ∈ Ω ∩ ball x₀ r) : segment ℝ x₁ x ⊆ Ω := by
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rcases pressure_sees_point h ⟨subset_closure hx.1, hx.2⟩ hs with h1 | h1
  · simp only [h1]; exact hx.1
  · exact h1

/-- The local formula for the potential is smooth up to the wall, jointly with time. -/
theorem pressure_local_contDiffOn {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {b : ℝ}
    {g : ℝ → E → E} (hg : ContDiffOn ℝ ∞ (fun z : ℝ × E => g z.1 z.2) (Ioc 0 b ×ˢ closure Ω))
    {a x₀ x₁ : E} {r : ℝ} (ha : a ∈ Ω) (hx₀ : x₀ ∈ closure Ω) (h : pressure_Sees Ω x₀ x₁ r) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => pressure_pot Ω g a z.1 x₁ + pressure_seg (g z.1) x₁ z.2)
      (Ioc 0 b ×ˢ (closure Ω ∩ ball x₀ r)) := by
  have h1 := pressure_chain_contDiffOn hg
    (pressure_pot_chain hΩ.isOpen hΩ.isConnected g ha (pressure_sees_mem h hx₀))
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × E => pressure_pot Ω g a z.1 x₁)
      (Ioc 0 b ×ˢ (closure Ω ∩ ball x₀ r)) :=
    h1.comp (f := fun z : ℝ × E => z.1) contDiff_fst.contDiffOn fun z hz => hz.1
  refine h2.add ?_
  refine pressure_seg_contDiffOn ?_ ?_ hg contDiff_fst contDiff_snd x₁ (fun z hz => hz.1) ?_
  · exact pressure_joined_prod (pressure_joined_of_convex (convex_Ioc 0 b))
      (pressure_joined_inter (pressure_joined_closure hΩ) isOpen_ball)
  · exact (uniqueDiffOn_Ioc 0 b).prod ((pressure_uniqueDiffOn_closure hΩ).inter isOpen_ball)
  · intro z hz s hs
    rcases pressure_sees_point h hz.2 hs with h3 | h3
    · rw [h3]; exact hz.2.1
    · exact subset_closure h3

end NoSlip
