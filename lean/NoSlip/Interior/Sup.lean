-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Rates
public import NoSlip.Interior.Potential

/-!
# Boundedness of the velocity from the fourth powers

The cutoffs, and the last step: a bound for the localized antisymmetric derivatives in `L⁴`
and for the velocity in `L²` gives a pointwise bound on a smaller ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

lemma interior_bounded_of_support {f : E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hs
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- A cutoff between two concentric balls, controlled by an outer cutoff. -/
lemma interior_exists_cutoff {y : E} {R a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < R)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x ∈ closedBall y b, θ x = 1) :
    ∃ (χ : E → ℝ) (C : ℝ), 0 ≤ C ∧ interior_Cutoff χ θ C y R ∧ (∀ x ∈ closedBall y a, χ x = 1) ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ l x, |interior_pd l χ x| ≤ C) ∧
      tsupport χ = closedBall y b := by
  let f : ContDiffBump y := ⟨a, b, ha, hab⟩
  have sf : ContDiff ℝ ∞ (f : E → ℝ) := f.contDiff
  have cf : HasCompactSupport (f : E → ℝ) := f.hasCompactSupport
  have tf : tsupport (f : E → ℝ) = closedBall y b := f.tsupport_eq
  choose C hC hCb using fun l => interior_bounded_of_support (interior_pd_smooth sf l).continuous
    (interior_pd_support cf l)
  have tl : ∀ x ∉ tsupport (f : E → ℝ), interior_lap f x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun l _ => ?_
    by_contra h
    exact hx (closure_minimal (interior_pd_tsupport f l) (isClosed_tsupport _)
      (interior_pd_tsupport _ l h))
  obtain ⟨D, hD, hDb⟩ := interior_bounded_of_support (interior_lap_smooth sf).continuous
    (HasCompactSupport.intro cf tl)
  have hS : ∀ l, C l ≤ ∑ l, C l := fun l =>
    Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ l)
  have hS0 : 0 ≤ ∑ l, C l := Finset.sum_nonneg fun i _ => hC i
  have b1 : ∀ l x, |interior_pd l f x| ≤ (∑ l, C l) + D := fun l x => by
    linarith [hCb l x, hS l]
  have b2 : ∀ x, |interior_lap f x| ≤ (∑ l, C l) + D := fun x => by linarith [hDb x]
  have hout : ∀ x ∉ tsupport (f : E → ℝ), 0 ≤ ((∑ l, C l) + D) * θ x := fun x _ => by
    have := hθ0 x
    positivity
  refine ⟨f, (∑ l, C l) + D, by positivity, ⟨sf, hθ, ?_, ?_, ?_, ?_⟩,
    fun x hx => f.one_of_mem_closedBall hx, fun x => f.nonneg, fun x => f.le_one, b1, tf⟩
  · rw [tf]
    exact closedBall_subset_ball hb
  · intro x
    rw [abs_of_nonneg f.nonneg]
    by_cases hx : x ∈ tsupport (f : E → ℝ)
    · rw [hθ1 x (tf ▸ hx)]
      exact f.le_one
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact hθ0 x
  · intro l x
    by_cases hx : x ∈ tsupport (f : E → ℝ)
    · rw [hθ1 x (tf ▸ hx), mul_one]
      exact b1 l x
    · have : interior_pd l f x = 0 := by
        by_contra h
        exact hx (interior_pd_tsupport f l h)
      rw [this, abs_zero]
      exact hout x hx
  · intro x
    by_cases hx : x ∈ tsupport (f : E → ℝ)
    · rw [hθ1 x (tf ▸ hx), mul_one]
      exact b2 x
    · rw [tl x hx, abs_zero]
      exact hout x hx

lemma interior_integral_four {f s g q : E → ℝ} (hf : Integrable f) (hs : Integrable s)
    (hg : Integrable g) (hq : Integrable q) (a c : ℝ) :
    ∫ x, (a * f x + s x + c * (g x + q x))
      = a * (∫ x, f x) + (∫ x, s x) + c * ((∫ x, g x) + ∫ x, q x) := by
  have e1 := integral_add ((hf.const_mul a).add hs) ((hg.add hq).const_mul c)
  have e2 := integral_add (hf.const_mul a) hs
  have e3 := integral_add hg hq
  simp only [Pi.add_apply, integral_const_mul] at e1 e2 e3
  rw [e1, e2, e3]

variable {U : Fin 3 → ℝ → E → ℝ} {P : ℝ → E → ℝ} {K : Set E} {y : E} {R : ℝ}

/-- The last step: the pointwise bound of the velocity on a smaller ball. -/
lemma interior_Flow.sup (h : interior_Flow U P K y R) {χ : E → ℝ} {a b C M₁ M₂ : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (ha : 0 < a) (hb : a / 2 + b < 1) (hbR : b < R) (hC : 0 ≤ C)
    (h1 : ∀ x ∈ closedBall y a, χ x = 1) (hd : ∀ l x, |interior_pd l χ x| ≤ C)
    (hsup : tsupport χ = closedBall y b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hY : interior_Y U χ 4 t ≤ M₁) (h2 : ∀ l, ∫ x, U l t x ^ 2 ≤ M₂) (k : Fin 3) {x₀ : E}
    (hx₀ : x₀ ∈ ball y (a / 2)) :
    interior_mass * |U k t x₀| ≤ 3 * (∫ x in ball (0 : E) 1, ‖x‖ ^ (-(8 / 3) : ℝ)) + M₁
      + 9 * (4 * C / a ^ 2) * (volume.real (ball (0 : E) 1) + 3 * M₂) := by
  have sU := fun l => (h.smU l).slice ht
  have cχ : HasCompactSupport χ := by
    rw [HasCompactSupport, hsup]
    exact isCompact_closedBall y b
  set D := 4 * C / a ^ 2 with hD
  have D0 : 0 ≤ D := by positivity
  have cW := fun m => h.ccCut hχ ht m
  -- the majorant
  set F : E → ℝ := fun x => 3 * (ball (0 : E) 1).indicator (fun x => ‖x‖ ^ (-(8 / 3) : ℝ)) x
    + (∑ j, interior_cut U χ (j, k) t (x₀ + x) ^ 4)
    + 9 * D * ((ball (0 : E) 1).indicator (fun _ => 1) x + ∑ l, U l t (x₀ + x) ^ 2) with hF
  have i1 : Integrable ((ball (0 : E) 1).indicator fun x => ‖x‖ ^ (-(8 / 3) : ℝ)) :=
    interior_weight_integrable.integrable_indicator measurableSet_ball
  have i2 : ∀ j, Integrable fun x => interior_cut U χ (j, k) t (x₀ + x) ^ 4 := fun j =>
    (((cW (j, k)).pow (n := 4) (by norm_num)).int h.compact).comp_add_left x₀
  have i3 : Integrable ((ball (0 : E) 1).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have i4 : ∀ l, Integrable fun x => U l t (x₀ + x) ^ 2 := fun l =>
    (((h.ccU ht l).pow two_ne_zero).int h.compact).comp_add_left x₀
  have iF : Integrable F := ((i1.const_mul 3).add (integrable_finsetSum _ fun j _ => i2 j)).add
    ((i3.add (integrable_finsetSum _ fun l _ => i4 l)).const_mul _)
  have eF : ∫ x, F x = 3 * (∫ x in ball (0 : E) 1, ‖x‖ ^ (-(8 / 3) : ℝ))
      + (∑ j, ∫ x, interior_cut U χ (j, k) t x ^ 4)
      + 9 * D * (volume.real (ball (0 : E) 1) + ∑ l, ∫ x, U l t x ^ 2) := by
    refine (interior_integral_four i1 (integrable_finsetSum _ fun j _ => i2 j) i3
      (integrable_finsetSum _ fun l _ => i4 l) 3 (9 * D)).trans ?_
    rw [integral_finsetSum _ fun j _ => i2 j, integral_finsetSum _ fun l _ => i4 l,
      integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
    have s1 : ∀ j, ∫ x, interior_cut U χ (j, k) t (x₀ + x) ^ 4
        = ∫ x, interior_cut U χ (j, k) t x ^ 4 := fun j =>
      integral_add_left_eq_self (μ := volume) (fun x => interior_cut U χ (j, k) t x ^ 4) x₀
    have s2 : ∀ l, ∫ x, U l t (x₀ + x) ^ 2 = ∫ x, U l t x ^ 2 := fun l =>
      integral_add_left_eq_self (μ := volume) (fun x => U l t x ^ 2) x₀
    simp only [s1, s2]
    simp
  have hle : ∫ x, F x ≤ 3 * (∫ x in ball (0 : E) 1, ‖x‖ ^ (-(8 / 3) : ℝ)) + M₁
      + 9 * D * (volume.real (ball (0 : E) 1) + 3 * M₂) := by
    rw [eF]
    have e1 : ∑ j, ∫ x, interior_cut U χ (j, k) t x ^ 4 ≤ M₁ := by
      refine le_trans ?_ hY
      rw [interior_Y, Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun j _ => Finset.single_le_sum
        (f := fun k => ∫ x, interior_cut U χ (j, k) t x ^ 4)
        (fun _ _ => integral_nonneg fun _ => (show Even 4 by decide).pow_nonneg _)
        (Finset.mem_univ k)
    have e2 : ∑ l, ∫ x, U l t x ^ 2 ≤ 3 * M₂ := by
      refine (Finset.sum_le_sum fun l _ => h2 l).trans (le_of_eq ?_)
      simp
    gcongr
  refine le_trans ?_ hle
  have hval : U k t x₀ = χ x₀ * U k t x₀ := by
    rw [h1 x₀ (ball_subset_closedBall (ball_subset_ball (by linarith) hx₀)), one_mul]
  rw [hval]
  refine interior_newton (v := fun k x => χ x * U k t x) (fun k => hχ.mul (sU k))
    (fun k => cχ.mul_right) k x₀ iF fun x => ?_
  set z := x₀ + x with hz
  have hxz : ‖x‖ = dist z x₀ := by rw [hz, dist_eq_norm, add_sub_cancel_left]
  have hx0y : dist x₀ y < a / 2 := hx₀
  -- the terms with a derivative of the cutoff
  have hcut : ∀ l i, ‖x‖⁻¹ ^ 2 * |interior_pd l χ z * U i t z| ≤ D * |U i t z| := by
    intro l i
    by_cases hp : interior_pd l χ z = 0
    · rw [hp]; simp; positivity
    have hza : ¬ dist z y < a := by
      intro hlt
      apply hp
      rw [interior_pd_congr (g := fun _ => 1) isOpen_ball
        (fun w hw => h1 w (ball_subset_closedBall hw)) l hlt]
      simp [interior_pd]
    have hx : a / 2 ≤ ‖x‖ := by
      rw [hxz]
      linarith [dist_triangle z x₀ y]
    have hx2 : ‖x‖⁻¹ ^ 2 ≤ 4 / a ^ 2 := by
      calc ‖x‖⁻¹ ^ 2 ≤ (a / 2)⁻¹ ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    rw [abs_mul]
    calc ‖x‖⁻¹ ^ 2 * (|interior_pd l χ z| * |U i t z|) ≤ 4 / a ^ 2 * (C * |U i t z|) := by
          gcongr
          exact hd l z
      _ = _ := by rw [hD]; ring
  have F0 : ∀ x, 0 ≤ F x := by
    intro x
    have e1 : 0 ≤ (ball (0 : E) 1).indicator (fun x => ‖x‖ ^ (-(8 / 3) : ℝ)) x :=
      indicator_nonneg (fun x _ => by positivity) x
    have e2 : 0 ≤ (ball (0 : E) 1).indicator (fun _ => (1 : ℝ)) x :=
      indicator_nonneg (fun x _ => zero_le_one) x
    have e3 : ∀ j, 0 ≤ interior_cut U χ (j, k) t (x₀ + x) ^ 4 := fun j =>
      (show Even 4 by decide).pow_nonneg _
    have e4 : 0 ≤ ∑ j, interior_cut U χ (j, k) t (x₀ + x) ^ 4 := Finset.sum_nonneg fun j _ => e3 j
    simp only [hF]
    positivity
  -- the derivatives of the localized field
  have d1 : ∀ i j, interior_pd i (fun x => χ x * U j t x) z
      = interior_pd i χ z * U j t z + χ z * interior_pd i (U j t) z := fun i j =>
    interior_pd_mul hχ (sU j) i z
  have d2 : ∀ j, interior_pd j (fun x => χ x * U k t x) z - interior_pd k (fun x => χ x * U j t x) z
      = interior_cut U χ (j, k) t z + interior_pd j χ z * U k t z
        - interior_pd k χ z * U j t z := by
    intro j
    rw [d1, d1, interior_cut, interior_vort]
    ring
  have d3 : ∑ j, interior_pd j (fun x => χ x * U j t x) z = ∑ j, interior_pd j χ z * U j t z := by
    simp only [d1, Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases hx : z ∈ closedBall y b
    · rw [h.div t ht z (closedBall_subset_ball hbR hx)]
      simp
    · have hx' : z ∉ tsupport χ := by rwa [hsup]
      rw [image_eq_zero_of_notMem_tsupport hx']
      simp
  simp only [d2, d3]
  by_cases hx1 : x ∈ ball (0 : E) 1
  · have t1 : ∀ j, ‖x‖⁻¹ ^ 2 * |interior_cut U χ (j, k) t z + interior_pd j χ z * U k t z
        - interior_pd k χ z * U j t z| ≤ ‖x‖ ^ (-(8 / 3) : ℝ) + interior_cut U χ (j, k) t z ^ 4
          + D * |U k t z| + D * |U j t z| := by
      intro j
      have q0 : 0 ≤ ‖x‖⁻¹ ^ 2 := by positivity
      have q1 := interior_weight_young x (interior_cut U χ (j, k) t z)
      have q2 := hcut j k
      have q3 := hcut k j
      have q4 : |interior_cut U χ (j, k) t z + interior_pd j χ z * U k t z
          - interior_pd k χ z * U j t z| ≤ |interior_cut U χ (j, k) t z|
            + |interior_pd j χ z * U k t z| + |interior_pd k χ z * U j t z| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      calc _ ≤ ‖x‖⁻¹ ^ 2 * (|interior_cut U χ (j, k) t z| + |interior_pd j χ z * U k t z|
            + |interior_pd k χ z * U j t z|) := by gcongr
        _ ≤ _ := by linarith
    have t2 : ‖x‖⁻¹ ^ 2 * |∑ j, interior_pd j χ z * U j t z| ≤ ∑ j, D * |U j t z| := by
      calc _ ≤ ‖x‖⁻¹ ^ 2 * ∑ j, |interior_pd j χ z * U j t z| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ => hcut j j
    have t3 : ∀ l, |U l t z| ≤ 1 + ∑ l, U l t z ^ 2 := by
      intro l
      have := Finset.single_le_sum (f := fun l => U l t z ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
      nlinarith [sq_abs (U l t z), sq_nonneg (|U l t z| - 1)]
    have t4 : ∀ l, D * |U l t z| ≤ D * (1 + ∑ l, U l t z ^ 2) := fun l => by
      gcongr
      exact t3 l
    rw [mul_add, Finset.mul_sum]
    refine (add_le_add (Finset.sum_le_sum fun j _ => t1 j) t2).trans ?_
    simp only [hF, indicator_of_mem hx1, ← hz]
    have t5 := t4 k
    have t6 : ∑ j, D * |U j t z| ≤ 3 * (D * (1 + ∑ l, U l t z ^ 2)) := by
      refine (Finset.sum_le_sum fun l _ => t4 l).trans (le_of_eq ?_)
      simp
    have t7 : ∑ _j : Fin 3, ‖x‖ ^ (-(8 / 3) : ℝ) = 3 * ‖x‖ ^ (-(8 / 3) : ℝ) := by simp
    have t8 : ∑ _j : Fin 3, D * |U k t z| = 3 * (D * |U k t z|) := by simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, t7, t8]
    linarith
  · -- outside the unit ball everything vanishes
    have hzb : z ∉ tsupport χ := by
      rw [hsup, mem_closedBall, not_le]
      have : 1 ≤ ‖x‖ := by simpa using hx1
      rw [hxz] at this
      linarith [dist_triangle_right z x₀ y]
    have c1 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzb
    have c2 : ∀ l, interior_pd l χ z = 0 := fun l => by
      by_contra hne
      exact hzb (interior_pd_tsupport χ l hne)
    simp only [interior_cut, c1, c2, zero_mul, add_zero, sub_zero, abs_zero,
      Finset.sum_const_zero, mul_zero]
    exact F0 x

end NoSlip
