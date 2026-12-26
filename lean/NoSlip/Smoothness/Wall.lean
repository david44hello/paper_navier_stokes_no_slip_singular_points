-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Smoothness.Space

/-!
# The velocity vanishes on the wall

The square integral of a difference of translates is at most the square of the translation
length times the square integral of the gradient. Near a boundary point some segment leaves
the domain, and there the velocity jumps from its interior value to zero. Cutting the segment
into many short pieces shows that the interior value tends to zero at the wall.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

theorem smoothness_norm_ee (i : Fin 3) : ‖ee i‖ = 1 := by
  simp [ee]

/-- The square of an integral over the unit interval is at most the integral of the square. -/
theorem smoothness_jensen {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫⁻ r in Ioc (0 : ℝ) 1, f r) ^ 2 ≤ ∫⁻ r in Ioc (0 : ℝ) 1, f r ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
    Real.HolderConjugate.two_two hf (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at h
  calc (∫⁻ r in Ioc (0 : ℝ) 1, f r) ^ 2
      ≤ ((∫⁻ r in Ioc (0 : ℝ) 1, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ r in Ioc (0 : ℝ) 1, f r ^ 2 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- The translation estimate for a smooth field with compact support. -/
theorem smoothness_translate_test {φ : E → E} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) (s : ℝ) :
    ∫⁻ x, ‖φ (x + s • ee i) - φ x‖ₑ ^ 2 ≤ ENNReal.ofReal (s ^ 2) * ∫⁻ x, ‖grad φ x‖ₑ ^ 2 := by
  have hcd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hpt : ∀ x, ‖φ (x + s • ee i) - φ x‖ₑ ^ 2
      ≤ ∫⁻ r in Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x + r • s • ee i) (s • ee i)‖ₑ ^ 2 := by
    intro x
    have hc : Continuous fun r : ℝ => fderiv ℝ φ (x + r • s • ee i) (s • ee i) := by fun_prop
    have hftc : ∫ r in (0 : ℝ)..1, fderiv ℝ φ (x + r • s • ee i) (s • ee i)
        = φ (x + s • ee i) - φ x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun r => φ (x + r • s • ee i))
        (f' := fun r => fderiv ℝ φ (x + r • s • ee i) (s • ee i)) (fun r _ => by
          have h1 : HasDerivAt (fun r : ℝ => x + r • s • ee i) (s • ee i) r := by
            have := ((hasDerivAt_id r).smul_const (s • ee i)).const_add x
            rw [one_smul] at this
            exact this
          exact ((hφ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r h1)
        (hc.intervalIntegrable _ _)
      rw [h]
      simp
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
    refine le_trans ?_ (smoothness_jensen hc.eNorm.measurable.aemeasurable)
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  refine (lintegral_mono hpt).trans ?_
  have hc2 : Continuous fun z : E × ℝ => fderiv ℝ φ (z.1 + z.2 • s • ee i) (s • ee i) := by
    fun_prop
  rw [lintegral_lintegral_swap (hc2.eNorm.measurable.pow_const 2).aemeasurable]
  have hin : ∀ r : ℝ, ∫⁻ x, ‖fderiv ℝ φ (x + r • s • ee i) (s • ee i)‖ₑ ^ 2
      ≤ ENNReal.ofReal (s ^ 2) * ∫⁻ x, ‖grad φ x‖ₑ ^ 2 := by
    intro r
    rw [lintegral_add_right_eq_self (μ := (volume : Measure E))
      (fun x => ‖fderiv ℝ φ x (s • ee i)‖ₑ ^ 2) (r • s • ee i),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have h1 : ‖fderiv ℝ φ x (s • ee i)‖ ≤ |s| * ‖grad φ x‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      gcongr
      exact PiLp.norm_apply_le (grad φ x) i
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖fderiv ℝ φ x (s • ee i)‖ ^ 2 ≤ (|s| * ‖grad φ x‖) ^ 2 := by gcongr
      _ = s ^ 2 * ‖grad φ x‖ ^ 2 := by rw [mul_pow, sq_abs]
  refine (lintegral_mono fun r => hin r).trans ?_
  simp

/-- The square integral of a class is the square of its norm. -/
theorem smoothness_lintegral_sq (f : L2G) : ∫⁻ x, ‖f x‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
    (Lp.aestronglyMeasurable f), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The translation estimate for the velocity of an element of the energy space. -/
theorem smoothness_translate {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {g : L2G}
    (hg : g ∈ Xs D) {f : E → E} (hf : ⇑(vel g) =ᵐ[volume] f) (i : Fin 3) (s : ℝ) :
    ∫⁻ x, ‖f (x + s • ee i) - f x‖ₑ ^ 2 ≤ ENNReal.ofReal (s ^ 2) * ‖g‖ₑ ^ 2 := by
  obtain ⟨φ, h, hφ, hh, -, h1, -, -, h2⟩ := smoothness_approx hvel hg
  have h3 : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => φ n x) atTop (𝓝 (f x)) := by
    filter_upwards [h2, hf] with x hx hx'
    rwa [← hx']
  have h4 : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun n => φ n (x + s • ee i)) atTop (𝓝 (f (x + s • ee i))) :=
    (measurePreserving_add_right (volume : Measure E) (s • ee i)).quasiMeasurePreserving.ae h3
  have h5 : ∀ᵐ x ∂(volume : Measure E), ‖f (x + s • ee i) - f x‖ₑ ^ 2
      = liminf (fun n => ‖φ n (x + s • ee i) - φ n x‖ₑ ^ 2) atTop := by
    filter_upwards [h3, h4] with x h3 h4
    exact (((ENNReal.continuous_pow 2).tendsto _).comp (h4.sub h3).eNorm).liminf_eq.symm
  rw [lintegral_congr_ae h5]
  have hm : ∀ n, Measurable fun x => ‖φ n (x + s • ee i) - φ n x‖ₑ ^ 2 := by
    intro n
    have hc : Continuous (φ n) := (hφ n).smooth.continuous
    exact ((by fun_prop : Continuous fun x => φ n (x + s • ee i) - φ n x).eNorm.measurable).pow_const 2
  refine (lintegral_liminf_le hm).trans ?_
  have h6 : ∀ n, ∫⁻ x, ‖φ n (x + s • ee i) - φ n x‖ₑ ^ 2
      ≤ ENNReal.ofReal (s ^ 2) * ‖h n‖ₑ ^ 2 := by
    intro n
    refine (smoothness_translate_test (hφ n).smooth i s).trans_eq ?_
    rw [← smoothness_lintegral_sq (h n)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hh n] with x hx
    rw [hx]
  have h7 : Tendsto (fun n => ENNReal.ofReal (s ^ 2) * ‖h n‖ₑ ^ 2) atTop
      (𝓝 (ENNReal.ofReal (s ^ 2) * ‖g‖ₑ ^ 2)) :=
    ENNReal.Tendsto.const_mul (((ENNReal.continuous_pow 2).tendsto _).comp h1.eNorm)
      (Or.inr ENNReal.ofReal_ne_top)
  exact (liminf_le_liminf (Eventually.of_forall h6)).trans_eq h7.liminf_eq

/-- Near a boundary point all short segments of one length and direction leave the domain. -/
theorem smoothness_exit {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω)
    {r : ℝ} (hr : 0 < r) : ∃ (i : Fin 3) (L δ : ℝ), 0 < δ ∧ ∀ x ∈ ball x₀ δ,
      (∀ s ∈ Icc (0 : ℝ) 1, x + (s * L) • ee i ∈ ball x₀ r) ∧ x + L • ee i ∉ Ω := by
  obtain ⟨ρ, U, hU, hxU, hρ, hd, heq⟩ := hΩ.smooth_boundary x₀ hx₀
  have hx₀' : x₀ ∉ Ω := by
    rw [hΩ.isOpen.frontier_eq] at hx₀
    exact hx₀.2
  have hρ0 : 0 ≤ ρ x₀ := by
    by_contra h
    have : x₀ ∈ Ω ∩ U := by rw [heq]; exact ⟨hxU, not_le.1 h⟩
    exact hx₀' this.1
  have hi : ∃ i, fderiv ℝ ρ x₀ (ee i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hd
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ i, v i • ee i := by
      ext j
      simp [ee, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [h]
  obtain ⟨i, hi⟩ := hi
  have hline : Continuous fun L : ℝ => x₀ + L • ee i := by fun_prop
  have hder : HasDerivAt (fun L : ℝ => ρ (x₀ + L • ee i)) (fderiv ℝ ρ x₀ (ee i)) 0 := by
    have h1 : HasDerivAt (fun L : ℝ => x₀ + L • ee i) (ee i) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (ee i)).const_add x₀
      rw [one_smul] at this
      exact this
    have h2 : HasFDerivAt ρ (fderiv ℝ ρ x₀) (x₀ + (0 : ℝ) • ee i) := by
      rw [zero_smul, add_zero]
      exact (hρ.differentiable (by simp) x₀).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hfr : ∃ᶠ L in 𝓝 (0 : ℝ), 0 < ρ (x₀ + L • ee i) := by
    intro hcon
    apply hi
    refine IsLocalMax.hasDerivAt_eq_zero ?_ hder
    filter_upwards [hcon] with L hL
    rw [zero_smul, add_zero]
    exact (not_lt.1 hL).trans hρ0
  have hev : ∀ᶠ L in 𝓝 (0 : ℝ), |L| < r / 2 ∧ x₀ + L • ee i ∈ U := by
    refine Filter.Eventually.and ?_ ?_
    · have : Tendsto (fun L : ℝ => |L|) (𝓝 0) (𝓝 |0|) := (continuous_abs.tendsto 0)
      rw [abs_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    · refine hline.continuousAt.eventually (hU.mem_nhds ?_)
      simpa using hxU
  obtain ⟨L, hL, hLr, hLU⟩ := (hfr.and_eventually hev).exists
  have hsh : Continuous fun x : E => x + L • ee i := by fun_prop
  have h1 : ∀ᶠ x in 𝓝 x₀, 0 < ρ (x + L • ee i) :=
    (hρ.continuous.comp hsh).continuousAt.eventually (lt_mem_nhds hL)
  have h2 : ∀ᶠ x in 𝓝 x₀, x + L • ee i ∈ U := hsh.continuousAt.eventually (hU.mem_nhds hLU)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨i, L, min δ (r / 2), lt_min hδ (by positivity), fun x hx => ⟨fun s hs => ?_, ?_⟩⟩
  · have hxr : dist x x₀ < r / 2 := (mem_ball.1 hx).trans_le (min_le_right _ _)
    rw [mem_ball, dist_eq_norm] at *
    have : x + (s * L) • ee i - x₀ = (x - x₀) + (s * L) • ee i := by abel
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, smoothness_norm_ee, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    have : s * |L| ≤ 1 * |L| := by gcongr; exact hs.2
    linarith
  · intro hxΩ
    obtain ⟨h3, h4⟩ := hball x (ball_subset_ball (min_le_left _ _) hx)
    have : x + L • ee i ∈ Ω ∩ U := ⟨hxΩ, h4⟩
    rw [heq] at this
    exact absurd this.2 (not_lt.2 h3.le)

/-- If the velocity of an element of the energy space of the domain is continuous up to the wall, it
vanishes on the wall. -/
theorem smoothness_frontier {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {g : L2G} (hg : g ∈ Xs Ω) {u : E → E}
    (hu : ContinuousOn u (closure Ω)) (hae : ⇑(vel g) =ᵐ[volume.restrict Ω] u) {x₀ : E}
    (hx₀ : x₀ ∈ frontier Ω) : u x₀ = 0 := by
  by_contra hne
  set c : ℝ := ‖u x₀‖ / 2 with hc
  have hcpos : 0 < c := by have := norm_pos_iff.2 hne; positivity
  -- the velocity has size at least `c` in the domain near the point
  have hx₀c : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  have hnear : ∀ᶠ x in 𝓝[closure Ω] x₀, c < ‖u x‖ := by
    refine (hu x₀ hx₀c).norm.eventually (lt_mem_nhds ?_)
    rw [hc]; have := norm_pos_iff.2 hne; linarith
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hnear)
  obtain ⟨i, L, δ, hδ, hexit⟩ := smoothness_exit hΩ hx₀ hr
  set f : E → E := Ω.indicator u with hf
  have hfae : ⇑(vel g) =ᵐ[volume] f := by
    have h1 := (ae_restrict_iff' hΩ.isOpen.measurableSet).1 hae
    filter_upwards [h1, smoothness_vanish hvel hg] with x h1 h2
    by_cases hx : x ∈ Ω
    · rw [h1 hx, hf, indicator_of_mem hx]
    · rw [(h2 hx).2, hf, indicator_of_notMem hx]
  have hfm : AEStronglyMeasurable f (volume : Measure E) :=
    (Lp.aestronglyMeasurable (vel g)).congr hfae
  set A : Set E := Ω ∩ ball x₀ δ with hA
  have hAo : IsOpen A := hΩ.isOpen.inter isOpen_ball
  have hAne : A.Nonempty := by
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hx₀c δ hδ
    exact ⟨y, hy, by rw [mem_ball, dist_comm]; exact hyd⟩
  have hApos : 0 < (volume : Measure E) A := hAo.measure_pos _ hAne
  -- the estimate for a cut into `n + 1` pieces
  have key : ∀ n : ℕ, ENNReal.ofReal c ^ 2 * (volume : Measure E) A
      ≤ ENNReal.ofReal (L ^ 2 / (n + 1)) * ‖g‖ₑ ^ 2 := by
    intro n
    set N : ℕ := n + 1 with hN
    have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
    set a : ℕ → E := fun k => ((k : ℝ) / N * L) • ee i with ha
    have hstep : ∀ k, a (k + 1) = a k + (L / N) • ee i := by
      intro k
      simp only [ha, ← add_smul]
      congr 1
      push_cast
      field_simp
    have hpt : ∀ x ∈ A, ENNReal.ofReal c ^ 2
        ≤ ∑ k ∈ Finset.range N, ‖f (x + a k + (L / N) • ee i) - f (x + a k)‖ₑ ^ 2 := by
      intro x hx
      have h0 : x + a 0 ∈ Ω := by simpa [ha] using hx.1
      have hNN : x + a N ∉ Ω := by
        have := (hexit x hx.2).2
        simpa [ha, div_self hNpos.ne'] using this
      have hex : ∃ k < N, x + a k ∈ Ω ∧ x + a (k + 1) ∉ Ω := by
        by_contra hcon
        push Not at hcon
        have : ∀ k ≤ N, x + a k ∈ Ω := by
          intro k
          induction k with
          | zero => intro _; exact h0
          | succ k ih => intro hk; exact hcon k (by omega) (ih (by omega))
        exact hNN (this N le_rfl)
      obtain ⟨k, hk, hk1, hk2⟩ := hex
      refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
        ‖f (x + a k + (L / N) • ee i) - f (x + a k)‖ₑ ^ 2) (fun _ _ => zero_le)
        (Finset.mem_range.2 hk))
      have h1 : f (x + a k + (L / N) • ee i) = 0 := by
        rw [add_assoc, ← hstep, hf, indicator_of_notMem hk2]
      have h2 : f (x + a k) = u (x + a k) := by rw [hf, indicator_of_mem hk1]
      have h3 : x + a k ∈ ball x₀ r := by
        refine (hexit x hx.2).1 ((k : ℝ) / N) ⟨by positivity, ?_⟩
        rw [div_le_one hNpos]
        exact_mod_cast hk.le
      have h4 : c < ‖u (x + a k)‖ := hrb _ h3 (subset_closure hk1)
      simp only [h1, h2, zero_sub, eNorm_neg]
      rw [← ofReal_norm]
      gcongr
    have hmeas : ∀ k ∈ Finset.range N, AEMeasurable
        (fun x => ‖f (x + a k + (L / N) • ee i) - f (x + a k)‖ₑ ^ 2) (volume : Measure E) := by
      intro k _
      have m1 : AEStronglyMeasurable (fun x => f (x + a k)) (volume : Measure E) :=
        hfm.comp_quasiMeasurePreserving
          (measurePreserving_add_right (volume : Measure E) (a k)).quasiMeasurePreserving
      have m2 : AEStronglyMeasurable (fun x => f (x + a k + (L / N) • ee i))
          (volume : Measure E) := by
        simp only [add_assoc]
        exact hfm.comp_quasiMeasurePreserving (measurePreserving_add_right (volume : Measure E)
          (a k + (L / N) • ee i)).quasiMeasurePreserving
      exact (m2.sub m1).eNorm.pow_const 2
    calc ENNReal.ofReal c ^ 2 * (volume : Measure E) A
        = ∫⁻ _ in A, ENNReal.ofReal c ^ 2 := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A, ∑ k ∈ Finset.range N,
            ‖f (x + a k + (L / N) • ee i) - f (x + a k)‖ₑ ^ 2 :=
          setLIntegral_mono' hAo.measurableSet hpt
      _ ≤ ∫⁻ x, ∑ k ∈ Finset.range N,
            ‖f (x + a k + (L / N) • ee i) - f (x + a k)‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ = ∑ k ∈ Finset.range N, ∫⁻ x,
            ‖f (x + a k + (L / N) • ee i) - f (x + a k)‖ₑ ^ 2 := lintegral_finsetSum' _ hmeas
      _ ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal ((L / N) ^ 2) * ‖g‖ₑ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [lintegral_add_right_eq_self (μ := (volume : Measure E))
            (fun x => ‖f (x + (L / N) • ee i) - f x‖ₑ ^ 2) (a k)]
          exact smoothness_translate hvel hg hfae i (L / N)
      _ = ENNReal.ofReal (L ^ 2 / (n + 1)) * ‖g‖ₑ ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have : (N : ℝ) = n + 1 := by rw [hN]; push_cast; rfl
          rw [← this]
          field_simp
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (L ^ 2 / (n + 1)) * ‖g‖ₑ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => L ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := ‖g‖ₑ ^ 2) h2 (Or.inr (by finiteness))
    rwa [zero_mul] at h3
  have hle : ENNReal.ofReal c ^ 2 * (volume : Measure E) A ≤ 0 :=
    ge_of_tendsto' hlim key
  have hpos : 0 < ENNReal.ofReal c ^ 2 * (volume : Measure E) A :=
    ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 hcpos).ne') hApos.ne'
  exact absurd hle (not_le.2 hpos)

end NoSlip
