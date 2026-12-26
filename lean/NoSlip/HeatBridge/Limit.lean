-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatBridge.Approx

/-!
# The flow of three-space on gradients of test fields

The cutoff fields `curl (χ A(t))` tend to the heat flow of the test field when the radius of
the cutoff tends to infinity, and their residuals tend to zero. So the flow of three-space maps
the gradient of a solenoidal test field to the gradient of its heat flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {Cp : ℝ} {f : E → E} {A : ℝ → E → E}

/-- The decay of the vector potential with one radius and one constant for all times. -/
theorem bridge_pot_decay (hCp : 0 ≤ Cp) (hc : HasCompactSupport f)
    (hA : IsHeatPotential Cp f A) : ∃ R M : ℝ, 1 ≤ R ∧ 0 ≤ M ∧ ∀ t, 0 ≤ t → ∀ x, R ≤ ‖x‖ →
      ‖A t x‖ ≤ M * ‖x‖⁻¹ ^ 2 ∧ ‖iteratedFDeriv ℝ 1 (A t) x‖ ≤ M * ‖x‖⁻¹ ^ 3 ∧
        ‖iteratedFDeriv ℝ 2 (A t) x‖ ≤ M * ‖x‖⁻¹ ^ 4 := by
  obtain ⟨r, hr, hs⟩ := hc.isCompact.isBounded.subset_closedBall_lt 1 0
  refine ⟨2 * r, Cp * ∫ z, ‖f z‖, by linarith,
    mul_nonneg hCp (integral_nonneg fun _ => norm_nonneg _), fun t ht x hx => ?_⟩
  have h := hA.decay 0 r (by linarith) hs t ht x (by simpa using hx)
  simp only [sub_zero] at h
  exact ⟨h.1.trans_eq (by ring), h.2.1.trans_eq (by ring), h.2.2.trans_eq (by ring)⟩

/-- The curl of the potential is in all Lebesgue spaces with finite exponent above one. -/
theorem bridge_curl_memLp (hCp : 0 ≤ Cp) (hc : HasCompactSupport f)
    (hA : IsHeatPotential Cp f A) {t : ℝ} (ht : 0 ≤ t) {p : ℝ≥0∞} (hp : 1 < p.toReal) :
    MemLp (curl (A t)) p volume := by
  obtain ⟨R, M, hR, hM, hd⟩ := bridge_pot_decay hCp hc hA
  refine bridge_memLp_of_decay (bridge_curl_smooth (hA.smooth t ht)).continuous
    (M := ‖bridge_curlL‖ * M) (r := R) (by linarith) (fun x hx => ?_) hp
  refine (bridge_norm_curl_le _ x).trans ?_
  rw [mul_assoc]
  gcongr
  exact (hd t ht x hx).2.1

/-- The gradient of the curl of the potential is square integrable. -/
theorem bridge_grad_curl_memLp (hCp : 0 ≤ Cp) (hc : HasCompactSupport f)
    (hA : IsHeatPotential Cp f A) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (grad (curl (A t))) 2 volume := by
  obtain ⟨R, M, hR, hM, hd⟩ := bridge_pot_decay hCp hc hA
  refine bridge_memLp_of_decay
    (bridge_grad_smooth (bridge_curl_smooth (hA.smooth t ht))).continuous
    (M := ‖bridge_gradL‖ * ‖bridge_curlL‖ * M) (r := R) (by linarith) (fun x hx => ?_) (by simp)
  refine (bridge_norm_grad_curl_le (hA.smooth t ht) x).trans ?_
  rw [mul_assoc _ M]
  have hx1 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hR.trans hx)
  gcongr
  refine (hd t ht x hx).2.2.trans ?_
  gcongr M * ?_
  exact pow_le_pow_of_le_one (by positivity) hx1 (by norm_num)

theorem bridge_cls_sub {F : Type} [NormedAddCommGroup F] {φ ψ : E → F}
    (hφ : MemLp φ 2 volume) (hψ : MemLp ψ 2 volume) :
    ⇑(bridge_cls φ - bridge_cls ψ) =ᵐ[volume] fun x => φ x - ψ x := by
  filter_upwards [Lp.coeFn_sub (bridge_cls φ) (bridge_cls ψ), bridge_cls_coe hφ,
    bridge_cls_coe hψ] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-- **Approximation by cutoff fields.** One sequence of cutoff functions works for all times,
for the field, for its gradient, and for the residual of the heat equation. -/
theorem bridge_exists_approx (hCp : 0 ≤ Cp) (hc : HasCompactSupport f)
    (hA : IsHeatPotential Cp f A) : ∃ (C : ℝ) (ρ : ℕ → ℝ) (χ : ℕ → E → ℝ) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧ (∀ n, bridge_IsCutoff C (ρ n) (χ n)) ∧ ∀ n t, 0 ≤ t →
        ‖bridge_cls (curl fun y => χ n y • A t y) - bridge_cls (curl (A t))‖ ≤ ε n ∧
        ‖bridge_cls (grad (curl fun y => χ n y • A t y)) - bridge_cls (grad (curl (A t)))‖
          ≤ ε n ∧
        ‖bridge_cls fun x => curl (fun y => χ n y • lap (A t) y) x
          - lap (curl fun y => χ n y • A t y) x‖ ≤ ε n := by
  obtain ⟨R, M, hR, hM, hd⟩ := bridge_pot_decay hCp hc hA
  obtain ⟨C, hC, hχ⟩ := bridge_exists_cutoff
  obtain ⟨c, hc0, hb⟩ := bridge_cut_bounds
  have hρ : ∀ n : ℕ, 0 < R + n := fun n => by positivity
  choose χ hχ using fun n : ℕ => hχ (R + n) (hρ n)
  refine ⟨C, fun n => R + n, χ, fun n => c * (1 + C) * M * (bridge_tailK * (√(2 * (R + n)))⁻¹),
    ?_, hχ, fun n t ht => ?_⟩
  · have h1 : Tendsto (fun n : ℕ => 2 * (R + (n : ℝ))) atTop atTop :=
      (tendsto_atTop_add_const_left _ R tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
    have h2 := ((Real.tendsto_sqrt_atTop.comp h1).inv_tendsto_atTop.const_mul
      bridge_tailK).const_mul (c * (1 + C) * M)
    simpa using h2
  · have hs := hA.smooth t ht
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨b1, b2, b3⟩ := hb C (R + n) M (χ n) (A t) (hρ n) hM (hχ n) hs
      fun x hx => hd t ht x (by linarith)
    have h1 : 1 ≤ 2 * (R + n) := by linarith
    have hM' : 0 ≤ c * (1 + C) * M := by positivity
    have hq : ∀ x : E, 2 * (R + n) ≤ ‖x‖ → ∀ k, 3 ≤ k → ‖x‖⁻¹ ^ k ≤ ‖x‖⁻¹ ^ 3 := fun x hx k hk =>
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (h1.trans hx)) hk
    have hV := (hχ n).test hs (subset_univ _)
    refine ⟨?_, ?_, ?_⟩
    · exact bridge_norm_le_of_tail (bridge_cls_sub (bridge_test_memLp hV 2)
        (bridge_curl_memLp hCp hc hA ht (by simp))) h1 hM' (fun x hx => (b2 x hx).1)
        fun x hx => (b1 x hx).1
    · exact bridge_norm_le_of_tail (bridge_cls_sub (bridge_grad_memLp hV 2)
        (bridge_grad_curl_memLp hCp hc hA ht)) h1 hM' (fun x hx => (b2 x hx).2.1.trans
          (mul_le_mul_of_nonneg_left (hq x hx 4 (by norm_num)) hM')) fun x hx => (b1 x hx).2.1
    · refine bridge_norm_le_of_tail (bridge_cls_coe (bridge_memLp_of_ball ?_ b3 2)) h1 hM'
        (fun x hx => (b2 x hx).2.2.trans
          (mul_le_mul_of_nonneg_left (hq x hx 5 (by norm_num)) hM')) fun x hx => (b1 x hx).2.2
      exact (bridge_curl_smooth ((hχ n).smooth.smul (bridge_lap_smooth hs))).continuous.sub
        (bridge_lap_smooth hV.smooth).continuous

/-- The heat flow of a solenoidal test field and its gradient are limits of test fields. -/
theorem bridge_heat_mem (hCp : 0 ≤ Cp) (hf : IsTestField univ f) (hA : IsHeatPotential Cp f A)
    {t : ℝ} (ht : 0 ≤ t) : bridge_cls (heat t f) ∈ Hs univ ∧
      bridge_cls (grad (heat t f)) ∈ Xs univ := by
  obtain ⟨C, ρ, χ, ε, hε, hχ, hb⟩ := bridge_exists_approx hCp hf.compact hA
  have he : heat t f = curl (A t) := funext fun x => (hA.solenoidal hf.div_free t ht x).symm
  have hV : ∀ n, IsTestField univ (curl fun y => χ n y • A t y) := fun n =>
    (hχ n).test (hA.smooth t ht) (subset_univ _)
  rw [he]
  constructor
  · refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (f := fun n =>
      bridge_cls (curl fun y => χ n y • A t y)) (b := atTop) ?_
      (Eventually.of_forall fun n => bridge_cls_mem (hV n))
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n t ht).1) hε)
  · refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (f := fun n =>
      bridge_cls (grad (curl fun y => χ n y • A t y))) (b := atTop) ?_
      (Eventually.of_forall fun n => bridge_cls_grad_mem (hV n))
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n t ht).2.1) hε)

/-- The flow of three-space maps the gradient of a solenoidal test field to the gradient of
its heat flow. -/
theorem bridge_flow_heat {Cf : ℝ} {vel : L2G →L[ℝ] L6} {S N K}
    (h : IsStokesFlow Cf univ vel S N K) (hCp : 0 ≤ Cp) (hf : IsTestField univ f)
    (hA : IsHeatPotential Cp f A) {t : ℝ} (ht : 0 ≤ t) :
    S t (bridge_xcls f) = bridge_xcls (heat t f) := by
  obtain ⟨C, ρ, χ, ε, hε, hχ, hb⟩ := bridge_exists_approx hCp hf.compact hA
  have hV : ∀ n s, 0 ≤ s → IsTestField univ (curl fun y => χ n y • A s y) := fun n s hs =>
    (hχ n).test (hA.smooth s hs) (subset_univ _)
  have he : ∀ s, 0 ≤ s → heat s f = curl (A s) := fun s hs =>
    funext fun x => (hA.solenoidal hf.div_free s hs x).symm
  have hlim : ∀ s, 0 ≤ s → Tendsto (fun n => bridge_xcls (curl fun y => χ n y • A s y)) atTop
      (𝓝 (bridge_xcls (heat s f))) := by
    intro s hs
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hε
    change ‖((bridge_xcls (curl fun y => χ n y • A s y) : Xs univ) : L2G)
      - (bridge_xcls (heat s f) : L2G)‖ ≤ ε n
    rw [bridge_xcls_val (bridge_cls_grad_mem (hV n s hs)),
      bridge_xcls_val (bridge_heat_mem hCp hf hA hs).2, he s hs]
    exact (hb n s hs).2.1
  set J : ℝ := ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2) : ℝ) with hJ
  have hint : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2) : ℝ)) volume 0 t := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (r := (-(1 / 2) : ℝ)) (by norm_num)).comp_sub_left t
    simpa using this.symm
  have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..t, N (t - s) (bridge_cls fun x =>
      curl (fun y => χ n y • lap (A s) y) x - lap (curl fun y => χ n y • A s y) x)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => J * ε n) (fun n => ?_) (by simpa using hε.const_mul J)
    rw [hJ, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hint.mul_const _)
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff]
    filter_upwards [hne] with s hst hs
    have hs0 : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hst)
    exact ((N (t - s)).le_opNorm _).trans (mul_le_mul (h.N_norm _ hs0) (hb n s hs.1.le).2.2
      (norm_nonneg _) (by positivity))
  have h1 := (((S t).continuous.tendsto _).comp (hlim 0 le_rfl)).add hI
  have h2 : Tendsto (fun n => bridge_xcls (curl fun y => χ n y • A t y)) atTop
      (𝓝 (S t (bridge_xcls (heat 0 f)) + 0)) := by
    refine h1.congr fun n => ?_
    exact (bridge_duhamel_cut h hA (hχ n) ht).symm
  have h3 : heat 0 f = f := funext fun x => ite_eq_left le_rfl
  rw [h3, add_zero] at h2
  exact tendsto_nhds_unique h2 (hlim t ht)

end NoSlip
