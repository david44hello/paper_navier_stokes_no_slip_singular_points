-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential
public import NoSlip.Pulse.Calc
public import NoSlip.Pulse.Tail

/-!
# The curl of the truncated potential

The localized field `curl (χ A(t))`: it is a solenoidal test field, it agrees with `curl A(t)`
near the center, and its errors decay away from the center.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The curl of the potential `u` truncated at scale `ρ` about `y`. -/
def pulse_V (u : E → E) (y : E) (ρ : ℝ) : E → E := curl fun x => pulse_chi y ρ x • u x

theorem pulse_V_smooth {u : E → E} (hu : ContDiff ℝ ∞ u) (y : E) (ρ : ℝ) :
    ContDiff ℝ ∞ (pulse_V u y ρ) :=
  pulse_contDiff_curl (pulse_contDiff_smul (pulse_chi_smooth y ρ) hu)

theorem pulse_curl_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : curl u =ᶠ[𝓝 x] curl v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  rw [pulse_curl_eq, pulse_curl_eq, hz]

theorem pulse_grad_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : grad u x = grad v x := by
  rw [pulse_grad_eq, pulse_grad_eq, h.fderiv_eq]

theorem pulse_curl_zero (x : E) : curl (fun _ => 0) x = 0 := by
  rw [pulse_curl_eq]; simp

theorem pulse_grad_zero (x : E) : grad (fun _ => 0) x = 0 := by
  rw [pulse_grad_eq]; simp

/-- Near a point of the inner ball the truncation is not visible. -/
theorem pulse_V_inner (u : E → E) {y x : E} {ρ : ℝ} (hx : ‖x - y‖ < 2 * ρ) :
    pulse_V u y ρ =ᶠ[𝓝 x] curl u := by
  have hρ : 0 < ρ := by linarith [norm_nonneg (x - y)]
  refine pulse_curl_congr ?_
  have : ∀ᶠ z in 𝓝 x, ‖z - y‖ < 2 * ρ :=
    (continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hx)
  filter_upwards [this] with z hz
  rw [pulse_chi_one hρ hz.le, one_smul]

theorem pulse_trunc_support {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (u : E → H) {y : E}
    {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (fun x => pulse_chi y ρ x • u x) ⊆ closedBall y (5 / 2 * ρ) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall, dist_eq_norm, not_le] at h
  exact hx (by simp [pulse_chi_zero hρ h.le])

theorem pulse_curl_support (u : E → E) : tsupport (curl u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra h
  refine hx ?_
  rw [pulse_curl_eq, image_eq_zero_of_notMem_tsupport
    (fun h' => h (tsupport_fderiv_subset ℝ h')), map_zero]

theorem pulse_grad_support (u : E → E) : tsupport (grad u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra h
  refine hx ?_
  rw [pulse_grad_eq, image_eq_zero_of_notMem_tsupport
    (fun h' => h (tsupport_fderiv_subset ℝ h')), map_zero]

theorem pulse_V_support (u : E → E) {y : E} {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (pulse_V u y ρ) ⊆ closedBall y (5 / 2 * ρ) :=
  (pulse_curl_support _).trans (pulse_trunc_support u hρ)

theorem pulse_V_test {u : E → E} (hu : ContDiff ℝ ∞ u) {y : E} {ρ : ℝ} (hρ : 0 < ρ) {D : Set E}
    (hD : closedBall y (3 * ρ) ⊆ D) : IsTestField D (pulse_V u y ρ) where
  smooth := pulse_V_smooth hu y ρ
  compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (5 / 2 * ρ))
    ((subset_tsupport _).trans (pulse_V_support u hρ))
  support := (pulse_V_support u hρ).trans
    ((closedBall_subset_closedBall (by linarith)).trans hD)
  div_free := pulse_divg_curl (pulse_contDiff_smul (pulse_chi_smooth y ρ) hu)

/-! ### Pointwise bounds -/

theorem pulse_curl_bound {k : ℕ} {M r : ℝ} {u : E → E} {x : E}
    (h : pulse_Dec 1 k M r u x) : ‖curl u x‖ ≤ ‖pulse_curlL‖ * (M * r⁻¹ ^ (k + 1)) := by
  rw [pulse_curl_eq]
  refine (pulse_curlL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have := h 1 le_rfl
  rwa [← norm_iteratedFDeriv_one]

theorem pulse_grad_curl_bound {k : ℕ} {M r : ℝ} {u : E → E} {x : E} (hu : ContDiff ℝ ∞ u)
    (h : pulse_Dec 2 k M r u x) :
    ‖grad (curl u) x‖ ≤ ‖pulse_gradL‖ * (‖pulse_curlL‖ * (M * r⁻¹ ^ (k + 2))) := by
  rw [pulse_grad_eq]
  refine (pulse_gradL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h1 : ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  have h2 := h 2 le_rfl
  rw [← h1] at h2
  have h3 : 0 ≤ M * r⁻¹ ^ (k + 2) := (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)).trans h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [pulse_fderiv_curl hu, mul_assoc]
  refine (pulse_curlL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

theorem pulse_norm_ee (i : Fin 3) : ‖ee i‖ ≤ 1 := by simp [ee]

theorem pulse_low_dec {a M r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hM : 0 ≤ M) {η : E → ℝ} {u : E → E}
    {x : E} (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) (h : pulse_Dec 3 0 a r η x)
    (h' : pulse_Dec 2 2 M r u x) : pulse_Dec 1 4 (18 * (a * M)) r (pulse_low η u) x := by
  have key : ∀ i, pulse_Dec 1 4 (6 * (a * M)) r (fun x => (2 : ℝ) • (fderiv ℝ η x (ee i) •
      fderiv ℝ u x (ee i)) + fderiv ℝ (fun y => fderiv ℝ η y (ee i)) x (ee i) • u x) x := by
    intro i
    have h1 : pulse_Dec 2 1 a r (fun y => fderiv ℝ η y (ee i)) x :=
      pulse_dec_dir hη (pulse_norm_ee i) h
    have h2 : pulse_Dec 1 3 M r (fun y => fderiv ℝ u y (ee i)) x :=
      pulse_dec_dir hu (pulse_norm_ee i) h'
    have h3 := pulse_dec_dir (pulse_contDiff_dir hη (ee i)) (pulse_norm_ee i) h1
    have h4 := pulse_dec_smul hr ha hM (pulse_contDiff_dir hη (ee i)) (pulse_contDiff_dir hu (ee i))
      (pulse_dec_mono one_le_two h1) h2
    have h5 := pulse_dec_smul hr ha hM (pulse_contDiff_dir (pulse_contDiff_dir hη (ee i)) (ee i)) hu
      h3 (pulse_dec_mono one_le_two h')
    have h6 := pulse_dec_add (pulse_contDiff_smul contDiff_const
        (pulse_contDiff_smul (pulse_contDiff_dir hη (ee i)) (pulse_contDiff_dir hu (ee i))))
      (pulse_contDiff_smul (pulse_contDiff_dir (pulse_contDiff_dir hη (ee i)) (ee i)) hu)
      (pulse_dec_const_smul (pulse_contDiff_smul (pulse_contDiff_dir hη (ee i))
        (pulse_contDiff_dir hu (ee i))) zero_le_two h4) h5
    convert h6 using 1
    ring
  have hs := pulse_dec_sum (fun i => (pulse_contDiff_smul contDiff_const
        (pulse_contDiff_smul (pulse_contDiff_dir hη (ee i)) (pulse_contDiff_dir hu (ee i)))).add
      (pulse_contDiff_smul (pulse_contDiff_dir (pulse_contDiff_dir hη (ee i)) (ee i)) hu)) key
  have h18 : 18 * (a * M) = 3 * (6 * (a * M)) := by ring
  rw [h18]
  exact hs

/-- Far from the center: the error of the truncation in the field, in its gradient, and the
residual of the heat equation. -/
theorem pulse_far : ∃ C : ℝ, 0 < C ∧ ∀ (u : E → E) (y : E) (ρ M : ℝ), ContDiff ℝ ∞ u → 0 < ρ →
    0 ≤ M → (∀ x, 2 * ρ ≤ ‖x - y‖ → pulse_Dec 2 2 M ‖x - y‖ u x) → ∀ x, 2 * ρ ≤ ‖x - y‖ →
      ‖pulse_V u y ρ x - curl u x‖ ≤ C * M * ‖x - y‖⁻¹ ^ 3 ∧
      ‖grad (pulse_V u y ρ) x - grad (curl u) x‖ ≤ C * M * ‖x - y‖⁻¹ ^ 4 ∧
      ‖curl (fun z => pulse_chi y ρ z • lap u z) x - lap (pulse_V u y ρ) x‖
        ≤ C * M * ‖x - y‖⁻¹ ^ 5 := by
  obtain ⟨a, ha, hchi⟩ := pulse_chi_dec 3
  set c := ‖pulse_curlL‖
  set g := ‖pulse_gradL‖
  have hc : 0 ≤ c := norm_nonneg pulse_curlL
  have hg : 0 ≤ g := norm_nonneg pulse_gradL
  refine ⟨1 + c * (4 * (a + 1)) + g * (c * (4 * (a + 1))) + c * (18 * a), by positivity,
    fun u y ρ M hu hρ hM hdec x hx => ?_⟩
  have hr : 0 < ‖x - y‖ := by linarith
  have hxy : x ≠ y := fun h => by simp [h] at hr
  have hη := pulse_chi_smooth y ρ
  have hd := hchi y ρ x hρ hxy
  have hu' := hdec x hx
  -- the cutoff minus one
  have hζ : ContDiff ℝ ∞ fun z => pulse_chi y ρ z + (-1 : ℝ) := hη.add contDiff_const
  have hone : pulse_Dec 2 0 1 ‖x - y‖ (fun _ : E => (-1 : ℝ)) x := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [iteratedFDeriv_const_of_ne hj.ne']
      simp only [Pi.zero_apply, norm_zero]
      positivity
  have hζd := pulse_dec_add hη contDiff_const (pulse_dec_mono (by norm_num : 2 ≤ 3) hd) hone
  have hpd : pulse_Dec 2 2 (4 * ((a + 1) * M)) ‖x - y‖
      (fun z => (pulse_chi y ρ z + (-1 : ℝ)) • u z) x := by
    have := pulse_dec_smul hr (by positivity) hM hζ hu hζd hu'
    convert this using 1
    norm_num
  have hps := pulse_contDiff_smul hζ hu
  have hcu : ∀ z, pulse_V u y ρ z - curl u z
      = curl (fun z => (pulse_chi y ρ z + (-1 : ℝ)) • u z) z := by
    intro z
    rw [pulse_V, ← pulse_curl_sub (pulse_contDiff_smul hη hu) hu]
    congr 1
    funext w
    module
  have hP : ∀ n, 0 ≤ M * ‖x - y‖⁻¹ ^ n := fun n => by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hcu]
    refine (pulse_curl_bound (pulse_dec_mono one_le_two hpd)).trans ?_
    calc _ = (c * (4 * (a + 1))) * (M * ‖x - y‖⁻¹ ^ 3) := by ring
      _ ≤ (1 + c * (4 * (a + 1)) + g * (c * (4 * (a + 1))) + c * (18 * a))
          * (M * ‖x - y‖⁻¹ ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (hP 3)
        have : 0 ≤ g * (c * (4 * (a + 1))) := by positivity
        have : 0 ≤ c * (18 * a) := by positivity
        linarith
      _ = _ := by ring
  · have h1 : grad (pulse_V u y ρ) x - grad (curl u) x
        = grad (curl fun z => (pulse_chi y ρ z + (-1 : ℝ)) • u z) x := by
      rw [← funext hcu]
      simp only [pulse_grad_eq]
      rw [fderiv_fun_sub ((pulse_V_smooth hu y ρ).differentiable (by simp) x)
        ((pulse_contDiff_curl hu).differentiable (by simp) x), map_sub]
    rw [h1]
    refine (pulse_grad_curl_bound hps hpd).trans ?_
    calc _ = (g * (c * (4 * (a + 1)))) * (M * ‖x - y‖⁻¹ ^ 4) := by ring
      _ ≤ (1 + c * (4 * (a + 1)) + g * (c * (4 * (a + 1))) + c * (18 * a))
          * (M * ‖x - y‖⁻¹ ^ 4) := by
        refine mul_le_mul_of_nonneg_right ?_ (hP 4)
        have : 0 ≤ c * (4 * (a + 1)) := by positivity
        have : 0 ≤ c * (18 * a) := by positivity
        linarith
      _ = _ := by ring
  · have h1 := pulse_residual hη hu x
    rw [pulse_V, h1, norm_neg]
    refine (pulse_curl_bound (pulse_low_dec hr ha hM hη hu hd hu')).trans ?_
    calc _ = (c * (18 * a)) * (M * ‖x - y‖⁻¹ ^ 5) := by ring
      _ ≤ (1 + c * (4 * (a + 1)) + g * (c * (4 * (a + 1))) + c * (18 * a))
          * (M * ‖x - y‖⁻¹ ^ 5) := by
        refine mul_le_mul_of_nonneg_right ?_ (hP 5)
        have : 0 ≤ c * (4 * (a + 1)) := by positivity
        have : 0 ≤ g * (c * (4 * (a + 1))) := by positivity
        linarith
      _ = _ := by ring

/-- Near the center the three errors vanish. -/
theorem pulse_near {u : E → E} (hu : ContDiff ℝ ∞ u) {y x : E} {ρ : ℝ} (hx : ‖x - y‖ < 2 * ρ) :
    pulse_V u y ρ x - curl u x = 0 ∧ grad (pulse_V u y ρ) x - grad (curl u) x = 0 ∧
      curl (fun z => pulse_chi y ρ z • lap u z) x - lap (pulse_V u y ρ) x = 0 := by
  have h := pulse_V_inner u hx
  refine ⟨sub_eq_zero.2 h.eq_of_nhds, sub_eq_zero.2 (pulse_grad_congr h), sub_eq_zero.2 ?_⟩
  have h1 := (pulse_V_inner (lap u) hx).eq_of_nhds
  rw [pulse_V] at h1
  rw [h1, ← pulse_lap_curl hu, pulse_lap_eq (pulse_contDiff_curl hu),
    pulse_lap_eq (pulse_V_smooth hu y ρ), (h.fderiv (𝕜 := ℝ)).fderiv_eq]

end NoSlip
