-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Decay away from the center

Integrals of negative powers of the distance outside a ball, bounds for all derivatives of the
scaled cutoff, and products of fields that decay with all their derivatives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The model tail: a negative power of the norm outside the ball of radius two. -/
def pulse_model (k : ℕ) (x : E) : ℝ := if 2 ≤ ‖x‖ then ‖x‖⁻¹ ^ k else 0

theorem pulse_model_memLp {k : ℕ} (hk : 3 ≤ k) : MemLp (pulse_model k) 2 (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable (pulse_model k) (volume : Measure E) := by
    refine (Measurable.ite (measurableSet_le measurable_const measurable_norm) ?_
      measurable_const).aestronglyMeasurable
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hi : Integrable (fun x : E => (2 : ℝ) ^ 6 * (1 + ‖x‖) ^ (-(6 : ℝ))) volume :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hi.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold pulse_model
  split_ifs with hx
  · have h1 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : ‖x‖⁻¹ ^ k ≤ ‖x‖⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) h1 hk
    have h3 : ‖x‖⁻¹ ≤ 2 * (1 + ‖x‖)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (‖x‖⁻¹ ^ k) ^ 2 ≤ (‖x‖⁻¹ ^ 3) ^ 2 := by gcongr
      _ = ‖x‖⁻¹ ^ 6 := by ring
      _ ≤ (2 * (1 + ‖x‖)⁻¹) ^ 6 := by gcongr
      _ = _ := by rw [mul_pow, inv_pow]
  · simp only [norm_zero]
    simp
    positivity

/-- The scaling of the square integral norm. -/
theorem pulse_eLpNorm_scale {f : E → ℝ} (hf : AEStronglyMeasurable f volume) (y : E) {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm (fun x => f (ρ⁻¹ • (x - y))) 2 volume
      = ENNReal.ofReal (ρ ^ (3 / 2 : ℝ)) * eLpNorm f 2 volume := by
  have hmap : Measure.map (fun x : E => ρ⁻¹ • (x - y)) volume
      = ENNReal.ofReal (ρ ^ 3) • (volume : Measure E) := by
    have h1 : (fun x : E => ρ⁻¹ • (x - y)) = (fun x : E => ρ⁻¹ • x) ∘ fun x => x - y := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_sub_right_eq_self,
      Measure.map_addHaar_smul volume (by positivity)]
    congr 2
    simp [abs_of_pos hρ]
  have h2 : eLpNorm (fun x => f (ρ⁻¹ • (x - y))) 2 volume
      = eLpNorm f 2 (Measure.map (fun x : E => ρ⁻¹ • (x - y)) volume) := by
    refine (eLpNorm_map_measure ?_ (by fun_prop)).symm
    rw [hmap]
    exact hf.smul_measure _
  rw [h2, hmap, eLpNorm_smul_measure_of_ne_top (by simp) _ _ hf, smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by simp)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  norm_num

omit [NormedSpace ℝ H] in
/-- Square integral bound for a field that vanishes in the ball of radius `2ρ` and decays like
a power of the distance outside. -/
theorem pulse_tail {k : ℕ} (hk : 3 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (y : E) (ρ M : ℝ) (u : E → H),
    AEStronglyMeasurable u volume → 0 < ρ → 0 ≤ M → (∀ x, ‖x - y‖ < 2 * ρ → u x = 0) →
    (∀ x, 2 * ρ ≤ ‖x - y‖ → ‖u x‖ ≤ M * ‖x - y‖⁻¹ ^ k) →
    eLpNorm u 2 volume ≤ ENNReal.ofReal (C * ρ ^ (3 / 2 - k : ℝ) * M) := by
  have hm := pulse_model_memLp hk
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ eLpNorm (pulse_model k) 2 volume = ENNReal.ofReal T :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne).symm⟩
  refine ⟨T + 1, by positivity,
    fun y ρ M u hum hρ hM h0 hu => ?_⟩
  have h1 : ∀ x, ‖u x‖ ≤ (M * ρ⁻¹ ^ k) * ‖pulse_model k (ρ⁻¹ • (x - y))‖ := by
    intro x
    have hn : ‖ρ⁻¹ • (x - y)‖ = ρ⁻¹ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases hx : 2 * ρ ≤ ‖x - y‖
    · have h2 : 2 ≤ ‖ρ⁻¹ • (x - y)‖ := by
        rw [hn, ← div_eq_inv_mul, le_div_iff₀ hρ]; exact hx
      rw [pulse_model, ite_eq_left h2, Real.norm_of_nonneg (by positivity), hn]
      refine (hu x hx).trans (le_of_eq ?_)
      rw [mul_inv, inv_inv, mul_pow, mul_assoc, ← mul_assoc (ρ⁻¹ ^ k), ← mul_pow,
        inv_mul_cancel₀ hρ.ne', one_pow, one_mul]
    · rw [h0 x (not_le.1 hx), norm_zero]
      positivity
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hum (Eventually.of_forall h1) 2).trans ?_
  rw [pulse_eLpNorm_scale hm.aestronglyMeasurable y hρ, hT,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ρ ^ (3 / 2 - k : ℝ) = ρ⁻¹ ^ k * ρ ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_sub hρ, Real.rpow_natCast, inv_pow]; field_simp
  rw [h3]
  calc M * ρ⁻¹ ^ k * (ρ ^ (3 / 2 : ℝ) * T)
      = T * (ρ⁻¹ ^ k * ρ ^ (3 / 2 : ℝ)) * M := by ring
    _ ≤ _ := by gcongr; linarith

/-- At the point `x` the derivatives of `u` up to order `m` decay like the powers `k + j` of the
distance `r`. -/
def pulse_Dec (m k : ℕ) (M r : ℝ) (u : E → H) (x : E) : Prop :=
  ∀ j ≤ m, ‖iteratedFDeriv ℝ j u x‖ ≤ M * r⁻¹ ^ (k + j)

theorem pulse_dec_add {m k : ℕ} {M M' r : ℝ} {u v : E → H} {x : E} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (h : pulse_Dec m k M r u x) (h' : pulse_Dec m k M' r v x) :
    pulse_Dec m k (M + M') r (fun y => u y + v y) x := by
  intro j hj
  have : iteratedFDeriv ℝ j (fun y => u y + v y) x
      = iteratedFDeriv ℝ j u x + iteratedFDeriv ℝ j v x :=
    iteratedFDeriv_add_apply (hu.of_le (by exact_mod_cast le_top)).contDiffAt
      (hv.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [this, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h j hj) (h' j hj))

theorem pulse_dec_sum {m k : ℕ} {M r : ℝ} {u : Fin 3 → E → H} {x : E}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (h : ∀ i, pulse_Dec m k M r (u i) x) :
    pulse_Dec m k (3 * M) r (fun y => ∑ i, u i y) x := by
  simp only [Fin.sum_univ_three]
  have := pulse_dec_add ((hu 0).add (hu 1)) (hu 2) (pulse_dec_add (hu 0) (hu 1) (h 0) (h 1)) (h 2)
  convert this using 1
  ring

theorem pulse_dec_dir {m k : ℕ} {M r : ℝ} {u : E → H} {x : E} (hu : ContDiff ℝ ∞ u) {v : E}
    (hv : ‖v‖ ≤ 1) (h : pulse_Dec (m + 1) k M r u x) :
    pulse_Dec m (k + 1) M r (fun y => fderiv ℝ u y v) x := by
  intro j hj
  have h1 : (fun y => fderiv ℝ u y v) = (ContinuousLinearMap.apply ℝ H v) ∘ fderiv ℝ u := rfl
  have h2 : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  rw [h1]
  refine ((ContinuousLinearMap.apply ℝ H v).norm_iteratedFDeriv_comp_left
    h2.contDiffAt (by exact_mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have h3 : ‖ContinuousLinearMap.apply ℝ H v‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    rw [ContinuousLinearMap.apply_apply, one_mul]
    exact (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have h4 := h (j + 1) (by omega)
  calc _ ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) u x‖ := by gcongr
    _ ≤ _ := by rw [one_mul]; convert h4 using 2; ring

theorem pulse_dec_smul {m k l : ℕ} {a M r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hM : 0 ≤ M) {η : E → ℝ}
    {u : E → H} {x : E} (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) (h : pulse_Dec m k a r η x)
    (h' : pulse_Dec m l M r u x) :
    pulse_Dec m (k + l) (2 ^ m * (a * M)) r (fun y => η y • u y) x := by
  intro j hj
  refine (norm_iteratedFDeriv_smul_le hη hu x (n := j) (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (a * M * r⁻¹ ^ (k + l + j)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 := h i (hij.trans hj)
        have h2 := h' (j - i) ((Nat.sub_le _ _).trans hj)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ (a * r⁻¹ ^ (k + i)) * (M * r⁻¹ ^ (l + (j - i))) := by gcongr
          _ = a * M * (r⁻¹ ^ (k + i) * r⁻¹ ^ (l + (j - i))) := by ring
          _ = _ := by rw [← pow_add]; congr 2; omega
    _ = 2 ^ j * (a * M * r⁻¹ ^ (k + l + j)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2 ^ m * (a * M * r⁻¹ ^ (k + l + j)) := by gcongr; norm_num
    _ = _ := by ring

theorem pulse_dec_const_smul {m k : ℕ} {M r : ℝ} {u : E → H} {x : E} (hu : ContDiff ℝ ∞ u)
    {c : ℝ} (hc : 0 ≤ c) (h : pulse_Dec m k M r u x) :
    pulse_Dec m k (c * M) r (fun y => c • u y) x := by
  intro j hj
  have : iteratedFDeriv ℝ j (fun y => c • u y) x = c • iteratedFDeriv ℝ j u x :=
    iteratedFDeriv_const_smul_apply' (hu.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [this, norm_smul, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j hj) hc

theorem pulse_dec_mono {m m' k : ℕ} {M r : ℝ} {u : E → H} {x : E} (hm : m' ≤ m)
    (h : pulse_Dec m k M r u x) : pulse_Dec m' k M r u x := fun j hj => h j (hj.trans hm)

/-! ### The cutoff -/

/-- The fixed cutoff: one on the ball of radius two, zero off the ball of radius `5/2`. -/
def pulse_bump : ContDiffBump (0 : E) := ⟨2, 5 / 2, by norm_num, by norm_num⟩

/-- The cutoff at scale `ρ` about `y`. -/
def pulse_chi (y : E) (ρ : ℝ) (x : E) : ℝ := pulse_bump (ρ⁻¹ • (x - y))

theorem pulse_chi_smooth (y : E) (ρ : ℝ) : ContDiff ℝ ∞ (pulse_chi y ρ) :=
  pulse_bump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)

theorem pulse_chi_one {y : E} {ρ : ℝ} (hρ : 0 < ρ) {x : E} (hx : ‖x - y‖ ≤ 2 * ρ) :
    pulse_chi y ρ x = 1 := by
  refine pulse_bump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul,
    div_le_iff₀ hρ]
  exact hx

theorem pulse_chi_zero {y : E} {ρ : ℝ} (hρ : 0 < ρ) {x : E} (hx : 5 / 2 * ρ ≤ ‖x - y‖) :
    pulse_chi y ρ x = 0 := by
  refine pulse_bump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ hρ]
  exact hx

theorem pulse_bump_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, z ≠ 0 →
    ‖iteratedFDeriv ℝ j (pulse_bump : E → ℝ) z‖ ≤ C * ‖z‖⁻¹ ^ j := by
  have hs : ContDiff ℝ ∞ (pulse_bump : E → ℝ) := pulse_bump.contDiff
  have hc : Continuous (iteratedFDeriv ℝ j (pulse_bump : E → ℝ)) :=
    hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hcs : HasCompactSupport (iteratedFDeriv ℝ j (pulse_bump : E → ℝ)) :=
    pulse_bump.hasCompactSupport.iteratedFDeriv j
  have hg : Continuous fun z : E => ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (pulse_bump : E → ℝ) z‖ := by
    fun_prop
  have hgs : HasCompactSupport
      fun z : E => ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (pulse_bump : E → ℝ) z‖ := hcs.norm.mul_left
  obtain ⟨C, hC⟩ := hgs.exists_bound_of_continuous hg
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun z hz => ?_⟩
  have h1 := hC z
  rw [Real.norm_of_nonneg (by positivity)] at h1
  have hz' : 0 < ‖z‖ ^ j := pow_pos (norm_pos_iff.2 hz) j
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hz', mul_comm]
  exact h1

/-- All derivatives of the scaled cutoff decay like powers of the distance to the center, with
constants that do not depend on the scale. -/
theorem pulse_chi_dec (m : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ (y : E) (ρ : ℝ) (x : E), 0 < ρ → x ≠ y →
    pulse_Dec m 0 a ‖x - y‖ (pulse_chi y ρ) x := by
  choose C hC0 hC using pulse_bump_bound
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg fun j _ => hC0 j,
    fun y ρ x hρ hx j hj => ?_⟩
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h1 : iteratedFDeriv ℝ j (pulse_chi y ρ) x
      = iteratedFDeriv ℝ j (fun z : E => (pulse_bump : E → ℝ) (ρ⁻¹ • z)) (x - y) := by
    exact iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z : E => (pulse_bump : E → ℝ) (ρ⁻¹ • z)) j y x
  have h2 : iteratedFDeriv ℝ j (fun z : E => (pulse_bump : E → ℝ) (ρ⁻¹ • z)) (x - y)
      = ρ⁻¹ ^ j • iteratedFDeriv ℝ j (pulse_bump : E → ℝ) (ρ⁻¹ • (x - y)) := by
    have hs : ContDiff ℝ j (pulse_bump : E → ℝ) := pulse_bump.contDiff
    rw [iteratedFDeriv_comp_const_smul _ hs]
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by positivity), zero_add]
  have h3 := hC j (ρ⁻¹ • (x - y)) (smul_ne_zero (by positivity) (sub_ne_zero.2 hx))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
  have h4 : C j ≤ ∑ j ∈ Finset.range (m + 1), C j :=
    Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_range.2 (by omega))
  calc _ ≤ ρ⁻¹ ^ j * (C j * (ρ⁻¹ * ‖x - y‖)⁻¹ ^ j) := by gcongr
    _ = C j * ‖x - y‖⁻¹ ^ j := by
        rw [mul_inv, inv_inv, mul_pow, inv_pow, inv_pow]
        field_simp
    _ ≤ _ := by gcongr

end NoSlip
