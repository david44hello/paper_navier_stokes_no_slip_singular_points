-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Ineq

/-!
# A pointwise bound by curl and divergence

The value of a compactly supported vector field at a point is bounded by the integral of its
antisymmetric derivatives and its divergence against the inverse square of the distance. The
kernel is the gradient of a smooth regularization of the Newton potential.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Powers of `1 + ‖z‖²`. -/
def interior_br (q : ℝ) (z : E) : ℝ := (1 + ‖z‖ ^ 2) ^ q

lemma interior_br_pos (q : ℝ) (z : E) : 0 < interior_br q z := by
  unfold interior_br; positivity

lemma interior_br_smooth (q : ℝ) : ContDiff ℝ ∞ (interior_br q) := by
  refine ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => ?_
  positivity

lemma interior_coord_smooth (j : Fin 3) : ContDiff ℝ ∞ (fun z : E => z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

lemma interior_pd_coord (j : Fin 3) (z : E) : interior_pd j (fun z : E => z j) z = 1 := by
  have : HasFDerivAt (fun z : E => z j) (EuclideanSpace.proj (𝕜 := ℝ) j : E →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  rw [interior_pd, this.fderiv]
  simp [ee]

lemma interior_pd_br (q : ℝ) (j : Fin 3) (z : E) :
    interior_pd j (interior_br q) z = 2 * q * (z j * interior_br (q - 1) z) := by
  have h1 : HasFDerivAt (fun z : E => 1 + ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  have h2 := h1.rpow_const (p := q) (Or.inl (by positivity))
  have h3 : fderiv ℝ (interior_br q) z = _ := h2.fderiv
  have h4 : inner ℝ z (ee j) = z j := by
    rw [ee, EuclideanSpace.inner_single_right]
    simp
  rw [interior_pd, h3]
  change (q * (1 + ‖z‖ ^ 2) ^ (q - 1)) • (2 • inner ℝ z (ee j)) = _
  rw [h4, interior_br]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The regularized Newton potential, up to a constant factor. -/
def interior_phi (z : E) : ℝ := -interior_br (-1 / 2) z

lemma interior_phi_smooth : ContDiff ℝ ∞ interior_phi := (interior_br_smooth _).neg

lemma interior_pd_phi (j : Fin 3) (z : E) :
    interior_pd j interior_phi z = z j * interior_br (-3 / 2) z := by
  have h : interior_phi = fun z => (-1 : ℝ) * interior_br (-1 / 2) z := by
    funext z; simp [interior_phi]
  rw [h, interior_pd_mul contDiff_const (interior_br_smooth _), interior_pd_br]
  simp only [interior_pd, fderiv_fun_const]
  norm_num

lemma interior_lap_phi (z : E) :
    ∑ j, interior_pd j (interior_pd j interior_phi) z = 3 * interior_br (-5 / 2) z := by
  have h : ∀ j, interior_pd j (interior_pd j interior_phi) z
      = interior_br (-3 / 2) z - 3 * (z j ^ 2 * interior_br (-5 / 2) z) := by
    intro j
    have : interior_pd j interior_phi = fun z => z j * interior_br (-3 / 2) z :=
      funext fun z => interior_pd_phi j z
    rw [this, interior_pd_mul (interior_coord_smooth j) (interior_br_smooth _), interior_pd_coord,
      interior_pd_br]
    norm_num
    ring
  have h2 : interior_br (-3 / 2) z = (1 + ‖z‖ ^ 2) * interior_br (-5 / 2) z := by
    simp only [interior_br]
    conv_rhs => rw [← Real.rpow_one (1 + ‖z‖ ^ 2), Real.rpow_one,
      show (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (-5 / 2 : ℝ)
        = (1 + ‖z‖ ^ 2) ^ (1 : ℝ) * (1 + ‖z‖ ^ 2) ^ (-5 / 2 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add (by positivity)]
    norm_num
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h2,
    interior_norm_sq z]
  simp
  ring

lemma interior_pd_phi_le (j : Fin 3) (z : E) : |interior_pd j interior_phi z| ≤ ‖z‖⁻¹ ^ 2 := by
  rw [interior_pd_phi, abs_mul, abs_of_pos (interior_br_pos _ _)]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have n0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : |z j| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z j
  have h2 : interior_br (-3 / 2) z ≤ (‖z‖ ^ 3)⁻¹ := by
    have : ‖z‖ ^ 3 = (‖z‖ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul n0.le, ← Real.rpow_natCast ‖z‖ 3]
      norm_num
    rw [interior_br, neg_div, Real.rpow_neg (by positivity), this]
    gcongr
    linarith
  calc |z j| * interior_br (-3 / 2) z ≤ ‖z‖ * (‖z‖ ^ 3)⁻¹ := by
        gcongr
        exact (interior_br_pos _ _).le
    _ = _ := by field_simp

/-- The potential at scale `1/c`. -/
def interior_phic (c : ℝ) (z : E) : ℝ := c * interior_phi (c • z)

lemma interior_scale_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ fun z => f (c • z) := hf.comp (contDiff_const_smul c)

lemma interior_pd_scale {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a c : ℝ) (j : Fin 3) (z : E) :
    interior_pd j (fun z => a * f (c • z)) z = a * c * interior_pd j f (c • z) := by
  have h1 : HasFDerivAt (fun z : E => c • z) (c • ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).const_smul c
  have h2 : HasFDerivAt f (fderiv ℝ f (c • z)) (c • z) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have h3 := (h2.comp z h1).const_mul a
  have h4 : fderiv ℝ (fun z => a * f (c • z)) z = _ := h3.fderiv
  rw [interior_pd, h4]
  simp [interior_pd]
  ring

lemma interior_phic_smooth (c : ℝ) : ContDiff ℝ ∞ (interior_phic c) :=
  contDiff_const.mul (interior_scale_smooth interior_phi_smooth c)

lemma interior_pd_phic (c : ℝ) (j : Fin 3) (z : E) :
    interior_pd j (interior_phic c) z = c ^ 2 * interior_pd j interior_phi (c • z) := by
  have := interior_pd_scale interior_phi_smooth c c j z
  rw [show interior_phic c = fun z => c * interior_phi (c • z) from rfl, this]
  ring

lemma interior_pd_phic_le {c : ℝ} (hc : 0 < c) (j : Fin 3) (z : E) :
    |interior_pd j (interior_phic c) z| ≤ ‖z‖⁻¹ ^ 2 := by
  rw [interior_pd_phic, abs_mul, abs_of_nonneg (sq_nonneg c)]
  calc c ^ 2 * |interior_pd j interior_phi (c • z)| ≤ c ^ 2 * ‖c • z‖⁻¹ ^ 2 := by
        gcongr
        exact interior_pd_phi_le j _
    _ = _ := by
        rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, mul_pow, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hc.ne', one_pow, one_mul]

lemma interior_lap_phic (c : ℝ) (z : E) :
    ∑ j, interior_pd j (interior_pd j (interior_phic c)) z
      = c ^ 3 * (3 * interior_br (-5 / 2) (c • z)) := by
  rw [← interior_lap_phi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : interior_pd j (interior_phic c) = fun z => c ^ 2 * interior_pd j interior_phi (c • z) :=
    funext fun z => interior_pd_phic c j z
  rw [this, interior_pd_scale (interior_pd_smooth interior_phi_smooth j)]
  ring

/-- Two integrations by parts: the Laplacian of a potential against a field. -/
lemma interior_div_curl {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {v : Fin 3 → E → ℝ}
    (hv : ∀ k, ContDiff ℝ ∞ (v k)) (hs : ∀ k, HasCompactSupport (v k)) (k : Fin 3) :
    ∫ x, (∑ j, interior_pd j (interior_pd j φ) x) * v k x
      = ∫ x, -((∑ j, interior_pd j φ x * (interior_pd j (v k) x - interior_pd k (v j) x))
        + interior_pd k φ x * ∑ j, interior_pd j (v j) x) := by
  have dφ := fun j => interior_pd_smooth hφ j
  have ddφ := fun i j => interior_pd_smooth (dφ j) i
  have dv := fun i j => interior_pd_smooth (hv j) i
  have sv := fun i j => interior_pd_support (hs j) i
  have i1 : ∀ i j l, Integrable fun x => interior_pd i (interior_pd j φ) x * v l x := fun i j l =>
    interior_int ((ddφ i j).continuous.mul (hv l).continuous) (hs l).mul_left
  have i2 : ∀ i j l, Integrable fun x => interior_pd i φ x * interior_pd j (v l) x := fun i j l =>
    interior_int ((dφ i).continuous.mul (dv j l).continuous) (sv j l).mul_left
  have p : ∀ i j l, ∫ x, interior_pd i (interior_pd j φ) x * v l x
      = -∫ x, interior_pd j φ x * interior_pd i (v l) x := fun i j l =>
    interior_parts (dφ j) (hv l) (hs l) i
  -- the mixed term
  have e2 : ∑ j, ∫ x, interior_pd j φ x * interior_pd k (v j) x
      = ∑ j, ∫ x, interior_pd k φ x * interior_pd j (v j) x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := p k j j
    have h2 := p j k j
    have h3 : ∀ x, interior_pd k (interior_pd j φ) x = interior_pd j (interior_pd k φ) x :=
      fun x => interior_pd_pd hφ k j x
    simp only [h3] at h1
    linarith
  have e1 : ∫ x, (∑ j, interior_pd j (interior_pd j φ) x) * v k x
      = -∑ j, ∫ x, interior_pd j φ x * interior_pd j (v k) x := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => i1 j j k, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => p j j k
  rw [e1, integral_neg]
  congr 1
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [integral_add, integral_sub, integral_finsetSum _ fun j _ => i2 j j k,
    integral_finsetSum _ fun j _ => i2 j k j, integral_finsetSum _ fun j _ => i2 k j j, e2]
  · ring
  · exact integrable_finsetSum _ fun j _ => i2 j j k
  · exact integrable_finsetSum _ fun j _ => i2 j k j
  · exact (integrable_finsetSum _ fun j _ => i2 j j k).sub
      (integrable_finsetSum _ fun j _ => i2 j k j)
  · exact integrable_finsetSum _ fun j _ => i2 k j j

/-- The total mass of the regularized delta function. -/
def interior_mass : ℝ := ∫ z : E, 3 * interior_br (-5 / 2) z

lemma interior_br_integrable : Integrable fun z : E => 3 * interior_br (-5 / 2) z := by
  have := (integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := 5)
    (by simp; norm_num)).const_mul 3
  simpa [interior_br] using this

lemma interior_mass_pos : 0 < interior_mass := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) ?_ interior_br_integrable
    (fun z => (mul_pos three_pos (interior_br_pos _ z)).le) (mul_pos three_pos (interior_br_pos _ _)).ne'
  exact continuous_const.mul (interior_br_smooth _).continuous

lemma interior_decay : Tendsto (fun x : E => ‖x‖ ^ Module.finrank ℝ E
    * (interior_mass⁻¹ * (3 * interior_br (-5 / 2) x))) (Bornology.cobounded E) (𝓝 0) := by
  have h1 : Tendsto (fun x : E => 1 + ‖x‖ ^ 2) (Bornology.cobounded E) atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
  have h2 := (tendsto_inv_atTop_zero.comp h1).const_mul (interior_mass⁻¹ * 3)
  rw [mul_zero] at h2
  have m0 := interior_mass_pos
  refine squeeze_zero (fun x => ?_) (fun x => ?_) h2
  · have := interior_br_pos (-5 / 2) x
    positivity
  · have h3 : ‖x‖ ^ 3 ≤ (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) := by
      have : ‖x‖ ^ 3 = (‖x‖ ^ 2) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_natCast ‖x‖ 3]
        norm_num
      rw [this]
      gcongr
      linarith
    have h4 : (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) * interior_br (-5 / 2) x = (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [interior_br, ← Real.rpow_add (by positivity), ← Real.rpow_neg_one]
      norm_num
    have h5 : ‖x‖ ^ 3 * interior_br (-5 / 2) x ≤ (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [← h4]
      have := (interior_br_pos (-5 / 2) x).le
      gcongr
    calc ‖x‖ ^ Module.finrank ℝ E * (interior_mass⁻¹ * (3 * interior_br (-5 / 2) x))
        = interior_mass⁻¹ * 3 * (‖x‖ ^ 3 * interior_br (-5 / 2) x) := by simp; ring
      _ ≤ _ := by simp only [Function.comp_apply]; gcongr

/-- The pointwise bound at the origin. -/
lemma interior_newton_zero {v : Fin 3 → E → ℝ} (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hs : ∀ k, HasCompactSupport (v k)) (k : Fin 3) {F : E → ℝ} (hF : Integrable F)
    (hle : ∀ x, ‖x‖⁻¹ ^ 2 * ((∑ j, |interior_pd j (v k) x - interior_pd k (v j) x|)
      + |∑ j, interior_pd j (v j) x|) ≤ F x) : interior_mass * |v k 0| ≤ ∫ x, F x := by
  have m0 := interior_mass_pos
  have hlim := tendsto_integral_comp_smul_smul_of_integrable (μ := (volume : Measure E))
    (φ := fun x => interior_mass⁻¹ * (3 * interior_br (-5 / 2) x))
    (fun x => by have := interior_br_pos (-5 / 2) x; positivity)
    (by rw [integral_const_mul]; exact inv_mul_cancel₀ m0.ne') interior_decay
    (interior_int (hv k).continuous (hs k)) (hv k).continuous.continuousAt
  have hb : ∀ᶠ c : ℝ in atTop, |∫ x, (c ^ Module.finrank ℝ E
      * (interior_mass⁻¹ * (3 * interior_br (-5 / 2) (c • x)))) • v k x|
      ≤ interior_mass⁻¹ * ∫ x, F x := by
    filter_upwards [eventually_gt_atTop 0] with c hc
    have e : ∀ x, (c ^ Module.finrank ℝ E
        * (interior_mass⁻¹ * (3 * interior_br (-5 / 2) (c • x)))) • v k x
        = interior_mass⁻¹
          * ((∑ j, interior_pd j (interior_pd j (interior_phic c)) x) * v k x) := by
      intro x
      rw [interior_lap_phic]
      simp
      ring
    simp only [e]
    rw [integral_const_mul, abs_mul, abs_of_pos (inv_pos.mpr m0),
      interior_div_curl (interior_phic_smooth c) hv hs k]
    gcongr
    refine (Real.norm_eq_abs _).symm.le.trans
      (norm_integral_le_of_norm_le hF (Eventually.of_forall fun x => (le_trans ?_ (hle x))))
    rw [norm_neg, Real.norm_eq_abs, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      gcongr
      exact interior_pd_phic_le hc j x
    · rw [abs_mul]
      gcongr
      exact interior_pd_phic_le hc k x
  have h := le_of_tendsto hlim.abs hb
  calc interior_mass * |v k 0| ≤ interior_mass * (interior_mass⁻¹ * ∫ x, F x) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ m0.ne', one_mul]

lemma interior_pd_shift {f : E → ℝ} (a : E) (j : Fin 3) (x : E) :
    interior_pd j (fun z => f (a + z)) x = interior_pd j f (a + x) := by
  rw [interior_pd, interior_pd, fderiv_comp_add_left]

/-- The pointwise bound at any point. -/
lemma interior_newton {v : Fin 3 → E → ℝ} (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hs : ∀ k, HasCompactSupport (v k)) (k : Fin 3) (a : E) {F : E → ℝ} (hF : Integrable F)
    (hle : ∀ x, ‖x‖⁻¹ ^ 2 * ((∑ j, |interior_pd j (v k) (a + x) - interior_pd k (v j) (a + x)|)
      + |∑ j, interior_pd j (v j) (a + x)|) ≤ F x) : interior_mass * |v k a| ≤ ∫ x, F x := by
  have h := interior_newton_zero (v := fun k z => v k (a + z))
    (fun k => (hv k).comp (contDiff_const.add contDiff_id))
    (fun k => (hs k).comp_homeomorph (Homeomorph.addLeft a)) k hF
    (fun x => by simpa only [interior_pd_shift] using hle x)
  simpa using h

/-- The singular weight of the last step is integrable. -/
lemma interior_weight_integrable :
    IntegrableOn (fun x : E => ‖x‖ ^ (-(8 / 3) : ℝ)) (ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 8 / 3) (by simp) (by simp; norm_num)
    ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

/-- Young's inequality for the singular weight. -/
lemma interior_weight_young (x : E) (b : ℝ) :
    ‖x‖⁻¹ ^ 2 * |b| ≤ ‖x‖ ^ (-(8 / 3) : ℝ) + b ^ 4 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
    positivity
  have n0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set s := ‖x‖ ^ (-(2 / 3) : ℝ) with hs
  have s0 : 0 < s := by positivity
  have e1 : ‖x‖⁻¹ ^ 2 = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast (‖x‖ ^ (-(2 / 3) : ℝ)) 3, ← Real.rpow_mul n0.le, inv_pow,
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_neg n0.le]
    norm_num
  have e2 : ‖x‖ ^ (-(8 / 3) : ℝ) = s ^ 4 := by
    rw [hs, ← Real.rpow_natCast (‖x‖ ^ (-(2 / 3) : ℝ)) 4, ← Real.rpow_mul n0.le]
    norm_num
  have e3 : b ^ 4 = |b| ^ 4 := (Even.pow_abs (by decide) _).symm
  rw [e1, e2, e3]
  have b0 := abs_nonneg b
  rcases le_total s |b| with h | h
  · calc s ^ 3 * |b| ≤ |b| ^ 3 * |b| := by gcongr
      _ = |b| ^ 4 := by ring
      _ ≤ _ := by linarith [pow_pos s0 4]
  · calc s ^ 3 * |b| ≤ s ^ 3 * s := by gcongr
      _ = s ^ 4 := by ring
      _ ≤ _ := by linarith [pow_nonneg b0 4]

end NoSlip
