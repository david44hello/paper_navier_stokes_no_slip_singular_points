-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Calc

/-!
# The inequalities behind the energy estimates

The Sobolev inequality in three-space, two products of Hölder type without roots, and a
Gronwall argument with a bounded antiderivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The square sum of the partial derivatives. -/
def interior_gsq (f : E → ℝ) (x : E) : ℝ := ∑ i, interior_pd i f x ^ 2

lemma interior_gsq_nonneg (f : E → ℝ) (x : E) : 0 ≤ interior_gsq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma interior_gsq_continuous {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (interior_gsq f) :=
  continuous_finsetSum _ fun i _ => (interior_pd_smooth hf i).continuous.pow 2

lemma interior_gsq_support {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (interior_gsq f) := by
  refine hf.mono' fun x hx => ?_
  by_contra h
  apply hx
  have h1 : ∀ i, interior_pd i f x = 0 := fun i => by
    by_contra h2
    exact h (interior_pd_tsupport f i h2)
  simp [interior_gsq, h1]

lemma interior_sum_coord (v : E) : v = ∑ i, v i • ee i := by
  ext k
  simp [ee, Fin.sum_univ_three]
  fin_cases k <;> simp

lemma interior_norm_sq (v : E) : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma interior_norm_fderiv_le (f : E → ℝ) (x : E) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ interior_gsq f x := by
  have h0 := interior_gsq_nonneg f x
  have h : ‖fderiv ℝ f x‖ ≤ √(interior_gsq f x) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have h1 : fderiv ℝ f x v = ∑ i, v i * interior_pd i f x := by
      conv_lhs => rw [interior_sum_coord v]
      simp [interior_pd]
    rw [h1, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt h0, interior_norm_sq, mul_comm]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ‖fderiv ℝ f x‖ ^ 2 ≤ √(interior_gsq f x) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt h0

/-- The Sobolev inequality. -/
lemma interior_sobolev : ∃ S : ℝ, 0 < S ∧ ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∫ x, f x ^ 6 ≤ (S * ∫ x, interior_gsq f x) ^ 3 := by
  set c : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) (2 : ℝ≥0) with hc
  refine ⟨(c : ℝ) ^ 2 + 1, by positivity, fun f hf hs => ?_⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E) (p := 2) (p' := 6) hf1 hs
    (by norm_num) (by simp) (by simp; norm_num)
  rw [← hc] at h
  have m6 : MemLp f 6 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have cd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have m2 : MemLp (fderiv ℝ f) 2 volume :=
    cd.memLp_of_hasCompactSupport (hs.fderiv ℝ)
  have e6 : eLpNorm f ((6 : ℝ≥0) : ℝ≥0∞) volume = ENNReal.ofReal ((∫ x, f x ^ 6) ^ (6⁻¹ : ℝ)) := by
    have := m6.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    push_cast
    rw [this]
    congr 2
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Even.pow_abs (by decide) _
  have e2 : eLpNorm (fderiv ℝ f) ((2 : ℝ≥0) : ℝ≥0∞) volume
      = ENNReal.ofReal ((∫ x, ‖fderiv ℝ f x‖ ^ 2) ^ (2⁻¹ : ℝ)) := by
    have := m2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    push_cast
    rw [this]
    congr 2
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp
  rw [e6, e2, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have i6 : 0 ≤ ∫ x, f x ^ 6 := integral_nonneg fun x => by positivity
  have i2 : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun x => by positivity
  have h2 := pow_le_pow_left₀ (by positivity) h 6
  rw [← Real.rpow_natCast ((∫ x, f x ^ 6) ^ (6⁻¹ : ℝ)), ← Real.rpow_mul i6, mul_pow,
    ← Real.rpow_natCast ((∫ x, ‖fderiv ℝ f x‖ ^ 2) ^ (2⁻¹ : ℝ)), ← Real.rpow_mul i2] at h2
  norm_num at h2
  have h3 : ∫ x, ‖fderiv ℝ f x‖ ^ 2 ≤ ∫ x, interior_gsq f x := by
    refine integral_mono ?_ ?_ fun x => interior_norm_fderiv_le f x
    · exact Continuous.integrable_of_hasCompactSupport (f := fun x => ‖fderiv ℝ f x‖ ^ 2)
        (cd.norm.pow 2) ((hs.fderiv ℝ).comp_left (g := fun y => ‖y‖ ^ 2) (by simp))
    · exact (interior_gsq_continuous hf).integrable_of_hasCompactSupport (interior_gsq_support hs)
  calc ∫ x, f x ^ 6 ≤ (c : ℝ) ^ 6 * (∫ x, ‖fderiv ℝ f x‖ ^ 2) ^ 3 := h2
    _ = ((c : ℝ) ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2) ^ 3 := by ring
    _ ≤ _ := by
      gcongr
      linarith

/-- Integrability of continuous functions with compact support, in the form used below. -/
lemma interior_int {f : E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable f := hf.integrable_of_hasCompactSupport hs

lemma interior_amgm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ 2 ≤ x ^ 3 / 3 + 2 * y ^ 3 / 3 := by
  nlinarith [mul_nonneg (add_nonneg hx (add_nonneg hy hy)) (sq_nonneg (x - y))]

/-- Hölder with exponents `3` and `3/2`. -/
lemma interior_holder {f g : E → ℝ} (hf : Continuous f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hfa : ∫ x, f x ^ 6 ≤ a ^ 3) (hgb : ∫ x, g x ^ 6 ≤ b ^ 3) :
    ∫ x, f x ^ 2 * g x ^ 4 ≤ a * b ^ 2 := by
  have key : ∀ a' > a, ∫ x, f x ^ 2 * g x ^ 4 ≤ a' * b ^ 2 := by
    intro a' ha'
    have h0 : 0 < a' := ha.trans_lt ha'
    have hfa' : ∫ x, f x ^ 6 ≤ a' ^ 3 := hfa.trans (by gcongr)
    have i1 : Integrable fun x => f x ^ 6 :=
      interior_int (hf.pow 6) (hsf.comp_left (g := fun y => y ^ 6) (by simp))
    have i2 : Integrable fun x => g x ^ 6 :=
      interior_int (hg.pow 6) (hsg.comp_left (g := fun y => y ^ 6) (by simp))
    have i3 : Integrable fun x => f x ^ 2 * g x ^ 4 :=
      interior_int ((hf.pow 2).mul (hg.pow 4))
        ((hsf.comp_left (g := fun y => y ^ 2) (by simp)).mul_right)
    calc ∫ x, f x ^ 2 * g x ^ 4
        ≤ ∫ x, (b ^ 2 / (3 * a' ^ 2) * f x ^ 6 + 2 * a' / (3 * b) * g x ^ 6) := by
          refine integral_mono i3 ((i1.const_mul _).add (i2.const_mul _)) fun x => ?_
          have h := interior_amgm (x := f x ^ 2 / a') (y := g x ^ 2 / b) (by positivity)
            (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ a' * b ^ 2 by positivity)
          calc f x ^ 2 * g x ^ 4 = a' * b ^ 2 * (f x ^ 2 / a' * (g x ^ 2 / b) ^ 2) := by
                field_simp
            _ ≤ _ := h2
            _ = _ := by field_simp
      _ = b ^ 2 / (3 * a' ^ 2) * (∫ x, f x ^ 6) + 2 * a' / (3 * b) * ∫ x, g x ^ 6 := by
          rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ b ^ 2 / (3 * a' ^ 2) * a' ^ 3 + 2 * a' / (3 * b) * b ^ 3 := by gcongr
      _ = a' * b ^ 2 := by field_simp; ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (a + ε / b ^ 2) (by have : 0 < ε / b ^ 2 := by positivity
                                    linarith)
  calc _ ≤ _ := h
    _ = _ := by field_simp

/-- A product with a function bounded in `L⁶` is controlled by a small part of the gradient. -/
lemma interior_absorb {S : ℝ} (hS : 0 < S) (hSob : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → ∫ x, f x ^ 6 ≤ (S * ∫ x, interior_gsq f x) ^ 3)
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hgb : ∫ x, g x ^ 6 ≤ b ^ 3) :
    ∫ x, f x ^ 2 * g x ^ 2 ≤ ε * S * (∫ x, interior_gsq f x) + b ^ 2 / (4 * ε) * ∫ x, f x ^ 2 := by
  have h1 := interior_holder hf.continuous hsf hg hsg
    (mul_nonneg hS.le (integral_nonneg fun x => interior_gsq_nonneg f x)) hb (hSob f hf hsf) hgb
  have hsq : HasCompactSupport fun x => f x ^ 2 := hsf.comp_left (g := fun y => y ^ 2) (by simp)
  have i1 : Integrable fun x => f x ^ 2 := interior_int (hf.continuous.pow 2) hsq
  have i2 : Integrable fun x => f x ^ 2 * g x ^ 4 :=
    interior_int ((hf.continuous.pow 2).mul (hg.pow 4)) hsq.mul_right
  have i3 : Integrable fun x => f x ^ 2 * g x ^ 2 :=
    interior_int ((hf.continuous.pow 2).mul (hg.pow 2)) hsq.mul_right
  calc ∫ x, f x ^ 2 * g x ^ 2
      ≤ ∫ x, (b ^ 2 / (4 * ε) * f x ^ 2 + ε / b ^ 2 * (f x ^ 2 * g x ^ 4)) := by
        refine integral_mono i3 ((i1.const_mul _).add (i2.const_mul _)) fun x => ?_
        have h : g x ^ 2 ≤ b ^ 2 / (4 * ε) + ε / b ^ 2 * g x ^ 4 := by
          have h3 : b ^ 2 / (4 * ε) + ε / b ^ 2 * g x ^ 4 - g x ^ 2
              = (b ^ 2 - 2 * ε * g x ^ 2) ^ 2 / (4 * ε * b ^ 2) := by field_simp; ring
          have h4 : 0 ≤ (b ^ 2 - 2 * ε * g x ^ 2) ^ 2 / (4 * ε * b ^ 2) := by positivity
          linarith
        calc f x ^ 2 * g x ^ 2 ≤ f x ^ 2 * (b ^ 2 / (4 * ε) + ε / b ^ 2 * g x ^ 4) := by gcongr
          _ = _ := by ring
    _ = b ^ 2 / (4 * ε) * (∫ x, f x ^ 2) + ε / b ^ 2 * ∫ x, f x ^ 2 * g x ^ 4 := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ b ^ 2 / (4 * ε) * (∫ x, f x ^ 2) + ε / b ^ 2 * (S * (∫ x, interior_gsq f x) * b ^ 2) := by
        gcongr
    _ = _ := by field_simp; ring

/-- A product of two squares, by the gradient of the first and the powers of the second. -/
lemma interior_cross {S : ℝ} (hS : 0 < S) (hSob : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → ∫ x, f x ^ 6 ≤ (S * ∫ x, interior_gsq f x) ^ 3)
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g) :
    ∫ x, f x ^ 2 * g x ^ 2
      ≤ S * (∫ x, interior_gsq f x) * (1 + (∫ x, g x ^ 2) + ∫ x, g x ^ 4) := by
  have i1 : Integrable fun x => f x ^ 6 :=
    interior_int (hf.continuous.pow 6) (hsf.comp_left (g := fun y => y ^ 6) (by simp))
  have i2 : Integrable fun x => g x ^ 2 :=
    interior_int (hg.pow 2) (hsg.comp_left (g := fun y => y ^ 2) (by simp))
  have i4 : Integrable fun x => g x ^ 4 :=
    interior_int (hg.pow 4) (hsg.comp_left (g := fun y => y ^ 4) (by simp))
  have i3 : Integrable fun x => f x ^ 2 * g x ^ 2 :=
    interior_int ((hf.continuous.pow 2).mul (hg.pow 2))
      ((hsf.comp_left (g := fun y => y ^ 2) (by simp)).mul_right)
  have p2 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => by positivity
  have p4 : 0 ≤ ∫ x, g x ^ 4 := integral_nonneg fun x => by positivity
  have key : ∀ a > S * ∫ x, interior_gsq f x,
      ∫ x, f x ^ 2 * g x ^ 2 ≤ a * (1 + (∫ x, g x ^ 2) + ∫ x, g x ^ 4) := by
    intro a ha
    have h0 : 0 ≤ S * ∫ x, interior_gsq f x :=
      mul_nonneg hS.le (integral_nonneg fun x => interior_gsq_nonneg f x)
    have ha0 : 0 < a := h0.trans_lt ha
    have h6 : ∫ x, f x ^ 6 ≤ a ^ 3 := (hSob f hf hsf).trans (by gcongr)
    calc ∫ x, f x ^ 2 * g x ^ 2
        ≤ ∫ x, (1 / (3 * a ^ 2) * f x ^ 6 + (a / 3 * g x ^ 2 + a / 3 * g x ^ 4)) := by
          refine integral_mono i3 ((i1.const_mul _).add ((i2.const_mul _).add (i4.const_mul _)))
            fun x => ?_
          have h := interior_amgm (x := f x ^ 2 / a) (y := |g x|) (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h ha0.le
          have h3 : 2 * |g x| ^ 3 ≤ g x ^ 2 + g x ^ 4 := by
            have e2 : g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
            have e4 : g x ^ 4 = |g x| ^ 4 := (Even.pow_abs (by decide) _).symm
            rw [e2, e4]
            nlinarith [mul_nonneg (sq_nonneg |g x|) (sq_nonneg (1 - |g x|))]
          calc f x ^ 2 * g x ^ 2 = a * (f x ^ 2 / a * |g x| ^ 2) := by
                rw [sq_abs]; field_simp
            _ ≤ _ := h2
            _ = 1 / (3 * a ^ 2) * f x ^ 6 + a / 3 * (2 * |g x| ^ 3) := by field_simp
            _ ≤ 1 / (3 * a ^ 2) * f x ^ 6 + a / 3 * (g x ^ 2 + g x ^ 4) := by gcongr
            _ = _ := by ring
      _ = 1 / (3 * a ^ 2) * (∫ x, f x ^ 6) + (a / 3 * (∫ x, g x ^ 2) + a / 3 * ∫ x, g x ^ 4) := by
          have e1 := integral_add (i1.const_mul (1 / (3 * a ^ 2)))
            ((i2.const_mul (a / 3)).add (i4.const_mul (a / 3)))
          have e2 := integral_add (i2.const_mul (a / 3)) (i4.const_mul (a / 3))
          simp only [Pi.add_apply, integral_const_mul] at e1 e2
          rw [e1, e2]
      _ ≤ 1 / (3 * a ^ 2) * a ^ 3 + (a / 3 * (∫ x, g x ^ 2) + a / 3 * ∫ x, g x ^ 4) := by gcongr
      _ = a / 3 * (1 + (∫ x, g x ^ 2) + ∫ x, g x ^ 4) := by field_simp; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  set M := 1 + (∫ x, g x ^ 2) + ∫ x, g x ^ 4 with hM
  have hM0 : 0 < M := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (S * (∫ x, interior_gsq f x) + ε / M)
    (by have : 0 < ε / M := by positivity
        linarith)
  calc _ ≤ _ := h
    _ = _ := by field_simp

/-- A Gronwall estimate for a rate with a bounded antiderivative. -/
lemma interior_gronwall {Y K Y' K' : ℝ → ℝ} {a B : ℝ}
    (hY : ∀ t ∈ Ico a 1, HasDerivAt Y (Y' t) t) (hK : ∀ t ∈ Ico a 1, HasDerivAt K (K' t) t)
    (h : ∀ t ∈ Ico a 1, Y' t ≤ K' t * (Y t + 1)) (hB : ∀ t ∈ Ico a 1, |K t| ≤ B)
    (h0 : 0 ≤ Y a) : ∀ t ∈ Ico a 1, Y t + 1 ≤ (Y a + 1) * Real.exp (2 * B) := by
  intro t ht
  have ha : a ∈ Ico a 1 := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hd : ∀ s ∈ Ico a 1, HasDerivAt (fun s => (Y s + 1) * Real.exp (-K s))
      (Y' s * Real.exp (-K s) + (Y s + 1) * (Real.exp (-K s) * -K' s)) s := fun s hs =>
    ((hY s hs).add_const 1).mul (hK s hs).neg.exp
  have hanti : AntitoneOn (fun s => (Y s + 1) * Real.exp (-K s)) (Ico a 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico a 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    nlinarith [mul_le_mul_of_nonneg_right (h s hs') (Real.exp_pos (-K s)).le]
  have h1 := hanti ha ht ht.1
  have e1 : Real.exp (-K t) * Real.exp (K t) = 1 := by rw [← Real.exp_add]; simp
  calc Y t + 1 = (Y t + 1) * Real.exp (-K t) * Real.exp (K t) := by rw [mul_assoc, e1, mul_one]
    _ ≤ (Y a + 1) * Real.exp (-K a) * Real.exp (K t) := by
        apply mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (Y a + 1) * Real.exp (-K a + K t) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (Y a + 1) * Real.exp (2 * B) := by
        have b1 := abs_le.mp (hB t ht)
        have b2 := abs_le.mp (hB a ha)
        gcongr
        linarith

end NoSlip
