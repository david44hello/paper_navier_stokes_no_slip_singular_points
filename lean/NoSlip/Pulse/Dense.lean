-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Extension from smooth fields to all of `L^(3/2)` of a ball

Smooth fields with compact support in a ball are dense in the classes that vanish off the
ball, and a linear map on them that is bounded in the norm of the field extends.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The restriction of classes to the set `B`. -/
def pulse_res {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : Set E) : Lp F p (volume : Measure E) →L[ℝ] Lp F p ((volume : Measure E).restrict B) :=
  LpToLpRestrictCLM E F ℝ volume p B

theorem pulse_res_eq_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {B : Set E} (hB : MeasurableSet B) (f : Lp F p (volume : Measure E)) :
    pulse_res p B f = 0 ↔ ∀ᵐ x ∂(volume : Measure E), x ∈ B → f x = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero, ← ae_restrict_iff' hB]
  have h := LpToLpRestrictCLM_coeFn (𝕜 := ℝ) (μ := (volume : Measure E)) B f
  constructor <;> intro h'
  · filter_upwards [h, h'] with x h1 h2
    rw [← h1]; exact h2
  · filter_upwards [h, h'] with x h1 h2
    exact h1.trans h2

theorem pulse_res_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {B : Set E} (hB : MeasurableSet B) (f g : Lp F p (volume : Measure E)) :
    pulse_res p B f = pulse_res p B g ↔ ∀ᵐ x ∂(volume : Measure E), x ∈ B → f x = g x := by
  rw [← sub_eq_zero, ← map_sub, pulse_res_eq_zero hB]
  constructor <;> intro h
  · filter_upwards [h, Lp.coeFn_sub f g] with x h1 h2 hx
    have := h1 hx
    rwa [h2, Pi.sub_apply, sub_eq_zero] at this
  · filter_upwards [h, Lp.coeFn_sub f g] with x h1 h2 hx
    rw [h2, Pi.sub_apply, h1 hx, sub_self]

theorem pulse_vanishes_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {B : Set E} (hB : MeasurableSet B) (f : Lp F p (volume : Measure E)) :
    VanishesOff B f ↔ pulse_res p Bᶜ f = 0 := by
  rw [pulse_res_eq_zero hB.compl]; rfl

/-- The smooth fields with compact support in the ball of radius `R` about `y`. -/
def pulse_F (y : E) (R : ℝ) : Submodule ℝ (E → E) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball y R}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    (tsupport_add _ _).trans (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' := fun c φ h => ⟨contDiff_const.smul h.1, h.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => c) φ).trans h.2.2⟩

theorem pulse_F_mem {y : E} {R : ℝ} {φ : E → E} : φ ∈ pulse_F y R ↔
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball y R := Iff.rfl

theorem pulse_F_memLp {y : E} {R : ℝ} {φ : E → E} (h : φ ∈ pulse_F y R) (p : ℝ≥0∞) :
    MemLp φ p (volume : Measure E) := h.1.continuous.memLp_of_hasCompactSupport h.2.1

/-- The class of a smooth field in the ball. -/
def pulse_toLp (y : E) (R : ℝ) : pulse_F y R →ₗ[ℝ] L32 where
  toFun φ := (pulse_F_memLp φ.2 (3 / 2)).toLp φ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Smooth cutoffs that converge pointwise to the indicator of the ball. -/
theorem pulse_exists_cutoffs (y : E) {R : ℝ} (hR : 0 < R) : ∃ ψ : ℕ → E → ℝ,
    (∀ n, ContDiff ℝ ∞ (ψ n)) ∧ (∀ n, tsupport (ψ n) ⊆ ball y R) ∧
    (∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1) ∧ ∀ x ∈ ball y R, Tendsto (fun n => ψ n x) atTop (𝓝 1) := by
  have h1 : ∀ n : ℕ, (0 : ℝ) < R * (1 - 1 / (n + 2)) := by
    intro n
    have : (1 : ℝ) / (n + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact mul_pos hR (by linarith)
  have h2 : ∀ n : ℕ, R * (1 - 1 / ((n : ℝ) + 2)) < R * (1 - 1 / (n + 3)) := by
    intro n
    have : (1 : ℝ) / (n + 3) < 1 / (n + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) hR
  have h3 : ∀ n : ℕ, R * (1 - 1 / ((n : ℝ) + 3)) < R := by
    intro n
    have : (0 : ℝ) < 1 / (n + 3) := by positivity
    nlinarith
  let b : ∀ n : ℕ, ContDiffBump y := fun n => ⟨_, _, h1 n, h2 n⟩
  refine ⟨fun n => b n, fun n => (b n).contDiff, fun n => ?_, fun n x => ⟨(b n).nonneg, (b n).le_one⟩,
    fun x hx => ?_⟩
  · rw [(b n).tsupport_eq]
    exact closedBall_subset_ball (h3 n)
  · refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ => R * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (R * (1 - 0))) := by
      refine (tendsto_const_nhds.sub ?_).const_mul R
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    rw [sub_zero, mul_one] at ht
    filter_upwards [ht.eventually (lt_mem_nhds (mem_ball.1 hx))] with n hn
    exact ((b n).one_of_mem_closedBall hn.le).symm

/-- Multiplication by a function with values in `[0,1]` preserves integrability. -/
theorem pulse_cut_memLp {ψ : E → ℝ} (hψ : Continuous ψ) (h01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) {g : E → E}
    (hg : MemLp g (3 / 2) (volume : Measure E)) :
    MemLp (fun x => ψ x • g x) (3 / 2) (volume : Measure E) := by
  refine hg.mono (hψ.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h01 x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2

theorem pulse_eLpNorm_eq {g : E → E} (hg : AEStronglyMeasurable g (volume : Measure E)) :
    eLpNorm g (3 / 2) volume = (∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have h0 : (3 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have h1 : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 h1 hg]
  norm_num

/-- The truncated fields converge. -/
theorem pulse_cut_limit {y : E} {R : ℝ} {ψ : ℕ → E → ℝ} (hψ1 : ∀ n, Continuous (ψ n))
    (hψ3 : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ 1)
    (hψ4 : ∀ x ∈ ball y R, Tendsto (fun n => ψ n x) atTop (𝓝 1)) {f : L32}
    (hf : VanishesOff (ball y R) f) :
    Tendsto (fun n => (pulse_cut_memLp (hψ1 n) (hψ3 n) (Lp.memLp f)).toLp _) atTop (𝓝 f) := by
  have hfm := (Lp.memLp f).aestronglyMeasurable
  have hm : ∀ n, AEStronglyMeasurable (fun x => ψ n x • f x - f x) (volume : Measure E) :=
    fun n => ((hψ1 n).aestronglyMeasurable.smul hfm).sub hfm
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have h1 : ∀ n, eLpNorm (⇑((pulse_cut_memLp (hψ1 n) (hψ3 n) (Lp.memLp f)).toLp _) - ⇑f)
      (3 / 2) volume = (∫⁻ x, ‖ψ n x • f x - f x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    intro n
    rw [← pulse_eLpNorm_eq (hm n)]
    exact eLpNorm_congr_ae
      ((pulse_cut_memLp (hψ1 n) (hψ3 n) (Lp.memLp f)).coeFn_toLp.sub EventuallyEq.rfl)
  simp only [h1]
  have h2 : Tendsto (fun n => ∫⁻ x, ‖ψ n x • f x - f x‖ₑ ^ (3 / 2 : ℝ)) atTop
      (𝓝 (∫⁻ _ : E, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ (3 / 2 : ℝ))
      (fun n => (hm n).eNorm.pow_const _) (fun n => Eventually.of_forall fun x => ?_) ?_ ?_
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [eNorm_le_iff_norm_le, show ψ n x • f x - f x = (ψ n x - 1) • f x by module, norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hψ3 n x).1, (hψ3 n x).2]
    · have h0 : (3 / 2 : ℝ≥0∞) ≠ 0 := by simp
      have h1 : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
      have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top h0 h1 (Lp.memLp f).eLpNorm_lt_top
      norm_num at this
      exact this.ne
    · filter_upwards [hf] with x hx
      by_cases hxB : x ∈ ball y R
      · have h3 : Tendsto (fun n => ‖ψ n x • f x - f x‖ₑ ^ (3 / 2 : ℝ)) atTop
            (𝓝 (‖(1 : ℝ) • f x - f x‖ₑ ^ (3 / 2 : ℝ))) :=
          ((((hψ4 x hxB).smul_const (f x)).sub_const (f x)).eNorm).ennrpow_const _
        simpa using h3
      · simp [hx hxB]
  simp only [lintegral_zero] at h2
  have h3 := h2.ennrpow_const (2 / 3 : ℝ)
  simpa using h3

theorem pulse_cut_norm {ψ : E → ℝ} (h01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (f g a b : L32) {g' : E → E}
    (hg : ⇑g =ᵐ[volume] g') (ha : ⇑a =ᵐ[volume] fun x => ψ x • f x)
    (hb : ⇑b =ᵐ[volume] fun x => ψ x • g' x) : ‖a - b‖ ≤ ‖f - g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_sub f g, hg, ha, hb] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (h01 x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2

theorem pulse_toLp_coe (y : E) (R : ℝ) (φ : pulse_F y R) : ⇑(pulse_toLp y R φ) =ᵐ[volume] φ.1 :=
  (pulse_F_memLp φ.2 (3 / 2)).coeFn_toLp

theorem pulse_smooth_approx (f : L32) {ε : ℝ} (hε : 0 < ε) : ∃ (g : L32) (g' : E → E),
    ⇑g =ᵐ[volume] g' ∧ HasCompactSupport g' ∧ ContDiff ℝ ∞ g' ∧ ‖f - g‖ < ε := by
  have hp : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨g', h1, h2, h3⟩ := (Lp.memLp f).exist_eLpNorm_sub_le hp Fact.out (half_pos hε)
  have hm : MemLp g' (3 / 2) (volume : Measure E) := h2.continuous.memLp_of_hasCompactSupport h1
  refine ⟨hm.toLp g', g', hm.coeFn_toLp, h1, h2, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (le_trans (le_of_eq ?_) h3)
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f (hm.toLp g'), hm.coeFn_toLp] with x h4 h5
  rw [h4, Pi.sub_apply, h5, Pi.sub_apply]

theorem pulse_cut_mem {y : E} {R : ℝ} {ψ : E → ℝ} (hψ1 : ContDiff ℝ ∞ ψ)
    (hψ2 : tsupport ψ ⊆ ball y R) {g : E → E} (h1 : HasCompactSupport g) (h2 : ContDiff ℝ ∞ g) :
    (fun x => ψ x • g x) ∈ pulse_F y R := by
  rw [pulse_F_mem]
  refine ⟨hψ1.smul h2, ?_, (tsupport_smul_subset_left ψ g).trans hψ2⟩
  exact h1.smul_left (f := ψ)

/-- A truncated field is a limit of smooth fields in the ball. -/
theorem pulse_cut_closure {y : E} {R : ℝ} {ψ : E → ℝ} (hψ1 : ContDiff ℝ ∞ ψ)
    (hψ2 : tsupport ψ ⊆ ball y R) (h01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (f a : L32)
    (ha : ⇑a =ᵐ[volume] fun x => ψ x • f x) : a ∈ closure (range (pulse_toLp y R)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, g', hg1, hg2, hg3, hg⟩ := pulse_smooth_approx f hε
  have h := pulse_toLp_coe y R ⟨_, pulse_cut_mem hψ1 hψ2 hg2 hg3⟩
  have h' := pulse_cut_norm h01 f g a _ hg1 ha h
  rw [← dist_eq_norm] at h'
  exact ⟨_, mem_range_self _, h'.trans_lt hg⟩

/-- Density of the smooth fields. -/
theorem pulse_dense {y : E} {R : ℝ} (hR : 0 < R) {f : L32} (hf : VanishesOff (ball y R) f) :
    f ∈ closure (range (pulse_toLp y R)) := by
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4⟩ := pulse_exists_cutoffs y hR
  exact isClosed_closure.mem_of_tendsto
    (pulse_cut_limit (fun n => (hψ1 n).continuous) hψ3 hψ4 hf)
    (Eventually.of_forall fun n => pulse_cut_closure (hψ1 n) (hψ2 n) (hψ3 n) f _
      (pulse_cut_memLp (hψ1 n).continuous (hψ3 n) (Lp.memLp f)).coeFn_toLp)

/-- A closed property that holds for smooth fields in the ball holds for all classes that
vanish off the ball. -/
theorem pulse_induction {y : E} {R : ℝ} (hR : 0 < R) {P : L32 → Prop} (hP : IsClosed {f | P f})
    (h : ∀ φ, P (pulse_toLp y R φ)) {f : L32} (hf : VanishesOff (ball y R) f) : P f :=
  closure_minimal (range_subset_iff.2 h) hP (pulse_dense hR hf)

/-- Extension of a bounded linear map on the smooth fields to a bounded linear map on all
classes, by way of the restriction to the ball. -/
theorem pulse_extend {y : E} {R : ℝ} (hR : 0 < R) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (T : pulse_F y R →ₗ[ℝ] X) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ φ, ‖T φ‖ ≤ M * ‖pulse_toLp y R φ‖) :
    ∃ V : L32 →L[ℝ] X, (∀ φ, V (pulse_toLp y R φ) = T φ) ∧ ‖V‖ ≤ M := by
  set B := ball y R
  have hB : MeasurableSet B := measurableSet_ball
  let e : pulse_F y R →ₗ[ℝ] Lp E (3 / 2) ((volume : Measure E).restrict B) :=
    (pulse_res (3 / 2) B).toLinearMap ∘ₗ pulse_toLp y R
  have hnorm : ∀ φ, ‖e φ‖ = ‖pulse_toLp y R φ‖ := by
    intro φ
    have h1 := pulse_toLp_coe y R φ
    have h2 : ⇑(e φ) =ᵐ[volume.restrict B] pulse_toLp y R φ :=
      LpToLpRestrictCLM_coeFn (𝕜 := ℝ) B _
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h2, eLpNorm_congr_ae h1,
      eLpNorm_congr_ae (ae_restrict_of_ae h1),
      eLpNorm_restrict_eq_of_support_subset φ.2.1.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.2.2.2)]
  have hrange : ∀ g : Lp E (3 / 2) ((volume : Measure E).restrict B), ∃ f : L32,
      VanishesOff B f ∧ pulse_res (3 / 2) B f = g := by
    intro g
    have h1 : MemLp (B.indicator g) (3 / 2) (volume : Measure E) :=
      (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 (Lp.memLp g)
    refine ⟨h1.toLp _, ?_, ?_⟩
    · filter_upwards [h1.coeFn_toLp] with x hx hxB
      rw [hx, indicator_of_notMem hxB]
    · refine Lp.ext ?_
      refine (LpToLpRestrictCLM_coeFn (𝕜 := ℝ) B _).trans ?_
      have h2 : ⇑(h1.toLp (B.indicator g)) =ᵐ[volume.restrict B] B.indicator g :=
        ae_restrict_of_ae h1.coeFn_toLp
      exact h2.trans (indicator_ae_eq_restrict hB.nullMeasurableSet)
  have hdense : DenseRange e := by
    intro g
    obtain ⟨f, hf, rfl⟩ := hrange g
    have h1 := image_closure_subset_closure_image (pulse_res (F := E) (3 / 2) B).continuous
      (mem_image_of_mem _ (pulse_dense hR hf))
    rwa [← range_comp] at h1
  have hbound : ∀ φ, ‖T φ‖ ≤ M * ‖e φ‖ := fun φ => by rw [hnorm]; exact hT φ
  refine ⟨T.extendOfNorm e ∘L pulse_res (3 / 2) B, fun φ => ?_, ?_⟩
  · exact LinearMap.extendOfNorm_eq hdense ⟨M, hbound⟩ φ
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := LinearMap.opNorm_extendOfNorm_le hdense hM hbound
    have h2 : ‖pulse_res (F := E) (3 / 2) B‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
      rw [one_mul]
      exact norm_Lp_toLp_restrict_le B f
    calc _ ≤ M * 1 := by gcongr
      _ = M := mul_one M

end NoSlip
