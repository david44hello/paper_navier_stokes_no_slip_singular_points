-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Poincare.Ball
public import NoSlip.Poincare.Push

/-!
# The Poincaré inequality on a smooth bounded domain

For functions with mean zero that are smooth on the closed domain, with the exponent `3/2`. The
domain is pushed into a compact subset, which finitely many balls cover, and the connectedness of
the domain carries the estimate of the distance to one common constant from ball to ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The power `3/2` of a sum, with the constant two. -/
theorem poincare_main_split (a b c : ℝ) :
    ‖a - c‖ₑ ^ (3 / 2 : ℝ) ≤ 2 * (‖a - b‖ₑ ^ (3 / 2 : ℝ) + ‖b - c‖ₑ ^ (3 / 2 : ℝ)) := by
  have htri : ‖a - c‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ := by
    have hsum : a - c = (a - b) + (b - c) := by ring
    rw [hsum]
    exact eNorm_add_le _ _
  have htwo : (2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) ≤ 2 := by
    calc (2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) ≤ 2 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := ENNReal.rpow_one 2
  calc ‖a - c‖ₑ ^ (3 / 2 : ℝ) ≤ (‖a - b‖ₑ + ‖b - c‖ₑ) ^ (3 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow htri (by norm_num)
    _ ≤ 2 ^ ((3 / 2 : ℝ) - 1) * (‖a - b‖ₑ ^ (3 / 2 : ℝ) + ‖b - c‖ₑ ^ (3 / 2 : ℝ)) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
    _ ≤ _ := by gcongr

/-- The distance to a constant, to the power `3/2`, is measurable where the function is
continuous. -/
theorem poincare_main_aemeasurable {q : E → ℝ} {S : Set E} (hS : MeasurableSet S)
    (hq : ContinuousOn q S) (c : ℝ) :
    AEMeasurable (fun y => ‖q y - c‖ₑ ^ (3 / 2 : ℝ)) (volume.restrict S) :=
  ((hq.aemeasurable hS).sub_const c).eNorm.pow_const _

/-- Transfer of a bound from a small part of a ball to the whole ball. -/
theorem poincare_main_transfer (x : E) {r : ℝ} (hr : 0 < r) {D : Set E} (hD : MeasurableSet D)
    (hDB : D ⊆ ball x r) (hD0 : volume D ≠ 0) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : E → ℝ,
    ContDiffOn ℝ 1 q (ball x r) → ∀ c : ℝ,
    ∫⁻ y in ball x r, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
      ≤ C * ((∫⁻ y in ball x r, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ))
        + ∫⁻ y in D, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := poincare_ball x hr
  have hBtop : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hDtop : volume D ≠ ⊤ := measure_ne_top_of_subset hDB hBtop
  refine ⟨(volume D)⁻¹ * (2 * (C + volume (ball x r))), ?_, fun q hq c => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hD0)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hBtop⟩))
  set grd := ∫⁻ y in ball x r, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ)
  set part := ∫⁻ y in D, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
  have hpoint : ∀ y, volume D * ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
      ≤ 2 * ((∫⁻ z in ball x r, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ)) + part) := by
    intro y
    calc volume D * ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
        = ∫⁻ _ in D, ‖q y - c‖ₑ ^ (3 / 2 : ℝ) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in D, 2 * (‖q y - q z‖ₑ ^ (3 / 2 : ℝ) + ‖q z - c‖ₑ ^ (3 / 2 : ℝ)) :=
          lintegral_mono fun z => poincare_main_split _ _ _
      _ = 2 * ((∫⁻ z in D, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ)) + part) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right' _
            (poincare_main_aemeasurable hD (hq.continuousOn.mono hDB) c)]
      _ ≤ _ := by
          gcongr
  have hall : volume D * ∫⁻ y in ball x r, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
      ≤ 2 * (C + volume (ball x r)) * (grd + part) := by
    calc volume D * ∫⁻ y in ball x r, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
        = ∫⁻ y in ball x r, volume D * ‖q y - c‖ₑ ^ (3 / 2 : ℝ) :=
          (lintegral_const_mul' _ _ hDtop).symm
      _ ≤ ∫⁻ y in ball x r, 2 * ((∫⁻ z in ball x r, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ)) + part) :=
          lintegral_mono hpoint
      _ = 2 * ((∫⁻ y in ball x r, ∫⁻ z in ball x r, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ))
            + part * volume (ball x r)) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
            setLIntegral_const]
      _ ≤ 2 * (C * grd + part * volume (ball x r)) := by
          gcongr
          exact hC q hq
      _ ≤ 2 * ((C + volume (ball x r)) * grd + (C + volume (ball x r)) * part) := by
          rw [mul_comm part]
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := by ring
  calc ∫⁻ y in ball x r, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
      = (volume D)⁻¹ * (volume D * ∫⁻ y in ball x r, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul]
    _ ≤ (volume D)⁻¹ * (2 * (C + volume (ball x r)) * (grd + part)) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

/-- A set is controlled by a reference set: the distance to any constant on the first set is
bounded by the gradient on the domain and by the distance to that constant on the second. -/
def poincare_main_Controlled (Ω B S : Set E) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : E → ℝ, ContDiffOn ℝ 1 q Ω → ∀ c : ℝ,
    ∫⁻ y in S, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
      ≤ C * ((∫⁻ y in Ω, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ)) + ∫⁻ y in B, ‖q y - c‖ₑ ^ (3 / 2 : ℝ))

/-- A subset of a controlled set is controlled. -/
theorem poincare_main_controlled_mono {Ω B S T : Set E} (hST : S ⊆ T)
    (hT : poincare_main_Controlled Ω B T) : poincare_main_Controlled Ω B S := by
  obtain ⟨C, hCtop, hC⟩ := hT
  exact ⟨C, hCtop, fun q hq c => (lintegral_mono_set hST).trans (hC q hq c)⟩

/-- A ball in the domain is controlled when a part of positive volume is controlled. -/
theorem poincare_main_controlled_ball {Ω B D : Set E} {x : E} {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ Ω) (hD : MeasurableSet D) (hDB : D ⊆ ball x r) (hD0 : volume D ≠ 0)
    (hcon : poincare_main_Controlled Ω B D) : poincare_main_Controlled Ω B (ball x r) := by
  obtain ⟨C, hCtop, hC⟩ := hcon
  obtain ⟨C', hCtop', hC'⟩ := poincare_main_transfer x hr hD hDB hD0
  refine ⟨C' * (1 + C), ENNReal.mul_ne_top hCtop' (ENNReal.add_ne_top.2 ⟨by norm_num, hCtop⟩),
    fun q hq c => (hC' q (hq.mono hball) c).trans ?_⟩
  set grd := ∫⁻ y in Ω, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ)
  set part := ∫⁻ y in B, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
  calc C' * ((∫⁻ y in ball x r, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ))
        + ∫⁻ y in D, ‖q y - c‖ₑ ^ (3 / 2 : ℝ))
      ≤ C' * ((grd + part) + C * (grd + part)) := by
        gcongr
        · exact (lintegral_mono_set hball).trans le_self_add
        · exact hC q hq c
    _ = _ := by ring

/-- In a connected open set every point has a controlled ball around it. -/
theorem poincare_main_chain {Ω : Set E} (hopen : IsOpen Ω) (hconn : IsPreconnected Ω)
    {x₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball₀ : ball x₀ r₀ ⊆ Ω) :
    ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ poincare_main_Controlled Ω (ball x₀ r₀) (ball x r) := by
  set good : Set E := {x | ∃ r > 0, ball x r ⊆ Ω ∧
    poincare_main_Controlled Ω (ball x₀ r₀) (ball x r)} with hgood
  have hgoodopen : IsOpen good := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, hsub, hcon⟩ := hx
    refine ⟨r, hr, fun y hy => ?_⟩
    have hyx : dist y x < r := hy
    have hsmall : ball y (r - dist y x) ⊆ ball x r := ball_subset_ball' (by linarith)
    exact ⟨r - dist y x, by linarith, hsmall.trans hsub,
      poincare_main_controlled_mono hsmall hcon⟩
  have hbase : x₀ ∈ good := by
    refine ⟨r₀, hr₀, hball₀, 1, by norm_num, fun q _ c => ?_⟩
    rw [one_mul]
    exact le_add_self
  refine hconn.subset_of_closure_inter_subset hgoodopen
    ⟨x₀, hball₀ (mem_ball_self hr₀), hbase⟩ ?_
  rintro x ⟨hxcl, hxΩ⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hopen x hxΩ
  obtain ⟨y, hyball, r', hr', -, hcon⟩ :=
    mem_closure_iff_nhds.1 hxcl (ball x r) (ball_mem_nhds x hr)
  refine ⟨r, hr, hsub, ?_⟩
  have hDopen : IsOpen (ball x r ∩ ball y r') := isOpen_ball.inter isOpen_ball
  exact poincare_main_controlled_ball hr hsub hDopen.measurableSet inter_subset_left
    (hDopen.measure_pos volume ⟨y, hyball, mem_ball_self hr'⟩).ne'
    (poincare_main_controlled_mono inter_subset_right hcon)

/-- A compact subset is controlled when each of its points has a controlled ball. -/
theorem poincare_main_compact {Ω B K : Set E} (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ r > 0, poincare_main_Controlled Ω B (ball x r)) :
    poincare_main_Controlled Ω B K := by
  refine hK.induction_on (p := poincare_main_Controlled Ω B) ?_ ?_ ?_ ?_
  · exact ⟨0, by norm_num, fun q _ c => by simp⟩
  · exact fun S T hST hT => poincare_main_controlled_mono hST hT
  · rintro S T ⟨C, hCtop, hC⟩ ⟨C', hCtop', hC'⟩
    refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hCtop, hCtop'⟩, fun q hq c => ?_⟩
    rw [add_mul]
    exact (lintegral_union_le _ _ _).trans (add_le_add (hC q hq c) (hC' q hq c))
  · intro x hx
    obtain ⟨r, hr, hcon⟩ := hloc x hx
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), hcon⟩

/-- The whole domain is controlled by a ball in it. -/
theorem poincare_main_domain {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω)
    {x₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball₀ : ball x₀ r₀ ⊆ Ω) :
    poincare_main_Controlled Ω (ball x₀ r₀) Ω := by
  classical
  obtain ⟨Φ, K, C, hKcomp, hKsub, hmaps, hΦ, hpush, hpath⟩ := poincare_push hΩ
  have hKcon : poincare_main_Controlled Ω (ball x₀ r₀) K :=
    poincare_main_compact hKcomp fun x hx => by
      obtain ⟨r, hr, -, hcon⟩ := poincare_main_chain hΩ.isOpen hΩ.isConnected.isPreconnected
        hr₀ hball₀ x (hKsub hx)
      exact ⟨r, hr, hcon⟩
  obtain ⟨C', hCtop', hC'⟩ := hKcon
  refine ⟨2 * (C + C * C'), ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2
    ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hCtop'⟩), fun q hq c => ?_⟩
  set grd := ∫⁻ y in Ω, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ)
  set part := ∫⁻ y in ball x₀ r₀, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
  set cut : E → ℝ≥0∞ := K.piecewise (fun y => ‖q y - c‖ₑ ^ (3 / 2 : ℝ)) (fun _ => 0) with hcut
  have hcutmeas : Measurable cut := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hKcomp.measurableSet
    exact (ENNReal.continuous_rpow_const.comp continuous_eNorm).comp_continuousOn
      ((hq.continuousOn.mono hKsub).sub continuousOn_const)
  have hcutK : ∀ y ∈ K, cut y = ‖q y - c‖ₑ ^ (3 / 2 : ℝ) := fun y hy =>
    Set.piecewise_eq_of_mem _ _ _ hy
  calc ∫⁻ y in Ω, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
      ≤ ∫⁻ y in Ω, 2 * (‖q y - q (Φ y)‖ₑ ^ (3 / 2 : ℝ) + cut (Φ y)) := by
        refine setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy => ?_
        rw [hcutK _ (hmaps hy)]
        exact poincare_main_split _ _ _
    _ = 2 * ((∫⁻ y in Ω, ‖q y - q (Φ y)‖ₑ ^ (3 / 2 : ℝ)) + ∫⁻ y in Ω, cut (Φ y)) := by
        rw [lintegral_const_mul' _ _ (by norm_num),
            lintegral_add_right (fun y => ‖q y - q (Φ y)‖ₑ ^ (3 / 2 : ℝ))
              (g := fun y => cut (Φ y)) (hcutmeas.comp hΦ)]
    _ ≤ 2 * (C * grd + C * (C' * (grd + part))) := by
        gcongr
        · exact hpath q hq
        · refine (hpush cut hcutmeas).trans ?_
          rw [setLIntegral_congr_fun hKcomp.measurableSet hcutK]
          gcongr
          exact hC' q hq c
    _ ≤ 2 * (C * (grd + part) + C * (C' * (grd + part))) := by
        gcongr
        exact le_self_add
    _ = _ := by ring

/-- On a ball some value of the function is close to the function in the mean. -/
theorem poincare_main_center (x : E) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ q : E → ℝ, ContDiffOn ℝ 1 q (ball x r) → ∃ c : ℝ,
    ∫⁻ y in ball x r, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)
      ≤ C * ∫⁻ y in ball x r, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := poincare_ball x hr
  have hB0 : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBtop : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(volume (ball x r))⁻¹ * C, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hB0)
    ENNReal.coe_ne_top, fun q hq => ?_⟩
  have hqmeas : AEMeasurable q (volume.restrict (ball x r)) :=
    hq.continuousOn.aemeasurable measurableSet_ball
  have hmeas : AEMeasurable (fun y => ∫⁻ z in ball x r, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ))
      (volume.restrict (ball x r)) := by
    refine AEMeasurable.lintegral_prod_right'
      (f := fun z : E × E => ‖q z.1 - q z.2‖ₑ ^ (3 / 2 : ℝ)) ?_
    exact (hqmeas.comp_fst.sub hqmeas.comp_snd).eNorm.pow_const _
  obtain ⟨y₀, -, hy₀⟩ := exists_le_setLAverage hB0 hBtop hmeas
  refine ⟨q y₀, ?_⟩
  calc ∫⁻ y in ball x r, ‖q y - q y₀‖ₑ ^ (3 / 2 : ℝ)
      = ∫⁻ y in ball x r, ‖q y₀ - q y‖ₑ ^ (3 / 2 : ℝ) := by
        simp_rw [eNorm_sub_rev]
    _ ≤ (volume (ball x r))⁻¹
          * ∫⁻ y in ball x r, ∫⁻ z in ball x r, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ) := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at hy₀
        exact hy₀
    _ ≤ (volume (ball x r))⁻¹ * (C * ∫⁻ y in ball x r, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ)) := by
        gcongr
        exact hC q hq
    _ = _ := by rw [mul_assoc]

/-- For a function with mean zero every constant is bounded by the distance to it. -/
theorem poincare_main_constant {Ω : Set E} (h0 : volume Ω ≠ 0) (htop : volume Ω ≠ ⊤)
    {q : E → ℝ} (hq : IntegrableOn q Ω) (hmean : ∫ x in Ω, q x = 0) (c : ℝ) :
    volume Ω * ‖c‖ₑ ^ (3 / 2 : ℝ) ≤ ∫⁻ x in Ω, ‖q x - c‖ₑ ^ (3 / 2 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using htop.lt_top⟩
  have hdiff : Integrable (fun x => q x - c) (volume.restrict Ω) :=
    hq.sub (integrable_const c)
  have hint : ∫ x in Ω, (q x - c) = -((volume Ω).toReal * c) := by
    rw [integral_sub hq (integrable_const c), hmean, setIntegral_const]
    simp [Measure.real]
  have hfirst : volume Ω * ‖c‖ₑ ≤ ∫⁻ x in Ω, ‖q x - c‖ₑ := by
    calc volume Ω * ‖c‖ₑ = ‖∫ x in Ω, (q x - c)‖ₑ := by
          rw [hint, eNorm_neg, eNorm_mul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal htop]
      _ ≤ _ := eNorm_integral_le_lintegral_eNorm _
  have hholder := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (p := 1) (q := (3 / 2 : ℝ))
    (by norm_num) (by norm_num) hdiff.aestronglyMeasurable
  simp only [eLpNorm', ENNReal.rpow_one, Measure.restrict_apply_univ, div_one, one_div] at hholder
  set dist32 := ∫⁻ x in Ω, ‖q x - c‖ₑ ^ (3 / 2 : ℝ)
  have hpow : (volume Ω * ‖c‖ₑ) ^ (3 / 2 : ℝ) ≤ dist32 * volume Ω ^ (1 / 2 : ℝ) := by
    calc (volume Ω * ‖c‖ₑ) ^ (3 / 2 : ℝ)
        ≤ (dist32 ^ (3 / 2 : ℝ)⁻¹ * volume Ω ^ (1 - (3 / 2 : ℝ)⁻¹)) ^ (3 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow (hfirst.trans (hholder.trans (le_of_eq ?_))) (by norm_num)
          norm_num
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hhalf0 : volume Ω ^ (1 / 2 : ℝ) ≠ 0 := by simp [h0, htop]
  have hhalftop : volume Ω ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop
  have hsplit : (volume Ω * ‖c‖ₑ) ^ (3 / 2 : ℝ)
      = volume Ω * ‖c‖ₑ ^ (3 / 2 : ℝ) * volume Ω ^ (1 / 2 : ℝ) := by
    have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    nth_rewrite 1 [hexp]
    rw [ENNReal.rpow_add _ _ h0 htop, ENNReal.rpow_one]
    ring
  rw [hsplit] at hpow
  exact (ENNReal.mul_le_mul_iff_left hhalf0 hhalftop).1 hpow

/-- **The Poincaré inequality** on a bounded connected domain with smooth boundary, for the
exponent `3/2` and functions with mean zero that are smooth up to the boundary. -/
theorem poincare_inequality {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ C : ℝ≥0, ∀ q : E → ℝ, ContDiffOn ℝ ∞ q (closure Ω) → ∫ x in Ω, q x = 0 →
      ∫⁻ x in Ω, ‖q x‖ₑ ^ (3 / 2 : ℝ) ≤ C * ∫⁻ x in Ω, ‖gradient q x‖ₑ ^ (3 / 2 : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hΩ.isConnected.nonempty
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀
  obtain ⟨C, hCtop, hC⟩ := poincare_main_domain hΩ hr₀ hball₀
  obtain ⟨C', hCtop', hC'⟩ := poincare_main_center x₀ hr₀
  have h0 : volume Ω ≠ 0 := (hΩ.isOpen.measure_pos volume ⟨x₀, hx₀⟩).ne'
  have htop : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hconst : 4 * (C * (1 + C')) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top hCtop (ENNReal.add_ne_top.2 ⟨by norm_num, hCtop'⟩))
  refine ⟨(4 * (C * (1 + C'))).toNNReal, fun q hq hmean => ?_⟩
  rw [ENNReal.coe_toNNReal hconst]
  have hqΩ : ContDiffOn ℝ 1 q Ω := (hq.mono subset_closure).of_le (by exact_mod_cast le_top)
  have hqint : IntegrableOn q Ω :=
    (hq.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  obtain ⟨c, hc⟩ := hC' q (hqΩ.mono hball₀)
  set grd := ∫⁻ x in Ω, ‖gradient q x‖ₑ ^ (3 / 2 : ℝ)
  have hdist : ∫⁻ x in Ω, ‖q x - c‖ₑ ^ (3 / 2 : ℝ) ≤ C * (1 + C') * grd := by
    calc ∫⁻ x in Ω, ‖q x - c‖ₑ ^ (3 / 2 : ℝ)
        ≤ C * (grd + ∫⁻ y in ball x₀ r₀, ‖q y - c‖ₑ ^ (3 / 2 : ℝ)) := hC q hqΩ c
      _ ≤ C * (grd + C' * grd) := by
          gcongr
          exact hc.trans (mul_le_mul_right (lintegral_mono_set hball₀) C')
      _ = _ := by ring
  calc ∫⁻ x in Ω, ‖q x‖ₑ ^ (3 / 2 : ℝ)
      ≤ ∫⁻ x in Ω, 2 * (‖q x - c‖ₑ ^ (3 / 2 : ℝ) + ‖c‖ₑ ^ (3 / 2 : ℝ)) :=
        lintegral_mono fun x => by simpa using poincare_main_split (q x) c 0
    _ = 2 * ((∫⁻ x in Ω, ‖q x - c‖ₑ ^ (3 / 2 : ℝ)) + volume Ω * ‖c‖ₑ ^ (3 / 2 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
          setLIntegral_const, mul_comm (volume Ω)]
    _ ≤ 2 * (C * (1 + C') * grd + C * (1 + C') * grd) := by
        refine mul_le_mul_right (add_le_add hdist ?_) 2
        exact (poincare_main_constant h0 htop hqint hmean c).trans hdist
    _ = _ := by ring

end NoSlip
