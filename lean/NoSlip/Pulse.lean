-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.HeatPotential
public import NoSlip.Pulse.Assemble

/-!
# The projected heat flow far from a wall (Lemma 2.2)

The localized response is the curl of the truncated vector potential of the heat flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The bounds for one smooth field in the ball, for every open set that contains the ball of
radius `3R` and for the potentials of one family with a common constant. -/
theorem pulse_bounds {CA : ℝ} (hCA : 0 < CA) : ∃ C : ℝ, 0 < C ∧ ∀ {CS : ℝ} {D : Set E} {vel S N K}
    (_ : IsStokesFlow CS D vel S N K) {y : E} {R : ℝ} (_ : 1 ≤ R) (_ : closedBall y (3 * R) ⊆ D)
    {A : ℝ → E → E},
    (∀ φ : pulse_F y R, IsHeatPotential CA φ.1 A → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ v : Xs D,
      ⇑(v : L2G) =ᵐ[volume] grad (pulse_V (A t) y R) → ‖v - K t (pulse_toLp y R φ)‖
        ≤ C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * ‖pulse_toLp y R φ‖) ∧
    (∀ d : E → E, IsTestField (ball y R) d → IsHeatPotential CA d A → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ v k : Xs D, ⇑(k : L2G) =ᵐ[volume] grad d →
      ⇑(v : L2G) =ᵐ[volume] grad (pulse_V (A t) y R) →
      ‖v - S t k‖ ≤ C * R ^ (-(5 / 2) : ℝ) * ∫ x, ‖d x‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := pulse_source_smooth
  obtain ⟨C₂, hC₂, h₂⟩ := pulse_data_smooth
  obtain ⟨c, hc, hhol⟩ := pulse_holder
  refine ⟨2 * C₁ * CA * c + 2 * C₂ * CA, by positivity, ?_⟩
  intro CS D vel S N K h y R hR hD A
  have hR0 : 0 < R := by linarith
  constructor
  · intro φ hA t ht v hv
    have e1 := h₁ h hCA.le φ.2.1 φ.2.2.1 hA hR0 hD (φ.2.2.2.trans ball_subset_closedBall) ht v
      (pulse_toLp y R φ) (pulse_toLp_coe y R φ) hv
    have e2 := hhol y R φ hR0
    have e3 := pulse_pow_source hR ht
    set F := ‖pulse_toLp y R φ‖
    have hF : 0 ≤ F := norm_nonneg _
    set P := R ^ (-(7 / 2) : ℝ) + t ^ (-(1 / 2) : ℝ) * R ^ (-(3 / 2) : ℝ)
    have hP : 0 ≤ P := by have := ht.1; positivity
    set Q := R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)
    have hQ : 0 ≤ Q := by have := ht.1; positivity
    calc _ ≤ C₁ * P * (CA * ∫ z, ‖φ.1 z‖) := e1
      _ ≤ C₁ * P * (CA * (c * R * F)) := by gcongr
      _ = C₁ * CA * c * F * (P * R) := by ring
      _ ≤ C₁ * CA * c * F * (2 * Q) := by gcongr
      _ ≤ C₁ * CA * c * F * (2 * Q) + 2 * C₂ * CA * Q * F := by
        have : 0 ≤ 2 * C₂ * CA * Q * F := by positivity
        linarith
      _ = _ := by ring
  · intro d hd hA t ht v k hk hv
    have e1 := h₂ h hCA.le hd.div_free hA hR0 hD (hd.support.trans ball_subset_closedBall) ht v k
      hk hv
    have e2 := pulse_pow_data hR
    set F := ∫ z, ‖d z‖
    have hF : 0 ≤ F := integral_nonneg fun _ => norm_nonneg _
    set Q := R ^ (-(5 / 2) : ℝ)
    have hQ : 0 ≤ Q := by positivity
    calc _ ≤ C₂ * (R ^ (-(7 / 2) : ℝ) + Q) * (CA * F) := e1
      _ ≤ C₂ * (2 * Q) * (CA * F) := by gcongr
      _ ≤ C₂ * (2 * Q) * (CA * F) + 2 * C₁ * CA * c * Q * F := by
        have : 0 ≤ 2 * C₁ * CA * c * Q * F := by positivity
        linarith
      _ = _ := by ring

/-- Near the center the localized field is the flow of three-space, for sources and for
solenoidal data. -/
theorem pulse_center {CA : ℝ} (hCA : 0 < CA) {CS : ℝ} {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {S' N' K'} (h' : IsStokesFlow CS univ vel S' N' K') {D : Set E}
    {y : E} {R : ℝ} (hR : 0 < R) (hD : closedBall y (3 * R) ⊆ D) {A : ℝ → E → E} :
    (∀ φ : pulse_F y R, IsHeatPotential CA φ.1 A → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ v : Xs D,
      ⇑(v : L2G) =ᵐ[volume] grad (pulse_V (A t) y R) →
      ∀ᵐ x ∂(volume : Measure E), x ∈ ball y (2 * R) →
        (v : L2G) x = (K' t (pulse_toLp y R φ) : L2G) x ∧
          vel v x = vel (K' t (pulse_toLp y R φ)) x) ∧
    (∀ d : E → E, IsTestField (ball y R) d → IsHeatPotential CA d A → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ (v : Xs D) (g : Xs univ), ⇑(g : L2G) =ᵐ[volume] grad d →
      ⇑(v : L2G) =ᵐ[volume] grad (pulse_V (A t) y R) →
      ∀ᵐ x ∂(volume : Measure E), x ∈ ball y (2 * R) →
        (v : L2G) x = (S' t g : L2G) x ∧ vel v x = vel (S' t g) x) := by
  obtain ⟨C₁, hC₁, h₁⟩ := pulse_source_smooth
  obtain ⟨C₂, hC₂, h₂⟩ := pulse_data_smooth
  constructor
  · intro φ hA t ht v hv
    refine pulse_agree hvel (hA.smooth t ht.1.le) hR hD _ (fun ε hε => ?_) v hv
    obtain ⟨ρ, hρ, hs⟩ := pulse_pow_small (a := 7 / 2) (b := 3 / 2) (M := t ^ (-(1 / 2) : ℝ))
      (c := C₁ * (CA * ∫ z, ‖φ.1 z‖)) (by norm_num) (by norm_num) R hε
    refine ⟨ρ, hρ, fun w hw => ?_⟩
    refine (h₁ h' hCA.le φ.2.1 φ.2.2.1 hA (hR.trans_le hρ) (subset_univ _)
      ((φ.2.2.2.trans ball_subset_closedBall).trans (closedBall_subset_closedBall hρ)) ht w
      (pulse_toLp y R φ) (pulse_toLp_coe y R φ) hw).trans (le_trans (le_of_eq ?_) hs)
    ring
  · intro d hd hA t ht v g hg hv
    refine pulse_agree hvel (hA.smooth t ht.1) hR hD _ (fun ε hε => ?_) v hv
    obtain ⟨ρ, hρ, hs⟩ := pulse_pow_small (a := 7 / 2) (b := 5 / 2) (M := 1)
      (c := C₂ * (CA * ∫ z, ‖d z‖)) (by norm_num) (by norm_num) R hε
    refine ⟨ρ, hρ, fun w hw => ?_⟩
    refine (h₂ h' hCA.le hd.div_free hA (hR.trans_le hρ) (subset_univ _)
      ((hd.support.trans ball_subset_closedBall).trans (closedBall_subset_closedBall hρ)) ht w g
      hg hw).trans (le_trans (le_of_eq ?_) hs)
    ring

/-- The gradient class of a test field does not depend on the open set. -/
theorem pulse_cls_univ {D : Set E} {φ : E → E} (h : IsTestField D φ) :
    (pulse_cls D φ : L2G) = pulse_cls univ φ :=
  Lp.ext ((pulse_cls_coe h).trans (pulse_cls_coe (pulse_test_univ h)).symm)

/-- The localized responses of Lemma 2.2 for a given linear family of vector potentials with one
decay constant. -/
theorem pulse_of_heatPotential {CS : ℝ} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {S' N' K'}
    (h' : IsStokesFlow CS univ vel S' N' K') {CA : ℝ} {Pot : (E → E) → ℝ → E → E} (hCA : 0 < CA)
    (hPot : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → IsHeatPotential CA f (Pot f))
    (hlin : ∀ (c : ℝ) (f g : E → E), ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g →
      HasCompactSupport g → ∀ t, 0 ≤ t → Pot (c • f + g) t = c • Pot f t + Pot g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (D : Set E) (y : E), 1 ≤ R → IsOpen D →
      closedBall y (4 * R) ⊆ D → ∀ S N K, IsStokesFlow CS D vel S N K →
      ∃ V V₀, IsPulse C R D y vel S K S' K' V V₀ := by
  obtain ⟨C, hC, hbd⟩ := pulse_bounds hCA
  refine ⟨2 * C, by positivity, fun R D y hR _ hD4 S N K h => ?_⟩
  have hR0 : 0 < R := by linarith
  have hD : closedBall y (3 * R) ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hD4
  have hCS : 0 ≤ CS := by simpa using (norm_nonneg (K 1)).trans (h.K_norm 1 one_pos)
  have hP : ∀ φ : pulse_F y R, IsHeatPotential CA φ.1 (Pot φ.1) :=
    fun φ => hPot φ.1 φ.2.1 φ.2.2.1
  have hPd : ∀ {d}, IsTestField (ball y R) d → IsHeatPotential CA d (Pot d) :=
    fun hd => hPot _ hd.smooth hd.compact
  -- the localized field, linear on smooth fields
  have hT : ∀ t, ∃ T : pulse_F y R →ₗ[ℝ] Xs D, 0 ≤ t →
      ∀ φ, T φ = pulse_cls D (pulse_V (Pot φ.1 t) y R) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨T, hT⟩ := pulse_linear_of
        (fun φ : pulse_F y R => pulse_cls D (pulse_V (Pot φ.1 t) y R)) (fun c φ ψ => by
          have e := hlin c φ.1 ψ.1 φ.2.1 φ.2.2.1 ψ.2.1 ψ.2.2.1 t ht
          change pulse_cls D (pulse_V (Pot (c • φ.1 + ψ.1) t) y R) = _
          rw [e, pulse_cls_linear ((hP φ).smooth t ht) ((hP ψ).smooth t ht) c hR0 hD])
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose T hT using hT
  -- the bounds on smooth fields
  have b1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ φ, ‖T t φ - K t (pulse_toLp y R φ)‖
      ≤ C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * ‖pulse_toLp y R φ‖ := by
    intro t ht φ
    rw [hT t ht.1.le]
    exact (hbd h hR hD).1 φ (hP φ) t ht _
      (pulse_cls_coe (pulse_V_test ((hP φ).smooth t ht.1.le) hR0 hD))
  have b2 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ φ, ‖(T t φ : L2G) - K' t (pulse_toLp y R φ)‖
      ≤ C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * ‖pulse_toLp y R φ‖ := by
    intro t ht φ
    have hV := pulse_V_test ((hP φ).smooth t ht.1.le) hR0 hD
    rw [hT t ht.1.le, pulse_cls_univ hV]
    exact (hbd h' hR (subset_univ _)).1 φ (hP φ) t ht _ (pulse_cls_coe (pulse_test_univ hV))
  -- the extension
  let m : ℝ → ℝ := fun t =>
    C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) + CS * t ^ (-(3 / 4) : ℝ)
  have hV : ∀ t, ∃ V : L32 →L[ℝ] Xs D, t ∈ Ioc (0 : ℝ) 1 →
      (∀ φ, V (pulse_toLp y R φ) = T t φ) ∧ ‖V‖ ≤ m t := by
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have hm0 : 0 ≤ m t := by
        have := ht.1
        positivity
      obtain ⟨V, hV⟩ := pulse_extend hR0 (T t) hm0 (fun φ => by
        rw [← sub_add_cancel (T t φ) (K t (pulse_toLp y R φ))]
        refine (norm_add_le _ _).trans ?_
        rw [add_mul]
        refine add_le_add (b1 t ht φ) (((K t).le_opNorm _).trans ?_)
        gcongr
        exact h.K_norm t ht.1)
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose V hV using hV
  refine ⟨V, fun t d => pulse_cls D (pulse_V (Pot d t) y R), ?_⟩
  have hcoe : Continuous fun v : Xs D => (v : L2G) := continuous_subtypeVal
  have hcoe' : Continuous fun v : Xs univ => (v : L2G) := continuous_subtypeVal
  refine
    { source_support := ?_, source_agree := ?_, source_bound := ?_, source_cont := ?_
      data_linear := ?_, data_support := ?_, data_agree := ?_, data_bound := ?_, data_cont := ?_ }
  · intro t ht f hf
    have hcV : Continuous fun f : L32 => (V t f : L2G) := hcoe.comp (V t).continuous
    refine pulse_induction hR0 (P := fun f => VanishesOff (ball y (3 * R)) (V t f : L2G) ∧
      VanishesOff (ball y (3 * R)) (vel (V t f))) ?_ (fun φ => ?_) hf
    · simp only [pulse_vanishes_iff measurableSet_ball]
      exact (isClosed_eq ((pulse_res 2 _).continuous.comp hcV) continuous_const).inter
        (isClosed_eq ((pulse_res 6 _).continuous.comp (vel.continuous.comp hcV)) continuous_const)
    · rw [(hV t ht).1, hT t ht.1.le]
      exact pulse_cls_off hvel ((hP φ).smooth t ht.1.le) hR0 hD
  · intro t ht f hf
    have hcV : Continuous fun f : L32 => (V t f : L2G) := hcoe.comp (V t).continuous
    have hcK : Continuous fun f : L32 => (K' t f : L2G) := hcoe'.comp (K' t).continuous
    have key : pulse_res 2 (ball y (2 * R)) (V t f : L2G) = pulse_res 2 (ball y (2 * R)) (K' t f : L2G)
        ∧ pulse_res 6 (ball y (2 * R)) (vel (V t f)) = pulse_res 6 (ball y (2 * R)) (vel (K' t f)) := by
      refine pulse_induction hR0 (P := fun f => pulse_res 2 (ball y (2 * R)) (V t f : L2G)
        = pulse_res 2 (ball y (2 * R)) (K' t f : L2G) ∧ pulse_res 6 (ball y (2 * R)) (vel (V t f))
        = pulse_res 6 (ball y (2 * R)) (vel (K' t f))) ?_ (fun φ => ?_) hf
      · exact (isClosed_eq ((pulse_res 2 _).continuous.comp hcV)
          ((pulse_res 2 _).continuous.comp hcK)).inter
          (isClosed_eq ((pulse_res 6 _).continuous.comp (vel.continuous.comp hcV))
            ((pulse_res 6 _).continuous.comp (vel.continuous.comp hcK)))
      · have e := (pulse_center hCA hvel h' hR0 hD).1 φ (hP φ) t ht
          (pulse_cls D (pulse_V (Pot φ.1 t) y R))
          (pulse_cls_coe (pulse_V_test ((hP φ).smooth t ht.1.le) hR0 hD))
        rw [(hV t ht).1, hT t ht.1.le, pulse_res_eq measurableSet_ball,
          pulse_res_eq measurableSet_ball]
        exact ⟨e.mono fun x hx hxB => (hx hxB).1, e.mono fun x hx hxB => (hx hxB).2⟩
    rw [pulse_res_eq measurableSet_ball, pulse_res_eq measurableSet_ball] at key
    filter_upwards [key.1, key.2] with x h1 h2 hx
    exact ⟨h1 hx, h2 hx⟩
  · intro t ht f hf
    refine pulse_induction hR0 (P := fun f => ‖(V t f : L2G) - K' t f‖ + ‖V t f - K t f‖
      ≤ 2 * C * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * ‖f‖) ?_ (fun φ => ?_) hf
    · refine isClosed_le (Continuous.add ?_ ?_) (continuous_const.mul continuous_norm)
      · exact ((hcoe.comp (V t).continuous).sub (hcoe'.comp (K' t).continuous)).norm
      · exact ((V t).continuous.sub (K t).continuous).norm
    · rw [(hV t ht).1]
      refine (add_le_add (b2 t ht φ) (b1 t ht φ)).trans (le_of_eq (by ring))
  · intro f hf
    refine pulse_cont_extend hR0 (m := m) (fun t ht => (hV t ht).2) (fun s t hs hst => ?_)
      (fun φ => ?_) hf
    · have e1 : t ^ (-(1 / 2) : ℝ) ≤ s ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hs hst (by norm_num)
      have e2 : t ^ (-(3 / 4) : ℝ) ≤ s ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hs hst (by norm_num)
      simp only [m]
      gcongr
    · refine ((pulse_cls_cont (hP φ) hR0 hD).mono Ioc_subset_Icc_self).congr fun t ht => ?_
      rw [(hV t ht).1, hT t ht.1.le]
  · intro t ht c d e hd he
    have h1 := hlin c d e hd.smooth hd.compact he.smooth he.compact t ht.1
    simp only [h1]
    exact pulse_cls_linear ((hPd hd).smooth t ht.1) ((hPd he).smooth t ht.1) c hR0 hD
  · intro t ht d hd
    exact pulse_cls_off hvel ((hPd hd).smooth t ht.1) hR0 hD
  · intro t ht d hd g hg
    exact (pulse_center hCA hvel h' hR0 hD).2 d hd (hPd hd) t ht _ g hg
      (pulse_cls_coe (pulse_V_test ((hPd hd).smooth t ht.1) hR0 hD))
  · intro t ht d hd g k hg hk
    have ht' := pulse_V_test ((hPd hd).smooth t ht.1) hR0 hD
    have e1 := (hbd h hR hD).2 d hd (hPd hd) t ht _ k hk (pulse_cls_coe ht')
    have e2 := (hbd h' hR (subset_univ _)).2 d hd (hPd hd) t ht _ g hg
      (pulse_cls_coe (pulse_test_univ ht'))
    have e3 : ‖(pulse_cls D (pulse_V (Pot d t) y R) : L2G) - S' t g‖
        ≤ C * R ^ (-(5 / 2) : ℝ) * ∫ x, ‖d x‖ := by
      rw [pulse_cls_univ ht']
      exact e2
    refine (add_le_add e3 e1).trans (le_of_eq (by ring))
  · intro d hd
    exact pulse_cls_cont (hPd hd) hR0 hD

/-- The localized responses of Lemma 2.2, one family for sources and one for smooth solenoidal
data, with support and agreement almost everywhere, both error bounds and continuity. The constant
does not depend on the radius, the open set or the center. -/
theorem exists_pulse {CS : ℝ} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {S' N' K'}
    (h' : IsStokesFlow CS univ vel S' N' K') :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (D : Set E) (y : E), 1 ≤ R → IsOpen D →
      closedBall y (4 * R) ⊆ D → ∀ S N K, IsStokesFlow CS D vel S N K →
      ∃ V V₀, IsPulse C R D y vel S K S' K' V V₀ := by
  obtain ⟨CA, Pot, hCA, hPot, hlin⟩ := exists_heatPotential
  exact pulse_of_heatPotential hvel h' hCA hPot hlin

end NoSlip
