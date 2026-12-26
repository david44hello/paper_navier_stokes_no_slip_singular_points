-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Sup

/-!
# From a flow in a ball to functions on the whole space

A solution in a ball is multiplied by a cutoff. The components are smooth on the whole space,
solve the equations in a smaller ball, and inherit the bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- A function that is smooth near the support of a cutoff becomes smooth everywhere. -/
lemma interior_Sm_cutoff {f : ℝ → E → ℝ} {ψ : E → ℝ} {y : E} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × E => f z.1 z.2) (Ioo 0 1 ×ˢ ball y r))
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ ball y r) :
    interior_Sm (fun t x => ψ x * f t x) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : x ∈ ball y r
  · exact (hψ.contDiffAt.comp (t, x) contDiffAt_snd).mul
      (hf.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht, hx⟩))
  · have hx' : x ∉ tsupport ψ := fun h => hx (hs h)
    have hn : ∀ᶠ z : ℝ × E in 𝓝 (t, x), z.2 ∉ tsupport ψ :=
      continuousAt_snd.eventually ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx')
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- The components of a flow in a ball, multiplied by a cutoff. -/
def interior_comp (ψ : E → ℝ) (u : ℝ → E → E) (k : Fin 3) (t : ℝ) (x : E) : ℝ := ψ x * u t x k

lemma interior_fderiv_coord {f : E → E} {x : E} (hf : DifferentiableAt ℝ f x) (v : E)
    (k : Fin 3) : fderiv ℝ (fun z => f z k) x v = fderiv ℝ f x v k := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).hasFDerivAt).comp x hf.hasFDerivAt
  have h2 : fderiv ℝ (fun z => f z k) x = _ := h.fderiv
  rw [h2]
  rfl

lemma interior_gradient_coord {f : E → ℝ} {x : E} (k : Fin 3) :
    gradient f x k = interior_pd k f x := by
  have h : inner ℝ (gradient f x) (ee k) = fderiv ℝ f x (ee k) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [interior_pd, ← h, ee, EuclideanSpace.inner_single_right]
  simp

variable {u : ℝ → E → E} {p : ℝ → E → ℝ} {y : E} {r R b : ℝ} {ψ : E → ℝ}

/-- The localized flow. -/
lemma interior_flow_of_ball (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 1 ×ˢ ball y r))
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo 0 1 ×ˢ ball y r))
    (hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y r,
      deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x + gradient (p t) x = 0)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y r, divg (u t) x = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ = closedBall y b) (hb : b < r) (hR : R ≤ r)
    (h1 : ∀ x ∈ ball y R, ψ x = 1) :
    interior_Flow (interior_comp ψ u) (fun t x => ψ x * p t x) (closedBall y b) y R := by
  have hsb : tsupport ψ ⊆ ball y r := hs ▸ closedBall_subset_ball hb
  have huk : ∀ k, ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2 k) (Ioo 0 1 ×ˢ ball y r) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hbR : ball y R ⊆ ball y r := ball_subset_ball hR
  have hat : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y r, ContDiffAt ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (t, x) :=
    fun t ht x hx => hu.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht, hx⟩)
  have hsl : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y r, ContDiffAt ℝ ∞ (u t) x := fun t ht x hx =>
    (hat t ht x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have htm : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y r, DifferentiableAt ℝ (fun s => u s x) t :=
    fun t ht x hx => ((hat t ht x hx).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have e0 : ∀ k t, ∀ x ∈ ball y R, interior_comp ψ u k t x = u t x k := fun k t x hx => by
    rw [interior_comp, h1 x hx, one_mul]
  have e1 : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ l, ∀ x ∈ ball y R,
      interior_pd l (interior_comp ψ u k t) x = fderiv ℝ (u t) x (ee l) k := by
    intro k t ht l x hx
    rw [interior_pd_congr isOpen_ball (fun z hz => e0 k t z hz) l hx]
    exact interior_fderiv_coord ((hsl t ht x (hbR hx)).differentiableAt (by simp)) _ _
  have e2 : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ l, ∀ x ∈ ball y R,
      interior_pd l (interior_pd l (interior_comp ψ u k t)) x
        = fderiv ℝ (fun y => fderiv ℝ (u t) y (ee l)) x (ee l) k := by
    intro k t ht l x hx
    rw [interior_pd_congr isOpen_ball (fun z hz => e1 k t ht l z hz) l hx]
    refine interior_fderiv_coord (f := fun y => fderiv ℝ (u t) y (ee l)) ?_ _ _
    exact (((hsl t ht x (hbR hx)).fderiv_right (m := 1) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  refine ⟨fun k => interior_Sm_cutoff (huk k) hψ hsb, interior_Sm_cutoff hp hψ hsb,
    isCompact_closedBall y b, fun k t x hx => ?_, fun k t ht x hx => ?_, fun t ht x hx => ?_⟩
  · have hx' : x ∉ tsupport ψ := by rwa [hs]
    rw [interior_comp, image_eq_zero_of_notMem_tsupport hx', zero_mul]
  · have hm := congrArg (fun v : E => v k) (hNS t ht x (hbR hx))
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hm
    have d1 : interior_dt (interior_comp ψ u k) t x = deriv (fun s => u s x) t k := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt t
        (htm t ht x (hbR hx)).hasDerivAt
      have h2 : (fun s => interior_comp ψ u k s x) = fun s => u s x k :=
        funext fun s => e0 k s x hx
      rw [interior_dt, h2]
      exact h.deriv
    have d2 : ∑ l, interior_comp ψ u l t x * interior_pd l (interior_comp ψ u k t) x
        = adv (u t) (u t) x k := by
      rw [adv]
      conv_rhs => rw [interior_sum_coord (u t x)]
      simp only [e0 _ t x hx, e1 k t ht _ x hx, map_sum, map_smul]
      simp [Fin.sum_univ_three]
    have d3 : ∑ l, interior_pd l (interior_pd l (interior_comp ψ u k t)) x = lap (u t) x k := by
      simp only [e2 k t ht _ x hx, lap]
      simp [Fin.sum_univ_three]
    have d4 : interior_pd k (fun x => ψ x * p t x) x = gradient (p t) x k := by
      rw [interior_gradient_coord, interior_pd_congr isOpen_ball
        (fun z hz => by rw [h1 z hz, one_mul]) k hx]
    rw [d1, d2, d3, d4]
    exact hm
  · have := hdiv t ht x (hbR hx)
    simp only [e1 _ t ht _ x hx]
    exact this

/-- From a bound of a lower integral to a bound of an integral. -/
lemma interior_integral_le {f : E → ℝ} {g : E → ℝ≥0∞} {A : Set E} (hA : MeasurableSet A)
    (hf0 : ∀ x, 0 ≤ f x) (hfm : Continuous f) (hz : ∀ x ∉ A, f x = 0) {c : ℝ} (hc : 0 ≤ c)
    (hfg : ∀ x ∈ A, ENNReal.ofReal (f x) ≤ g x) (hg : ∫⁻ x in A, g x ≤ ENNReal.ofReal c) :
    ∫ x, f x ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hc (le_trans ?_ hg)
  have : (fun x => ENNReal.ofReal (f x)) = A.indicator fun x => ENNReal.ofReal (f x) := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hz x hx, ENNReal.ofReal_zero]
  rw [this, lintegral_indicator hA]
  exact setLIntegral_mono' hA hfg

lemma interior_abs_coord_le (v : E) (k : Fin 3) : |v k| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v k

lemma interior_ofReal_pow {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (v : E) (h : a ≤ ‖v‖) :
    ENNReal.ofReal (a ^ n) ≤ ‖v‖ₑ ^ n := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg v)]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- The velocity components inherit the bounds. -/
lemma interior_comp_pow (hF : interior_Flow (interior_comp ψ u) (fun t x => ψ x * p t x)
      (closedBall y b) y R) (hb : b < r) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x in ball y r, ‖u t x‖ₑ ^ n ≤ ENNReal.ofReal c) (k : Fin 3) :
    ∫ x, interior_comp ψ u k t x ^ n ≤ c := by
  have cU := hF.ccU ht k
  refine interior_integral_le measurableSet_ball (fun x => hn.pow_nonneg _) (cU.cont.pow n)
    (fun x hx => ?_) hc (fun x _ => ?_) h
  · rw [cU.zero x fun h => hx (closedBall_subset_ball hb h), zero_pow hn0]
  · rw [← hn.pow_abs]
    refine interior_ofReal_pow (abs_nonneg _) _ ?_
    rw [interior_comp, abs_mul, abs_of_nonneg (h0 x)]
    calc ψ x * |u t x k| ≤ 1 * ‖u t x‖ := by
          gcongr
          · exact h1 x
          · exact interior_abs_coord_le _ _
      _ = _ := one_mul _

lemma interior_grad_coord (v : E → E) (x : E) (l k : Fin 3) :
    |fderiv ℝ v x (ee l) k| ≤ ‖grad v x‖ := by
  refine (interior_abs_coord_le _ k).trans ?_
  exact PiLp.norm_apply_le (grad v x) l

/-- The antisymmetric derivatives inherit the bounds. -/
lemma interior_comp_vort (hF : interior_Flow (interior_comp ψ u) (fun t x => ψ x * p t x)
      (closedBall y b) y R) (hb : b < r) (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, ψ x ≤ 1) {D : ℝ} (hd : ∀ l x, |interior_pd l ψ x| ≤ D) {t : ℝ}
    (hu : ContDiffOn ℝ ∞ (u t) (ball y r))
    (ht : t ∈ Ioo (0 : ℝ) 1) {c d : ℝ} (hc : 0 ≤ c) (hd0 : 0 ≤ d)
    (h2 : ∫⁻ x in ball y r, ‖u t x‖ₑ ^ 2 ≤ ENNReal.ofReal c)
    (hg : ∫⁻ x in ball y r, ‖grad (u t) x‖ₑ ^ 2 ≤ ENNReal.ofReal d) :
    interior_Y (interior_comp ψ u) (fun _ => 1) 2 t ≤ 72 * D ^ 2 * c + 72 * d := by
  have hone : ContDiff ℝ ∞ fun _ : E => (1 : ℝ) := contDiff_const
  have hm : ∀ m, ∫ x, interior_cut (interior_comp ψ u) (fun _ => 1) m t x ^ 2
      ≤ 8 * D ^ 2 * c + 8 * d := by
    intro m
    have cW := hF.ccCut hone ht m
    refine interior_integral_le (A := ball y r)
      (g := fun x => ENNReal.ofReal (8 * D ^ 2) * ‖u t x‖ₑ ^ 2
        + ENNReal.ofReal 8 * ‖grad (u t) x‖ₑ ^ 2) measurableSet_ball (fun x => sq_nonneg _)
      (cW.cont.pow 2) (fun x hx => ?_) (by positivity) (fun x hx => ?_) ?_
    · rw [cW.zero x fun h => hx (closedBall_subset_ball hb h), zero_pow two_ne_zero]
    · have hdiff : DifferentiableAt ℝ (u t) x :=
        (hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      have e : ∀ l k, |interior_pd l (interior_comp ψ u k t) x|
          ≤ D * ‖u t x‖ + ‖grad (u t) x‖ := by
        intro l k
        have hk : HasFDerivAt (fun z => u t z k)
            ((EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).comp (fderiv ℝ (u t) x)) x :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k : E →L[ℝ] ℝ).hasFDerivAt).comp x hdiff.hasFDerivAt
        have h3 : interior_pd l (interior_comp ψ u k t) x
            = ψ x * fderiv ℝ (u t) x (ee l) k + interior_pd l ψ x * u t x k := by
          have h4 : fderiv ℝ (interior_comp ψ u k t) x = _ :=
            (((hψ.differentiable (by simp) x).hasFDerivAt).mul hk).fderiv
          rw [interior_pd, h4]
          simp [interior_pd]
          ring
        rw [h3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (h0 x), add_comm]
        have g1 := interior_grad_coord (u t) x l k
        have g2 := interior_abs_coord_le (u t x) k
        have g3 := hd l x
        have g4 : 0 ≤ D := (abs_nonneg _).trans g3
        refine add_le_add (by gcongr) ?_
        calc ψ x * |fderiv ℝ (u t) x (ee l) k| ≤ 1 * ‖grad (u t) x‖ := by
              gcongr
              exact h1 x
          _ = _ := one_mul _
      have hsq : interior_cut (interior_comp ψ u) (fun _ => 1) m t x ^ 2
          ≤ 8 * D ^ 2 * ‖u t x‖ ^ 2 + 8 * ‖grad (u t) x‖ ^ 2 := by
        have a1 := abs_le.mp (e m.1 m.2)
        have a2 := abs_le.mp (e m.2 m.1)
        have a3 : |interior_cut (interior_comp ψ u) (fun _ => 1) m t x|
            ≤ 2 * (D * ‖u t x‖ + ‖grad (u t) x‖) := by
          rw [interior_cut, one_mul, interior_vort, abs_le]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
        rw [← sq_abs]
        calc _ ≤ (2 * (D * ‖u t x‖ + ‖grad (u t) x‖)) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (D * ‖u t x‖ - ‖grad (u t) x‖)]
      refine (ENNReal.ofReal_le_ofReal hsq).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 8 * D ^ 2) (by positivity),
        ENNReal.ofReal_mul (p := 8) (q := ‖grad (u t) x‖ ^ 2) (by norm_num),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ofReal_norm]
    · have hme : AEMeasurable (fun x => ENNReal.ofReal (8 * D ^ 2) * ‖u t x‖ₑ ^ 2)
          (volume.restrict (ball y r)) :=
        ((hu.continuousOn.aestronglyMeasurable measurableSet_ball).eNorm.pow_const 2).const_mul _
      rw [lintegral_add_left' hme, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_add (by positivity)
        (by positivity), ENNReal.ofReal_mul (p := 8 * D ^ 2) (by positivity),
        ENNReal.ofReal_mul (p := 8) (q := d) (by norm_num)]
      gcongr
  calc interior_Y (interior_comp ψ u) (fun _ => 1) 2 t
      ≤ ∑ _m : Fin 3 × Fin 3, (8 * D ^ 2 * c + 8 * d) := Finset.sum_le_sum fun m _ => hm m
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end NoSlip
