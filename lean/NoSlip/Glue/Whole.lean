-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Local

/-!
# The profile and the linearized inverse in the energy space of three-space

The cited results, turned into integral equations, with the inverse moved to every center by
translation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The path of the profile solves the integral equation and has the critical rate. -/
theorem glue_exists_whole (hAB1 : AlpogeBuckmaster_4_1_and_4_2) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {CS : ℝ} {S' N' K'} (h' : IsStokesFlow CS univ vel S' N' K')
    {Q : L2G →L[ℝ] L2G →L[ℝ] L32} (hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h)
    (P : Profile) : ∃ (𝒰 : ℝ → Xs univ) (Cu : ℝ), IsProfilePath P vel 𝒰 ∧ 0 ≤ Cu ∧
      (∀ t ∈ Ico (0 : ℝ) 1, 𝒰 t = S' t (𝒰 0) + glue_conv K' (fun s => Q (𝒰 s) (𝒰 s)) t) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ‖𝒰 t‖ ≤ Cu * (1 - t) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨𝒰, hU, hm, c, C, hc, hb⟩ := hAB1 P vel hvel
  have hUc : ContinuousOn (fun t => ((𝒰 t : Xs univ) : L2G)) (Ico 0 1) :=
    continuous_subtypeVal.comp_continuousOn hU.cont
  refine ⟨𝒰, C, hU, ?_, fun t ht => ?_, fun t ht => (hb t ht).2⟩
  · have h0 := hb 0 ⟨le_rfl, one_pos⟩
    simp only [sub_zero, Real.one_rpow, mul_one] at h0
    linarith [h0.1, h0.2]
  · have := mild_of_onSpace hvel h' (r := fun _ => 0) (v := 𝒰) (χ := 𝒰 0)
      (F := fun s => pathSource vel (𝒰 s) (𝒰 s)) (f := fun s => Q (𝒰 s) (𝒰 s))
      (glue_Q_continuousOn hUc hUc) (fun t _ => hQ _ _) hm t ht
    simpa [glue_conv] using this

/-- The gradients of a space of test fields, translated to a center, as a linear map. -/
theorem glue_exists_gradMap (Es : Submodule ℝ (E → E)) (y : E) (D : Set E)
    (h : ∀ e : Es, IsTestField D fun x => (e : E → E) (x - y)) :
    ∃ T : Es →ₗ[ℝ] Xs D, ∀ e : Es,
      ⇑(T e : L2G) =ᵐ[volume] grad fun x => (e : E → E) (x - y) := by
  choose T hT using fun e => glue_exists_class (h e)
  have hd : ∀ e : Es, Differentiable ℝ fun x => (e : E → E) (x - y) := fun e =>
    (h e).smooth.differentiable (by simp)
  refine ⟨{ toFun := T, map_add' := fun e e' => ?_, map_smul' := fun c e => ?_ }, hT⟩
  · refine glue_class_ext (hT _) ?_
    filter_upwards [Lp.coeFn_add (T e : L2G) (T e' : L2G), hT e, hT e'] with x h1 h2 h3
    rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3]
    unfold grad
    ext i : 1
    have : (fun x => ((e + e' : Es) : E → E) (x - y))
        = (fun x => (e : E → E) (x - y)) + fun x => (e' : E → E) (x - y) := rfl
    rw [this, fderiv_add (hd e x) (hd e' x)]
    rfl
  · refine glue_class_ext (hT _) ?_
    filter_upwards [Lp.coeFn_smul c (T e : L2G), hT e] with x h1 h2
    rw [RingHom.id_apply, Submodule.coe_smul, h1, Pi.smul_apply, h2]
    unfold grad
    ext i : 1
    have : (fun x => ((c • e : Es) : E → E) (x - y)) = c • fun x => (e : E → E) (x - y) := rfl
    rw [this, fderiv_const_smul (hd e x)]
    rfl

/-- One ball contains the supports of a finite-dimensional space of test fields. -/
theorem glue_exists_radius (Es : Submodule ℝ (E → E)) [FiniteDimensional ℝ Es]
    (h : ∀ e ∈ Es, IsTestField univ e) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ e ∈ Es, IsTestField (ball 0 r) e := by
  let b := Module.finBasis ℝ Es
  have hb : ∀ i, ∃ r : ℝ, tsupport ((b i : Es) : E → E) ⊆ closedBall 0 r := fun i =>
    (h _ (b i).2).compact.isCompact.isBounded.subset_closedBall 0
  choose r hr using hb
  obtain ⟨M, hM⟩ := (Set.finite_range r).bddAbove
  have hM' : ∀ i, r i ≤ M := fun i => hM ⟨i, rfl⟩
  refine ⟨max M 0 + 1, by linarith [le_max_right M 0], fun e he => ?_⟩
  refine ⟨(h e he).smooth, (h e he).compact, ?_, (h e he).div_free⟩
  have h1 : tsupport e ⊆ closedBall 0 (max M 0) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hx'
    refine hx ?_
    have h2 : e = ∑ i, b.repr ⟨e, he⟩ i • ((b i : Es) : E → E) := by
      have h3 := congrArg Es.subtype (b.sum_repr ⟨e, he⟩)
      rw [map_sum] at h3
      exact h3.symm
    rw [h2, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h4 : ((b i : Es) : E → E) x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h5 => hx' ?_
      exact closedBall_subset_closedBall ((hM' i).trans (le_max_left _ _)) (hr i h5)
    rw [Pi.smul_apply, h4, smul_zero]
  exact h1.trans (closedBall_subset_ball (by linarith))

/-- A test field whose gradient vanishes almost everywhere is zero. -/
theorem glueWhole_eq_zero_of_grad {D : Set E} {φ : E → E} (h : IsTestField D φ)
    (h0 : grad φ =ᵐ[volume] 0) : φ = 0 := by
  have hc : ∀ i, Continuous fun x => fderiv ℝ φ x (ee i) := fun i =>
    (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : ∀ i, (fun x => fderiv ℝ φ x (ee i)) = fun _ => 0 := fun i => by
    refine (hc i).ae_eq_iff_eq volume continuous_const |>.1 ?_
    filter_upwards [h0] with x hx
    exact congrArg (fun z : G => z i) hx
  have h2 : ∀ x, fderiv ℝ φ x = 0 := fun x => by
    refine ContinuousLinearMap.coe_injective ?_
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_
    simpa [ee] using congrFun (h1 i) x
  have h3 : ∀ x y, φ x = φ y := fun x y =>
    is_const_of_fderiv_eq_zero (h.smooth.differentiable (by simp)) h2 x y
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport φ := by
    by_contra hne
    push Not at hne
    exact noncompact_univ E ((eq_univ_of_forall hne) ▸ h.compact.isCompact)
  funext x
  rw [h3 x z, image_eq_zero_of_notMem_tsupport hz, Pi.zero_apply]

/-- Translation of paths, a linear map that does not increase the norm. -/
theorem glueWhole_shiftPath (κ : ℝ) (y : E) :
    ∃ T : (Ico (0 : ℝ) 1 →ᵇ Xs univ) →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ Xs univ), (∀ V, ‖T V‖ ≤ ‖V‖) ∧
      ∀ V, ∀ t ∈ Ico (0 : ℝ) 1, ev κ (T V) t = glue_shiftX y (ev κ V t) := by
  obtain ⟨T, hT⟩ := glue_ev_comp κ (glue_shiftX y).toContinuousLinearMap
  refine ⟨T, fun V => glue_norm_le_of_ev (κ := κ) (norm_nonneg V) fun t ht => ?_, hT⟩
  rw [hT V t ht]
  exact ((glue_shiftX y).norm_map _).trans_le (glue_ev_norm_le κ V ht)

theorem glueWhole_shiftX_neg (y : E) (g : Xs univ) :
    glue_shiftX y (glue_shiftX (-y) g) = g :=
  Subtype.ext (glue_shift_neg y (g : L2G))

/-- The linearized equation at the center zero, translated to the center `y`. -/
theorem glueWhole_translate {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {CS : ℝ}
    {S' N' K'} (h' : IsStokesFlow CS univ vel S' N' K') {Q : L2G →L[ℝ] L2G →L[ℝ] L32}
    (hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h) {𝒰 z : ℝ → Xs univ} {g χ : Xs univ}
    (y : E) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : z t = g + S' t χ
      + glue_conv K' (fun s => (2 : ℝ) • Q (𝒰 s : L2G) (z s : L2G)) t) :
    glue_shiftX y (z t) = glue_shiftX y g + S' t (glue_shiftX y χ)
      + glue_conv K' (fun s => (2 : ℝ) • Q (glue_shift y (𝒰 s : L2G))
          ((glue_shiftX y (z s) : Xs univ) : L2G)) t := by
  rw [h, map_add, map_add, (glue_flow_shift hvel h' y).1 t ht.1]
  congr 1
  refine glue_conv_map (glue_shiftX y) ht.1 fun s hs => ?_
  rw [(glue_flow_shift hvel h' y).2 (t - s) (sub_pos.2 hs.2), map_smul, glue_shiftX_coe,
    glue_Q_shift hvel hQ]

/-- The cited right inverse, as an integral equation at every center. -/
theorem glue_exists_inverse (hAB3 : AlpogeBuckmaster_4_3) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {CS : ℝ} {S' N' K'} (h' : IsStokesFlow CS univ vel S' N' K')
    {Q : L2G →L[ℝ] L2G →L[ℝ] L32} (hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h)
    {P : Profile} {𝒰 : ℝ → Xs univ} (hU : IsProfilePath P vel 𝒰) :
    ∃ (κ : ℝ) (Es : Submodule ℝ (E → E)) (J : Es →ₗ[ℝ] Xs univ) (Cz R₀ : ℝ), 0 < κ ∧
      κ < 1 / 4 ∧ FiniteDimensional ℝ Es ∧ 1 ≤ R₀ ∧ Function.Injective J ∧
      glue_Inverse Q Cz κ R₀ S' K' 𝒰 Es J := by
  obtain ⟨κ, Es, C, R, hκ, hκ1, hfin, hEs, hR⟩ := hAB3 P vel 𝒰 hvel hU
  obtain ⟨r, hr, hr'⟩ := glue_exists_radius Es hEs
  obtain ⟨J, hJ⟩ := glue_exists_gradMap Es 0 univ fun e => by simpa using hEs e e.2
  have hJ' : ∀ e : Es, ⇑(J e : L2G) =ᵐ[volume] grad e := fun e => by simpa using hJ e
  have hUc : ContinuousOn (fun t => ((𝒰 t : Xs univ) : L2G)) (Ico 0 1) :=
    continuous_subtypeVal.comp_continuousOn hU.cont
  refine ⟨κ, Es, J, max C 0, 2 * r, hκ, hκ1, hfin, by linarith, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero J).2 fun e he => Subtype.ext ?_
    refine glueWhole_eq_zero_of_grad (hEs e e.2) ((hJ' e).symm.trans ?_)
    rw [he]
    exact Lp.coeFn_zero G 2 volume
  refine ⟨fun e => ?_, hJ', le_max_right _ _, fun y => ?_⟩
  · rw [mul_div_cancel_left₀ r two_ne_zero]
    exact hr' e e.2
  obtain ⟨T, hTn, hT⟩ := glueWhole_shiftPath κ y
  obtain ⟨T', hTn', hT'⟩ := glueWhole_shiftPath κ (-y)
  refine ⟨(LinearMap.id.prodMap T) ∘ₗ R ∘ₗ T', fun g => ?_⟩
  obtain ⟨χ, hχ, hm, hb1, hb2⟩ := hR (T' g)
  have hJχ : J (R (T' g)).1 = χ := glue_class_ext (hJ' _) hχ
  have hC : C * ‖T' g‖ ≤ max C 0 * ‖g‖ :=
    mul_le_mul (le_max_left _ _) (hTn' g) (norm_nonneg (T' g)) (le_max_right _ _)
  have hzc : ContinuousOn (fun t => ((ev κ (R (T' g)).2 t : Xs univ) : L2G)) (Ico 0 1) :=
    continuous_subtypeVal.comp_continuousOn (glue_ev_continuousOn κ _)
  have hmild := mild_of_onSpace hvel h' (r := fun t => ev κ (T' g) t)
    (v := fun t => ev κ (R (T' g)).2 t) (χ := χ)
    (f := fun s => (2 : ℝ) • Q (𝒰 s : L2G) ((ev κ (R (T' g)).2 s : Xs univ) : L2G))
    ((glue_Q_continuousOn hUc hzc).const_smul (2 : ℝ)) (fun s _ => ?_) hm
  · refine ⟨?_, (hTn _).trans (hb2.trans hC), fun t ht => ?_⟩
    · show ‖J (R (T' g)).1‖ ≤ _
      rw [hJχ]
      exact hb1.trans hC
    · show ev κ (T (R (T' g)).2) t = ev κ g t + S' t (glue_shiftX y (J (R (T' g)).1))
        + glue_conv K' (fun s => (2 : ℝ) • Q (glue_shift y (𝒰 s : L2G))
            ((ev κ (T (R (T' g)).2) s : Xs univ) : L2G)) t
      have h1 := glueWhole_translate hvel h' hQ (𝒰 := 𝒰)
        (z := fun s => ev κ (R (T' g)).2 s) y ht (hmild t ht)
      rw [hT' g t ht, glueWhole_shiftX_neg] at h1
      rw [hT _ t ht, hJχ, h1]
      congr 1
      refine glue_conv_congr (fun s hs => ?_) ht
      rw [hT _ s hs]
  · filter_upwards [Lp.coeFn_smul (2 : ℝ) (Q (𝒰 s : L2G)
      ((ev κ (R (T' g)).2 s : Xs univ) : L2G)), hQ (𝒰 s : L2G)
      ((ev κ (R (T' g)).2 s : Xs univ) : L2G)] with x h1 h2
    rw [h1, Pi.smul_apply, h2]

end NoSlip
