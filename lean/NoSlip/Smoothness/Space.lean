-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Smoothness.Slices

/-!
# Elements of the energy space of a domain

They are limits of solenoidal test fields. So they vanish off the domain together with their
velocity, their gradient part is the weak gradient of the velocity, and it has trace zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

instance smoothness_holder_six : ENNReal.HolderConjugate 6 (6 / 5) := by
  rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by simp) (by simp)]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

instance smoothness_holder_three_six : ENNReal.HolderTriple 3 6 2 := by
  rw [ENNReal.holderTriple_iff]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

instance smoothness_fact_six_fifths : Fact ((1 : ℝ≥0∞) ≤ 6 / 5) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

instance smoothness_fact_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

theorem smoothness_grad_apply (φ : E → E) (x : E) (i : Fin 3) :
    grad φ x i = fderiv ℝ φ x (ee i) := rfl

theorem smoothness_grad_continuous {φ : E → E} (hφ : ContDiff ℝ ∞ φ) : Continuous (grad φ) := by
  unfold grad
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem smoothness_grad_support {φ : E → E} {x : E} (hx : x ∉ tsupport φ) : grad φ x = 0 := by
  have h : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  ext i : 1
  rw [smoothness_grad_apply, h]
  rfl

theorem smoothness_grad_hasCompactSupport {φ : E → E} (hφ : HasCompactSupport φ) :
    HasCompactSupport (grad φ) :=
  HasCompactSupport.intro hφ.isCompact fun _ hx => smoothness_grad_support hx

/-- The solenoidal test fields are closed under linear combinations. -/
theorem smoothness_test_add_smul {D : Set E} {φ ψ : E → E} (hφ : IsTestField D φ)
    (hψ : IsTestField D ψ) (c : ℝ) : IsTestField D (fun x => φ x + c • ψ x) ∧
      ∀ x, grad (fun x => φ x + c • ψ x) x = grad φ x + c • grad ψ x := by
  have hd : ∀ x, fderiv ℝ (fun x => φ x + c • ψ x) x = fderiv ℝ φ x + c • fderiv ℝ ψ x := by
    intro x
    have h1 : DifferentiableAt ℝ φ x := hφ.smooth.differentiable (by simp) x
    have h2 : DifferentiableAt ℝ ψ x := hψ.smooth.differentiable (by simp) x
    exact (h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul c)).fderiv
  have hsub : tsupport (fun x => φ x + c • ψ x) ⊆ tsupport φ ∪ tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport φ).union (isClosed_tsupport ψ))
    intro x hx
    by_contra h
    rw [mem_union, not_or] at h
    apply hx
    simp only [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2,
      smul_zero, add_zero]
  refine ⟨⟨hφ.smooth.add (hψ.smooth.const_smul c), ?_, ?_, ?_⟩, ?_⟩
  · exact (hφ.compact.isCompact.union hψ.compact.isCompact).of_isClosed_subset
      (isClosed_tsupport _) hsub
  · exact hsub.trans (union_subset hφ.support hψ.support)
  · intro x
    have h1 := hφ.div_free x
    have h2 := hψ.div_free x
    unfold divg at *
    simp only [hd, add_apply, smul_apply, PiLp.add_apply,
      PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, h1, h2, smul_zero, add_zero]
  · intro x
    ext i : 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smoothness_grad_apply, hd,
      add_apply, smul_apply]

/-- An element of the energy space is a limit of gradients of solenoidal test fields. -/
theorem smoothness_exists_seq {D : Set E} {g : L2G} (hg : g ∈ Xs D) :
    ∃ (φ : ℕ → E → E) (h : ℕ → L2G), (∀ n, IsTestField D (φ n)) ∧
      (∀ n, ⇑(h n) =ᵐ[volume] grad (φ n)) ∧ Tendsto h atTop (𝓝 g) := by
  have hspan : ∀ h ∈ Submodule.span ℝ {g : L2G | ∃ φ, IsTestField D φ ∧ ⇑g =ᵐ[volume] grad φ},
      ∃ φ, IsTestField D φ ∧ ⇑h =ᵐ[volume] grad φ := by
    have h0 : IsTestField D (fun _ => (0 : E)) := by
      refine ⟨contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
      · have : tsupport (fun _ : E => (0 : E)) = ∅ := by
          rw [tsupport_eq_empty_iff]; rfl
        rw [this]; exact empty_subset _
      · intro x; simp [divg]
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      refine ⟨_, h0, ?_⟩
      filter_upwards [Lp.coeFn_zero G 2 (volume : Measure E)] with x hx
      rw [hx]
      ext i : 1
      simp [smoothness_grad_apply]
    | add x y _ _ hx hy =>
      obtain ⟨φ, hφ, h1⟩ := hx
      obtain ⟨ψ, hψ, h2⟩ := hy
      obtain ⟨h3, h4⟩ := smoothness_test_add_smul hφ hψ 1
      refine ⟨_, h3, ?_⟩
      filter_upwards [Lp.coeFn_add x y, h1, h2] with z a1 a2 a3
      rw [a1, Pi.add_apply, a2, a3, h4, one_smul]
    | smul c x _ hx =>
      obtain ⟨φ, hφ, h1⟩ := hx
      obtain ⟨h3, h4⟩ := smoothness_test_add_smul h0 hφ c
      refine ⟨_, h3, ?_⟩
      filter_upwards [Lp.coeFn_smul c x, h1] with z a1 a2
      rw [a1, Pi.smul_apply, a2, h4]
      have : grad (fun _ => (0 : E)) z = 0 := by
        ext i : 1
        simp [smoothness_grad_apply]
      rw [this, zero_add]
  have hg' : g ∈ closure ((Submodule.span ℝ
      {g : L2G | ∃ φ, IsTestField D φ ∧ ⇑g =ᵐ[volume] grad φ} : Submodule ℝ L2G) : Set L2G) := hg
  obtain ⟨h, hh, hlim⟩ := mem_closure_iff_seq_limit.1 hg'
  choose φ hφ hφ' using fun n => hspan (h n) (hh n)
  exact ⟨φ, h, hφ, hφ', hlim⟩

/-- Approximation of an element of the energy space and of its velocity, in norm and almost
everywhere. -/
theorem smoothness_approx {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {g : L2G}
    (hg : g ∈ Xs D) : ∃ (φ : ℕ → E → E) (h : ℕ → L2G), (∀ n, IsTestField D (φ n)) ∧
      (∀ n, ⇑(h n) =ᵐ[volume] grad (φ n)) ∧ (∀ n, ⇑(vel (h n)) =ᵐ[volume] φ n) ∧
      Tendsto h atTop (𝓝 g) ∧ Tendsto (fun n => vel (h n)) atTop (𝓝 (vel g)) ∧
      (∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => grad (φ n) x) atTop (𝓝 (g x))) ∧
      ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => φ n x) atTop (𝓝 (vel g x)) := by
  obtain ⟨φ, h, hφ, hh, hlim⟩ := smoothness_exists_seq hg
  have hv : ∀ n, ⇑(vel (h n)) =ᵐ[volume] φ n := fun n =>
    hvel.1 (φ n) ⟨(hφ n).smooth, (hφ n).compact, subset_univ _, (hφ n).div_free⟩ (h n) (hh n)
  have hvlim : Tendsto (fun n => vel (h n)) atTop (𝓝 (vel g)) :=
    (vel.continuous.tendsto g).comp hlim
  obtain ⟨n₁, hn₁, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hvlim' : Tendsto (fun k => vel (h (n₁ k))) atTop (𝓝 (vel g)) :=
    hvlim.comp hn₁.tendsto_atTop
  obtain ⟨n₂, hn₂, h2⟩ := (tendstoInMeasure_of_tendsto_Lp hvlim').exists_seq_tendsto_ae
  refine ⟨fun k => φ (n₁ (n₂ k)), fun k => h (n₁ (n₂ k)), fun k => hφ _, fun k => hh _,
    fun k => hv _, hlim.comp (hn₁.tendsto_atTop.comp hn₂.tendsto_atTop),
    hvlim'.comp hn₂.tendsto_atTop, ?_, ?_⟩
  · filter_upwards [h1, ae_all_iff.2 hh] with x hx hx'
    simp only [← hx']
    exact hx.comp hn₂.tendsto_atTop
  · filter_upwards [h2, ae_all_iff.2 hv] with x hx hx'
    simp only [← hx']
    exact hx

/-- An element of the energy space and its velocity vanish off the domain. -/
theorem smoothness_vanish {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {g : L2G}
    (hg : g ∈ Xs D) : ∀ᵐ x ∂(volume : Measure E), x ∉ D → g x = 0 ∧ vel g x = 0 := by
  obtain ⟨φ, h, hφ, -, -, -, -, h1, h2⟩ := smoothness_approx hvel hg
  filter_upwards [h1, h2] with x h1 h2 hx
  have hn : ∀ n, x ∉ tsupport (φ n) := fun n hn => hx ((hφ n).support hn)
  constructor
  · refine tendsto_nhds_unique h1 ?_
    simp only [fun n => smoothness_grad_support (hn n)]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique h2 ?_
    simp only [fun n => image_eq_zero_of_notMem_tsupport (hn n)]
    exact tendsto_const_nhds

/-- The matrix trace of an element of the energy space, the divergence, is zero almost everywhere. -/
theorem smoothness_trace {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {g : L2G}
    (hg : g ∈ Xs D) : ∀ᵐ x ∂(volume : Measure E), ∑ i, g x i i = 0 := by
  obtain ⟨φ, h, hφ, -, -, -, -, h1, -⟩ := smoothness_approx hvel hg
  filter_upwards [h1] with x h1
  have hc : Continuous fun a : G => ∑ i, a i i := by fun_prop
  refine tendsto_nhds_unique ((hc.tendsto _).comp h1) ?_
  have : (fun a : G => ∑ i, a i i) ∘ (fun n => grad (φ n) x) = fun _ => 0 := by
    funext n
    exact (hφ n).div_free x
  rw [this]
  exact tendsto_const_nhds

/-- The inner product as a bilinear map. -/
def smoothness_inner : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

theorem smoothness_inner_apply (a e : E) : smoothness_inner a e = inner ℝ a e := rfl

/-- The pairing of a component of a gradient with a vector. -/
def smoothness_comp (i : Fin 3) : G →L[ℝ] E →L[ℝ] ℝ :=
  smoothness_inner.comp (PiLp.proj 2 (fun _ : Fin 3 => E) i)

theorem smoothness_comp_apply (i : Fin 3) (a : G) (e : E) :
    smoothness_comp i a e = inner ℝ (a i) e := rfl

/-- Integration by parts for smooth fields with compact support. -/
theorem smoothness_parts {φ η : E → E} (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (e : E) :
    ∫ x, inner ℝ (fderiv ℝ φ x e) (η x) = - ∫ x, inner ℝ (φ x) (fderiv ℝ η x e) := by
  have hη' : HasCompactSupport fun x => fderiv ℝ η x e := hc.fderiv_apply ℝ e
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := (volume : Measure E))
    (f := φ) (g := η) (v := e) (B := smoothness_inner)
    (smoothness_integrable_bilin isOpen_univ _
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn hη.continuous hc
      (subset_univ _))
    (smoothness_integrable_bilin isOpen_univ _ hφ.continuous.continuousOn
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) hη' (subset_univ _))
    (smoothness_integrable_bilin isOpen_univ _ hφ.continuous.continuousOn hη.continuous hc
      (subset_univ _))
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hη.differentiable (by simp) x)
  simp only [smoothness_inner_apply] at h
  rw [h, neg_neg]

/-- An element of the energy space is the weak gradient of its velocity on three-space. -/
theorem smoothness_weak_grad {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {g : L2G}
    (hg : g ∈ Xs D) (i : Fin 3) {η : E → E} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∫ x, inner ℝ (g x i) (η x) = - ∫ x, inner ℝ (vel g x) (fderiv ℝ η x (ee i)) := by
  obtain ⟨φ, h, hφ, hh, hv, h1, h2, -, -⟩ := smoothness_approx hvel hg
  have hη' : HasCompactSupport fun x => fderiv ℝ η x (ee i) := hc.fderiv_apply ℝ (ee i)
  have hηc : Continuous fun x => fderiv ℝ η x (ee i) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  set a : Lp E 2 (volume : Measure E) := (hη.continuous.memLp_of_hasCompactSupport hc).toLp with ha
  set b : Lp E (6 / 5) (volume : Measure E) := (hηc.memLp_of_hasCompactSupport hη').toLp with hb
  have ha' : ⇑a =ᵐ[volume] η := MemLp.coeFn_toLp _
  have hb' : ⇑b =ᵐ[volume] fun x => fderiv ℝ η x (ee i) := MemLp.coeFn_toLp _
  have A : ∀ k : L2G, (smoothness_comp i).lpPairing volume 2 2 k a
      = ∫ x, inner ℝ (k x i) (η x) := by
    intro k
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ha'] with x hx
    rw [hx, smoothness_comp_apply]
  have B : ∀ k : L6, smoothness_inner.lpPairing volume 6 (6 / 5) k b
      = ∫ x, inner ℝ (k x) (fderiv ℝ η x (ee i)) := by
    intro k
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hb'] with x hx
    rw [hx, smoothness_inner_apply]
  have hA : Tendsto (fun n => (smoothness_comp i).lpPairing volume 2 2 (h n) a) atTop
      (𝓝 ((smoothness_comp i).lpPairing volume 2 2 g a)) :=
    ((((smoothness_comp i).lpPairing volume 2 2).flip a).continuous.tendsto g).comp h1
  have hB : Tendsto (fun n => -smoothness_inner.lpPairing volume 6 (6 / 5)
      (vel (h n)) b) atTop
      (𝓝 (-smoothness_inner.lpPairing volume 6 (6 / 5) (vel g) b)) :=
    (((smoothness_inner.lpPairing volume 6 (6 / 5)).flip b).continuous.tendsto _
      |>.comp h2).neg
  rw [← A, ← B]
  refine tendsto_nhds_unique hA (hB.congr fun n => ?_)
  rw [A, B]
  have e1 : ∫ x, inner ℝ (h n x i) (η x) = ∫ x, inner ℝ (fderiv ℝ (φ n) x (ee i)) (η x) := by
    refine integral_congr_ae ?_
    filter_upwards [hh n] with x hx
    rw [hx, smoothness_grad_apply]
  have e2 : ∫ x, inner ℝ (vel (h n) x) (fderiv ℝ η x (ee i))
      = ∫ x, inner ℝ (φ n x) (fderiv ℝ η x (ee i)) := by
    refine integral_congr_ae ?_
    filter_upwards [hv n] with x hx
    rw [hx]
  rw [e1, e2, smoothness_parts (hφ n).smooth hη hc]

end NoSlip
