-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Vector calculus for the localized heat response

Curl, gradient and Laplacian as linear functions of the derivatives, the product rule for the
Laplacian, and the class of time dependent fields whose space derivatives are jointly
continuous.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The curl as a linear function of the derivative. -/
def pulse_curlL : (E →L[ℝ] E) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => WithLp.toLp 2 ![M (ee 1) 2 - M (ee 2) 1, M (ee 2) 0 - M (ee 0) 2,
        M (ee 0) 1 - M (ee 1) 0]
      map_add' := by
        intro M N; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c M; ext i; fin_cases i <;> simp <;> ring }

/-- The gradient as a linear function of the derivative. -/
def pulse_gradL : (E →L[ℝ] E) →L[ℝ] G :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => E)).symm : (Fin 3 → E) →L[ℝ] G) ∘L
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ E (ee i)

/-- The Laplacian as a linear function of the second derivative. -/
def pulse_lapL : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.apply ℝ E (ee i)) ∘L (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (ee i))

theorem pulse_curl_eq (u : E → E) (x : E) : curl u x = pulse_curlL (fderiv ℝ u x) := rfl

theorem pulse_grad_eq (u : E → E) (x : E) : grad u x = pulse_gradL (fderiv ℝ u x) := rfl

/-- The derivative of a directional derivative. -/
theorem pulse_fderiv_dir {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {u : E → H}
    (hu : ContDiff ℝ ∞ u) (v w x : E) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem pulse_contDiff_dir {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {u : E → H}
    (hu : ContDiff ℝ ∞ u) (v : E) : ContDiff ℝ ∞ (fun y => fderiv ℝ u y v) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pulse_symm {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {u : E → H}
    (hu : ContDiff ℝ ∞ u) (v w x : E) :
    fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
  (hu.contDiffAt.isSymmSndFDerivAt (by simp)) v w

theorem pulse_lap_eq {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    lap u x = pulse_lapL (fderiv ℝ (fderiv ℝ u) x) := by
  simp only [lap, pulse_lapL, pulse_fderiv_dir hu]
  simp

theorem pulse_contDiff_curl {u : E → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (curl u) :=
  pulse_curlL.contDiff.comp (hu.fderiv_right (m := ∞) (by simp))

theorem pulse_contDiff_grad {u : E → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (grad u) :=
  pulse_gradL.contDiff.comp (hu.fderiv_right (m := ∞) (by simp))

theorem pulse_contDiff_lap {u : E → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) := by
  unfold lap
  exact ContDiff.sum fun i _ => pulse_contDiff_dir (pulse_contDiff_dir hu _) _

theorem pulse_fderiv_curl {u : E → E} (hu : ContDiff ℝ ∞ u) (x v : E) :
    fderiv ℝ (curl u) x v = pulse_curlL (fderiv ℝ (fderiv ℝ u) x v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have : HasFDerivAt (curl u) (pulse_curlL ∘L fderiv ℝ (fderiv ℝ u) x) x :=
    pulse_curlL.hasFDerivAt.comp x hd.hasFDerivAt
  rw [this.fderiv]
  rfl

theorem pulse_contDiff_smul {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {η : E → ℝ}
    {u : E → H} (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun y => η y • u y) := hη.smul hu

/-- Directional derivatives commute with the curl. -/
theorem pulse_dir_curl {u : E → E} (hu : ContDiff ℝ ∞ u) (x v : E) :
    fderiv ℝ (curl u) x v = curl (fun y => fderiv ℝ u y v) x := by
  rw [pulse_fderiv_curl hu, pulse_curl_eq]
  congr 1
  ext1 w
  rw [pulse_fderiv_dir hu, pulse_symm hu]

theorem pulse_curl_add {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : E) :
    curl (fun y => u y + v y) x = curl u x + curl v x := by
  simp only [pulse_curl_eq]
  rw [fderiv_fun_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x), map_add]

theorem pulse_curl_sub {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : E) :
    curl (fun y => u y - v y) x = curl u x - curl v x := by
  simp only [pulse_curl_eq]
  rw [fderiv_fun_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x), map_sub]

theorem pulse_curl_smul {u : E → E} (hu : ContDiff ℝ ∞ u) (c : ℝ) (x : E) :
    curl (fun y => c • u y) x = c • curl u x := by
  simp only [pulse_curl_eq]
  rw [fderiv_fun_const_smul (hu.differentiable (by simp) x), map_smul]

theorem pulse_curl_sum {u : Fin 3 → E → E} (hu : ∀ i, ContDiff ℝ ∞ (u i)) (x : E) :
    curl (fun y => ∑ i, u i y) x = ∑ i, curl (u i) x := by
  simp only [pulse_curl_eq]
  rw [fderiv_fun_sum fun i _ => (hu i).differentiable (by simp) x, map_sum]

/-- The curl is solenoidal. -/
theorem pulse_divg_curl {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) : divg (curl u) x = 0 := by
  simp only [divg, pulse_fderiv_curl hu, Fin.sum_univ_three]
  have h1 := pulse_symm hu (ee 0) (ee 1) x
  have h2 := pulse_symm hu (ee 0) (ee 2) x
  have h3 := pulse_symm hu (ee 1) (ee 2) x
  simp only [pulse_curlL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  simp [h1, h2, h3]

/-- The Laplacian commutes with the curl. -/
theorem pulse_lap_curl {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    lap (curl u) x = curl (lap u) x := by
  have h1 : ∀ i, (fun y => fderiv ℝ (curl u) y (ee i)) = curl (fun y => fderiv ℝ u y (ee i)) :=
    fun i => funext fun y => pulse_dir_curl hu y _
  have h2 : lap u = fun y => ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (ee i)) y (ee i) := rfl
  rw [h2, pulse_curl_sum fun i => pulse_contDiff_dir (pulse_contDiff_dir hu _) _]
  simp only [lap, h1]
  exact Finset.sum_congr rfl fun i _ => pulse_dir_curl (pulse_contDiff_dir hu _) x _

/-- The lower order terms in the product rule for the Laplacian. -/
def pulse_low (η : E → ℝ) (u : E → E) (x : E) : E :=
  ∑ i, ((2 : ℝ) • (fderiv ℝ η x (ee i) • fderiv ℝ u x (ee i))
    + fderiv ℝ (fun y => fderiv ℝ η y (ee i)) x (ee i) • u x)

theorem pulse_dir_smul {η : E → ℝ} {u : E → E} (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u)
    (x v : E) : fderiv ℝ (fun y => η y • u y) x v = η x • fderiv ℝ u x v + fderiv ℝ η x v • u x := by
  rw [fderiv_fun_smul (hη.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  simp

theorem pulse_lap_smul {η : E → ℝ} {u : E → E} (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u)
    (x : E) : lap (fun y => η y • u y) x = η x • lap u x + pulse_low η u x := by
  simp only [lap, pulse_low, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ (fun y => η y • u y) y (ee i))
      = fun y => η y • fderiv ℝ u y (ee i) + fderiv ℝ η y (ee i) • u y :=
    funext fun y => pulse_dir_smul hη hu y _
  have h2 := pulse_contDiff_dir hη (ee i)
  have h3 := pulse_contDiff_dir hu (ee i)
  rw [h1, fderiv_fun_add ((pulse_contDiff_smul hη h3).differentiable (by simp) x)
    ((pulse_contDiff_smul h2 hu).differentiable (by simp) x)]
  change fderiv ℝ (fun y => η y • fderiv ℝ u y (ee i)) x (ee i)
    + fderiv ℝ (fun y => fderiv ℝ η y (ee i) • u y) x (ee i) = _
  rw [pulse_dir_smul hη h3, pulse_dir_smul h2 hu]
  module

theorem pulse_contDiff_low {η : E → ℝ} {u : E → E} (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (pulse_low η u) := by
  unfold pulse_low
  refine ContDiff.sum fun i _ => ?_
  exact (pulse_contDiff_smul contDiff_const
    (pulse_contDiff_smul (pulse_contDiff_dir hη _) (pulse_contDiff_dir hu _))).add
    (pulse_contDiff_smul (pulse_contDiff_dir (pulse_contDiff_dir hη _) _) hu)

/-- The residual of the truncated potential contains only lower order terms. -/
theorem pulse_residual {η : E → ℝ} {u : E → E} (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u)
    (x : E) : curl (fun y => η y • lap u y) x - lap (curl fun y => η y • u y) x
      = -curl (pulse_low η u) x := by
  rw [pulse_lap_curl (pulse_contDiff_smul hη hu),
    show lap (fun y => η y • u y) = fun y => η y • lap u y + pulse_low η u y from
      funext fun y => pulse_lap_smul hη hu y,
    pulse_curl_add (pulse_contDiff_smul hη (pulse_contDiff_lap hu)) (pulse_contDiff_low hη hu)]
  abel

/-! ### Joint continuity of the space derivatives -/

/-- The space derivatives of `F` up to order `n` exist and are jointly continuous. -/
def pulse_JC : ℕ → ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H], (ℝ → E → H) → Prop
  | 0, _, _, _, F => Continuous fun z : ℝ × E => F z.1 z.2
  | n + 1, _, _, _, F => (Continuous fun z : ℝ × E => F z.1 z.2) ∧
      (∀ s, Differentiable ℝ (F s)) ∧ pulse_JC n fun s => fderiv ℝ (F s)

section JC

variable {H H₁ H₂ : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H₁]
  [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

theorem pulse_JC_cont : ∀ {n : ℕ} {F : ℝ → E → H}, pulse_JC n F →
    Continuous fun z : ℝ × E => F z.1 z.2
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem pulse_JC_pred : ∀ {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : ℝ → E → H}, pulse_JC (n + 1) F → pulse_JC n F
  | 0, _, _, _, _, h => h.1
  | _ + 1, _, _, _, _, h => ⟨h.1, h.2.1, pulse_JC_pred h.2.2⟩

theorem pulse_JC_add : ∀ {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F F' : ℝ → E → H}, pulse_JC n F → pulse_JC n F' → pulse_JC n fun s x => F s x + F' s x
  | 0, _, _, _, _, _, h, h' => Continuous.add h h'
  | n + 1, _, _, _, F, F', h, h' => by
    refine ⟨h.1.add h'.1, fun s => (h.2.1 s).add (h'.2.1 s), ?_⟩
    have : (fun s => fderiv ℝ fun x => F s x + F' s x)
        = fun s x => fderiv ℝ (F s) x + fderiv ℝ (F' s) x := by
      funext s x
      exact fderiv_fun_add (h.2.1 s x) (h'.2.1 s x)
    rw [this]
    exact pulse_JC_add h.2.2 h'.2.2

theorem pulse_JC_bilin : ∀ {n : ℕ} {H H₁ H₂ : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (L : H₁ →L[ℝ] H →L[ℝ] H₂) {φ : E → H₁} {F : ℝ → E → H}, ContDiff ℝ ∞ φ → pulse_JC n F →
    pulse_JC n fun s x => L (φ x) (F s x)
  | 0, _, _, _, _, _, _, _, _, _, L, _, _, hφ, h =>
    (L.continuous.comp (hφ.continuous.comp continuous_snd)).clm_apply h
  | n + 1, _, _, _, _, _, _, _, _, _, L, φ, F, hφ, h => by
    refine ⟨(L.continuous.comp (hφ.continuous.comp continuous_snd)).clm_apply h.1, fun s x =>
      (L.hasFDerivAt_of_bilinear (hφ.differentiable (by simp) x).hasFDerivAt
        (h.2.1 s x).hasFDerivAt).differentiableAt, ?_⟩
    have : (fun s => fderiv ℝ fun x => L (φ x) (F s x))
        = fun s x => L.precompR E (φ x) (fderiv ℝ (F s) x)
          + L.precompL E (fderiv ℝ φ x) (F s x) := by
      funext s x
      exact (L.hasFDerivAt_of_bilinear (hφ.differentiable (by simp) x).hasFDerivAt
        (h.2.1 s x).hasFDerivAt).fderiv
    rw [this]
    exact pulse_JC_add (pulse_JC_bilin _ hφ h.2.2)
      (pulse_JC_bilin _ (hφ.fderiv_right (m := ∞) (by simp)) (pulse_JC_pred h))

theorem pulse_JC_clm {n : ℕ} (L : H →L[ℝ] H₁) {F : ℝ → E → H} (h : pulse_JC n F) :
    pulse_JC n fun s x => L (F s x) :=
  pulse_JC_bilin (ContinuousLinearMap.id ℝ (H →L[ℝ] H₁)) (φ := fun _ => L) contDiff_const h

theorem pulse_JC_smul {n : ℕ} {η : E → ℝ} (hη : ContDiff ℝ ∞ η) {F : ℝ → E → H}
    (h : pulse_JC n F) : pulse_JC n fun s x => η x • F s x :=
  pulse_JC_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hη h

theorem pulse_JC_curl {n : ℕ} {F : ℝ → E → E} (h : pulse_JC (n + 1) F) :
    pulse_JC n fun s => curl (F s) := pulse_JC_clm pulse_curlL h.2.2

theorem pulse_JC_grad {n : ℕ} {F : ℝ → E → E} (h : pulse_JC (n + 1) F) :
    pulse_JC n fun s => grad (F s) := pulse_JC_clm pulse_gradL h.2.2

theorem pulse_JC_lap {n : ℕ} {F : ℝ → E → E} (hF : ∀ s, ContDiff ℝ ∞ (F s))
    (h : pulse_JC (n + 2) F) : pulse_JC n fun s => lap (F s) := by
  have : (fun s => lap (F s)) = fun s x => pulse_lapL (fderiv ℝ (fderiv ℝ (F s)) x) :=
    funext fun s => funext fun x => pulse_lap_eq (hF s) x
  rw [this]
  exact pulse_JC_clm pulse_lapL h.2.2.2.2

/-- Joint continuity in the form of the iterated derivatives. -/
theorem pulse_JC_of_joint : ∀ (n : ℕ) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : ℝ → E → H}, (∀ s, ContDiff ℝ ∞ (F s)) →
    (∀ m : ℕ, Continuous fun z : ℝ × E => iteratedFDeriv ℝ m (F z.1) z.2) → pulse_JC n F := by
  have key : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {F : ℝ → E → H},
      (∀ m : ℕ, Continuous fun z : ℝ × E => iteratedFDeriv ℝ m (F z.1) z.2) →
      Continuous fun z : ℝ × E => F z.1 z.2 := by
    intro H _ _ F h
    have h0 := (continuousMultilinearCurryFin0 ℝ E H).continuous.comp (h 0)
    refine h0.congr fun z => ?_
    simp [iteratedFDeriv_zero_eq_comp]
  intro n
  induction n with
  | zero => intro H _ _ F _ h; exact key h
  | succ n ih =>
    intro H _ _ F hF h
    refine ⟨key h, fun s => (hF s).differentiable (by simp),
      ih (fun s => (hF s).fderiv_right (m := ∞) (by simp)) fun m => ?_⟩
    have h1 := (continuousMultilinearCurryRightEquiv' ℝ m E H).continuous.comp (h (m + 1))
    refine h1.congr fun z => ?_
    simp [iteratedFDeriv_succ_eq_comp_right]

end JC

end NoSlip
