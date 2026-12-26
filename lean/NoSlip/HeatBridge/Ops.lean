-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential

/-!
# Vector calculus as linear maps of the derivative

The curl, the gradient, the divergence and the Laplacian are continuous linear maps applied
to the first or second derivative. This gives smoothness, linearity and pointwise bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The curl as a linear function of the derivative. -/
def bridge_curlL : (E →L[ℝ] E) →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun L : E →L[ℝ] E => WithLp.toLp 2 ![L (ee 1) 2 - L (ee 2) 1,
      L (ee 2) 0 - L (ee 0) 2, L (ee 0) 1 - L (ee 1) 0]
    map_add' := by
      intro L M; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c L; ext i; fin_cases i <;> simp <;> ring }

/-- The gradient as a linear function of the derivative. -/
def bridge_gradL : (E →L[ℝ] E) →L[ℝ] G :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ E (ee i)

/-- The Laplacian as a linear function of the second derivative. -/
def bridge_lapL : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.apply ℝ E (ee i)) ∘L (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (ee i))

theorem bridge_lapL_apply (L : E →L[ℝ] E →L[ℝ] E) : bridge_lapL L = ∑ i, L (ee i) (ee i) := by
  simp [bridge_lapL]

theorem bridge_curl_eq (u : E → E) (x : E) : curl u x = bridge_curlL (fderiv ℝ u x) := rfl

theorem bridge_grad_eq (u : E → E) (x : E) : grad u x = bridge_gradL (fderiv ℝ u x) := rfl

theorem bridge_smooth_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fderiv ℝ u) :=
  hu.fderiv_right (m := ∞) (by simp)

theorem bridge_smooth_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (hu : ContDiff ℝ ∞ u) : Differentiable ℝ u := hu.differentiable (by simp)

/-- The partial derivative of a smooth map in a fixed direction is smooth. -/
theorem bridge_smooth_partial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (hu : ContDiff ℝ ∞ u) (v : E) : ContDiff ℝ ∞ (fun y => fderiv ℝ u y v) :=
  (bridge_smooth_fderiv hu).clm_apply contDiff_const

theorem bridge_partial_partial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (hu : ContDiff ℝ ∞ u) (v w : E) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  rw [fderiv_clm_apply (bridge_smooth_diff (bridge_smooth_fderiv hu) x) (by fun_prop)]
  simp

/-- Partial derivatives of a smooth map commute. -/
theorem bridge_partial_comm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
    (hu : ContDiff ℝ ∞ u) (v w : E) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w = fderiv ℝ (fun y => fderiv ℝ u y w) x v := by
  rw [bridge_partial_partial hu, bridge_partial_partial hu]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) w v

theorem bridge_lap_eq {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    lap u x = bridge_lapL (fderiv ℝ (fderiv ℝ u) x) := by
  rw [bridge_lapL_apply]
  exact Finset.sum_congr rfl fun i _ => bridge_partial_partial hu _ _ x

theorem bridge_curl_smooth {u : E → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (curl u) :=
  bridge_curlL.contDiff.comp (bridge_smooth_fderiv hu)

theorem bridge_grad_smooth {u : E → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (grad u) :=
  bridge_gradL.contDiff.comp (bridge_smooth_fderiv hu)

theorem bridge_lap_smooth {u : E → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) := by
  rw [show lap u = fun x => bridge_lapL (fderiv ℝ (fderiv ℝ u) x) from
    funext (bridge_lap_eq hu)]
  exact bridge_lapL.contDiff.comp (bridge_smooth_fderiv (bridge_smooth_fderiv hu))

theorem bridge_curl_sub {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : E) :
    curl (fun y => u y - v y) x = curl u x - curl v x := by
  rw [bridge_curl_eq, bridge_curl_eq, bridge_curl_eq,
    fderiv_fun_sub (bridge_smooth_diff hu x) (bridge_smooth_diff hv x), map_sub]

theorem bridge_grad_sub {u v : E → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : E) :
    grad (fun y => u y - v y) x = grad u x - grad v x := by
  rw [bridge_grad_eq, bridge_grad_eq, bridge_grad_eq,
    fderiv_fun_sub (bridge_smooth_diff hu x) (bridge_smooth_diff hv x), map_sub]

theorem bridge_fderiv_clm {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F') {f : E → F}
    (hf : ContDiff ℝ ∞ f) (x w : E) : fderiv ℝ (fun y => L (f y)) x w = L (fderiv ℝ f x w) := by
  have h := (L.hasFDerivAt.comp x (bridge_smooth_diff hf x).hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[ℝ] F' => T w) h

theorem bridge_fderiv_diff {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x w : E) :
    fderiv ℝ (fun y => f y - g y) x w = fderiv ℝ f x w - fderiv ℝ g x w := by
  rw [fderiv_fun_sub (bridge_smooth_diff hf x) (bridge_smooth_diff hg x)]
  rfl

/-- The divergence of a curl is zero. -/
theorem bridge_divg_curl {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) : divg (curl u) x = 0 := by
  have hc : ∀ (j : Fin 3) (v : E), ContDiff ℝ ∞ (fun y => fderiv ℝ u y v j) :=
    fun j v => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (bridge_smooth_partial hu v)
  have hp : ∀ (j : Fin 3) (v w : E), fderiv ℝ (fun y => fderiv ℝ u y v j) x w
      = fderiv ℝ (fun y => fderiv ℝ u y v) x w j := fun j v w =>
    bridge_fderiv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) (bridge_smooth_partial hu v) x w
  have hk : ∀ (i : Fin 3) (w : E), fderiv ℝ (curl u) x w i
      = fderiv ℝ (fun y => curl u y i) x w := fun i w =>
    (bridge_fderiv_clm (EuclideanSpace.proj (𝕜 := ℝ) i) (bridge_curl_smooth hu) x w).symm
  have h0 : fderiv ℝ (fun y => curl u y 0) x (ee 0) = _ :=
    bridge_fderiv_diff (hc 2 (ee 1)) (hc 1 (ee 2)) x (ee 0)
  have h1 : fderiv ℝ (fun y => curl u y 1) x (ee 1) = _ :=
    bridge_fderiv_diff (hc 0 (ee 2)) (hc 2 (ee 0)) x (ee 1)
  have h2 : fderiv ℝ (fun y => curl u y 2) x (ee 2) = _ :=
    bridge_fderiv_diff (hc 1 (ee 0)) (hc 0 (ee 1)) x (ee 2)
  simp only [divg, Fin.sum_univ_three, hk]
  rw [h0, h1, h2]
  simp only [hp]
  rw [bridge_partial_comm hu (ee 1) (ee 0), bridge_partial_comm hu (ee 2) (ee 0),
    bridge_partial_comm hu (ee 2) (ee 1)]
  ring

/-- The Laplacian of the derivative of a smooth field in a fixed direction. -/
theorem bridge_lap_partial {u : E → E} (hu : ContDiff ℝ ∞ u) (v : E) (x : E) :
    lap (fun y => fderiv ℝ u y v) x = fderiv ℝ (lap u) x v := by
  have h1 : ∀ i, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z v) y (ee i)) x (ee i)
      = fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (ee i)) y (ee i)) x v := fun i => by
    rw [show (fun y => fderiv ℝ (fun z => fderiv ℝ u z v) y (ee i))
      = fun y => fderiv ℝ (fun z => fderiv ℝ u z (ee i)) y v from
        funext fun y => bridge_partial_comm hu v (ee i) y]
    exact bridge_partial_comm (bridge_smooth_partial hu (ee i)) v (ee i) x
  have h2 : lap u = fun y => ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (ee i)) y (ee i) := rfl
  rw [h2, fderiv_fun_sum fun i _ => bridge_smooth_diff
    (bridge_smooth_partial (bridge_smooth_partial hu (ee i)) (ee i)) x]
  simp only [lap, h1]
  simp

/-- The Laplacian and the curl commute on smooth fields. -/
theorem bridge_lap_curl {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    lap (curl u) x = curl (lap u) x := by
  have hs : ∀ j, ContDiff ℝ ∞ (fun y => fderiv ℝ u y (ee j)) := fun j =>
    bridge_smooth_partial hu (ee j)
  have h : ∀ (f : E → E), ContDiff ℝ ∞ f → ∀ i, lap f x i
      = ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun z => f z i) y (ee j)) x (ee j) := by
    intro f hf i
    have e1 : ∀ j y, fderiv ℝ (fun z => f z i) y (ee j) = fderiv ℝ f y (ee j) i := fun j y =>
      bridge_fderiv_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hf y (ee j)
    simp only [e1]
    have e2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ f y (ee j) i) x (ee j)
        = fderiv ℝ (fun y => fderiv ℝ f y (ee j)) x (ee j) i := fun j =>
      bridge_fderiv_clm (EuclideanSpace.proj (𝕜 := ℝ) i) (bridge_smooth_partial hf (ee j)) x (ee j)
    simp only [e2, lap]
    simp
  have hp : ∀ (i : Fin 3) (v : E), ContDiff ℝ ∞ (fun y => fderiv ℝ u y v i) :=
    fun i v => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (bridge_smooth_partial hu v)
  have key : ∀ (i j k l : Fin 3), ∑ m, fderiv ℝ (fun y => fderiv ℝ (fun z =>
      fderiv ℝ u z (ee i) j - fderiv ℝ u z (ee k) l) y (ee m)) x (ee m)
      = fderiv ℝ (lap u) x (ee i) j - fderiv ℝ (lap u) x (ee k) l := by
    intro i j k l
    rw [← bridge_lap_partial hu, ← bridge_lap_partial hu, h _ (hs i), h _ (hs k),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [bridge_fderiv_diff (hp j (ee i)) (hp l (ee k))]
    exact bridge_fderiv_diff (bridge_smooth_partial (hp j (ee i)) (ee m))
      (bridge_smooth_partial (hp l (ee k)) (ee m)) x (ee m)
  ext i
  rw [h _ (bridge_curl_smooth hu)]
  fin_cases i
  · exact key 1 2 2 1
  · exact key 2 0 0 2
  · exact key 0 1 1 0

end NoSlip
