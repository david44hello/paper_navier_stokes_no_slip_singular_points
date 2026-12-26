-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Flow.Basic

/-!
# The graph of the gradient on the test fields of an open set, and its closure
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {D : Set E} {φ ψ : E → E}

/-- The test fields of `D` as a linear space. -/
def flow_tests (D : Set E) : Submodule ℝ (E → E) where
  carrier := {φ | IsTestField D φ}
  add_mem' := flow_test_add
  zero_mem' := flow_test_zero
  smul_mem' c _ h := flow_test_smul h c

/-- A test field as an element of `L^p`. -/
def flow_vecL (D : Set E) (p : ℝ≥0∞) : flow_tests D →ₗ[ℝ] Lp E p (volume : Measure E) where
  toFun φ := (flow_memLp_test φ.2 p).toLp φ.1
  map_add' φ ψ := MemLp.toLp_add (flow_memLp_test φ.2 p) (flow_memLp_test ψ.2 p)
  map_smul' c φ := MemLp.toLp_const_smul c (flow_memLp_test φ.2 p)

/-- The gradient of a test field as an element of `L²`. -/
def flow_gradL (D : Set E) : flow_tests D →ₗ[ℝ] L2G where
  toFun φ := (flow_memLp_grad φ.2 2).toLp (grad φ.1)
  map_add' φ ψ := by
    rw [← MemLp.toLp_add (flow_memLp_grad φ.2 2) (flow_memLp_grad ψ.2 2)]
    exact MemLp.toLp_congr _ _ (.of_forall fun x =>
      congrFun (flow_grad_add φ.2.smooth ψ.2.smooth) x)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (flow_memLp_grad φ.2 2)]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => congrFun (flow_grad_smul φ.2.smooth c) x)

theorem flow_vecL_coe (p : ℝ≥0∞) (φ : flow_tests D) : ⇑(flow_vecL D p φ) =ᵐ[volume] φ.1 :=
  (flow_memLp_test φ.2 p).coeFn_toLp

theorem flow_gradL_coe (φ : flow_tests D) : ⇑(flow_gradL D φ) =ᵐ[volume] grad φ.1 :=
  (flow_memLp_grad φ.2 2).coeFn_toLp

theorem flow_vecL_eq {p : ℝ≥0∞} (hφ : IsTestField D φ) {a : Lp E p (volume : Measure E)}
    (ha : ⇑a =ᵐ[volume] φ) : flow_vecL D p ⟨φ, hφ⟩ = a :=
  Lp.ext ((flow_vecL_coe p ⟨φ, hφ⟩).trans ha.symm)

theorem flow_gradL_eq (hφ : IsTestField D φ) {g : L2G} (hg : ⇑g =ᵐ[volume] grad φ) :
    flow_gradL D ⟨φ, hφ⟩ = g :=
  Lp.ext ((flow_gradL_coe ⟨φ, hφ⟩).trans hg.symm)

theorem flow_Xs_eq (D : Set E) : Xs D = (LinearMap.range (flow_gradL D)).topologicalClosure := by
  have h : {g : L2G | ∃ φ, IsTestField D φ ∧ ⇑g =ᵐ[volume] grad φ}
      = (LinearMap.range (flow_gradL D) : Set L2G) := by
    ext g
    constructor
    · rintro ⟨φ, hφ, hg⟩
      exact ⟨⟨φ, hφ⟩, flow_gradL_eq hφ hg⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨φ.1, φ.2, flow_gradL_coe φ⟩
  rw [Xs, h, Submodule.span_eq]

theorem flow_gradL_mem (φ : flow_tests D) : flow_gradL D φ ∈ Xs D := by
  rw [flow_Xs_eq]
  exact Submodule.le_topologicalClosure _ ⟨φ, rfl⟩

theorem flow_mem_Xs (hφ : IsTestField D φ) {g : L2G} (hg : ⇑g =ᵐ[volume] grad φ) : g ∈ Xs D :=
  flow_gradL_eq hφ hg ▸ flow_gradL_mem _

/-- The gradient of a test field as an element of the energy space. -/
def flow_gradX (D : Set E) : flow_tests D →ₗ[ℝ] Xs D :=
  (flow_gradL D).codRestrict (Xs D) flow_gradL_mem

theorem flow_gradX_coe (φ : flow_tests D) : ((flow_gradX D φ : Xs D) : L2G) = flow_gradL D φ := rfl

theorem flow_gradX_dense (D : Set E) : DenseRange (flow_gradX D) := by
  rw [DenseRange, Subtype.dense_iff]
  intro g hg
  rw [flow_Xs_eq] at hg
  refine closure_mono ?_ hg
  rintro _ ⟨φ, rfl⟩
  exact ⟨flow_gradX D φ, ⟨φ, rfl⟩, rfl⟩

/-- The graph of the gradient on test fields. -/
def flow_pair (D : Set E) : flow_tests D →ₗ[ℝ] WithLp 2 (L2 × L2G) :=
  (WithLp.linearEquiv 2 ℝ (L2 × L2G)).symm.toLinearMap ∘ₗ
    (flow_vecL D 2).prod (flow_gradL D)

theorem flow_pair_apply (φ : flow_tests D) :
    flow_pair D φ = WithLp.toLp 2 (flow_vecL D 2 φ, flow_gradL D φ) := rfl

/-- The closure of the graph of the gradient on test fields. -/
def flow_graph (D : Set E) : Submodule ℝ (WithLp 2 (L2 × L2G)) :=
  (LinearMap.range (flow_pair D)).topologicalClosure

theorem flow_graph_closed (D : Set E) : IsClosed (flow_graph D : Set (WithLp 2 (L2 × L2G))) :=
  Submodule.isClosed_topologicalClosure _

theorem flow_pair_mem (φ : flow_tests D) : flow_pair D φ ∈ flow_graph D :=
  Submodule.le_topologicalClosure _ ⟨φ, rfl⟩

theorem flow_mem_graph (hφ : IsTestField D φ) {a : L2} {g : L2G} (ha : ⇑a =ᵐ[volume] φ)
    (hg : ⇑g =ᵐ[volume] grad φ) : WithLp.toLp 2 (a, g) ∈ flow_graph D := by
  rw [← flow_vecL_eq hφ ha, ← flow_gradL_eq hφ hg]
  exact flow_pair_mem ⟨φ, hφ⟩

/-- A closed property that holds for the graph on test fields holds on the closed graph. -/
theorem flow_graph_induction {p : WithLp 2 (L2 × L2G) → Prop} (hp : IsClosed {w | p w})
    (h : ∀ φ : flow_tests D, p (flow_pair D φ)) {w : WithLp 2 (L2 × L2G)}
    (hw : w ∈ flow_graph D) : p w :=
  closure_minimal (s := (LinearMap.range (flow_pair D) : Set (WithLp 2 (L2 × L2G))))
    (by rintro _ ⟨φ, rfl⟩; exact h φ) hp hw

theorem flow_continuous_fst : Continuous (fun w : WithLp 2 (L2 × L2G) => w.fst) :=
  (WithLp.fstL 2 ℝ L2 L2G).continuous

theorem flow_continuous_snd : Continuous (fun w : WithLp 2 (L2 × L2G) => w.snd) :=
  (WithLp.sndL 2 ℝ L2 L2G).continuous

/-- The second components of the closed graph are dense in the energy space. -/
theorem flow_range_graph (D : Set E) :
    (Xs D : Set L2G) = closure {k | ∃ w ∈ flow_graph D, w.snd = k} := by
  apply Subset.antisymm
  · rw [flow_Xs_eq]
    refine closure_mono ?_
    rintro _ ⟨φ, rfl⟩
    exact ⟨flow_pair D φ, flow_pair_mem φ, rfl⟩
  · refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨w, hw, rfl⟩
    refine flow_graph_induction (p := fun w => w.snd ∈ Xs D) ?_ (fun φ => flow_gradL_mem φ) hw
    exact (Submodule.isClosed_topologicalClosure _).preimage flow_continuous_snd

theorem flow_graph_snd_mem {w : WithLp 2 (L2 × L2G)} (hw : w ∈ flow_graph D) : w.snd ∈ Xs D := by
  have h : w.snd ∈ (Xs D : Set L2G) := by
    rw [flow_range_graph]
    exact subset_closure ⟨w, hw, rfl⟩
  exact h

theorem flow_inner_single (i : Fin 3) (v : E) (g : G) :
    inner ℝ (WithLp.toLp 2 (Pi.single i v) : G) g = inner ℝ v (g i) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Integration by parts on the closed graph, against a smooth compactly supported field in one
coordinate direction. -/
theorem flow_graph_parts {w : WithLp 2 (L2 × L2G)} (hw : w ∈ flow_graph D) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (i : Fin 3) :
    ∫ x, inner ℝ (ψ x) (w.snd x i) = - ∫ x, inner ℝ (fderiv ℝ ψ x (ee i)) (w.fst x) := by
  have hc : Continuous (fun v : E => (WithLp.toLp 2 (Pi.single i v) : G)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin 3 => E).comp
      (continuous_pi fun j => by
        by_cases h : j = i
        · subst h; simpa using! continuous_id
        · simpa [Pi.single_eq_of_ne h] using continuous_const)
  have hA : MemLp (fun x => (WithLp.toLp 2 (Pi.single i (ψ x)) : G)) 2 (volume : Measure E) :=
    (hc.comp hψ.continuous).memLp_of_hasCompactSupport
      (hψc.comp_left (g := fun v : E => (WithLp.toLp 2 (Pi.single i v) : G)) (by simp))
  have hB : MemLp (fun x => fderiv ℝ ψ x (ee i)) 2 (volume : Measure E) :=
    (flow_smooth_partial hψ i).continuous.memLp_of_hasCompactSupport (flow_compact_partial hψc i)
  have key : inner ℝ (hA.toLp) w.snd = - inner ℝ (hB.toLp) w.fst := by
    refine flow_graph_induction (p := fun w => inner ℝ (hA.toLp) w.snd
      = - inner ℝ (hB.toLp) w.fst) ?_ (fun φ => ?_) hw
    · exact isClosed_eq (continuous_const.inner flow_continuous_snd)
        (continuous_const.inner flow_continuous_fst).neg
    · rw [L2.inner_def, L2.inner_def]
      have h1 : ∫ x, inner ℝ (hA.toLp _ x) ((flow_pair D φ).snd x)
          = ∫ x, inner ℝ (ψ x) (fderiv ℝ φ.1 x (ee i)) := by
        refine integral_congr_ae ?_
        filter_upwards [hA.coeFn_toLp, flow_gradL_coe φ] with x h1 h2
        have h3 : (flow_pair D φ).snd x = grad φ.1 x := h2
        rw [h1, h3, flow_inner_single, flow_grad_apply]
      have h2 : ∫ x, inner ℝ (hB.toLp _ x) ((flow_pair D φ).fst x)
          = ∫ x, inner ℝ (fderiv ℝ ψ x (ee i)) (φ.1 x) := by
        refine integral_congr_ae ?_
        filter_upwards [hB.coeFn_toLp, flow_vecL_coe 2 φ] with x h1 h2
        have h3 : (flow_pair D φ).fst x = φ.1 x := h2
        rw [h1, h3]
      rw [h1, h2]
      exact flow_parts hψ hψc φ.2.smooth i
  rw [L2.inner_def, L2.inner_def] at key
  have h1 : ∫ x, inner ℝ (hA.toLp _ x) (w.snd x) = ∫ x, inner ℝ (ψ x) (w.snd x i) := by
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp] with x h1
    rw [h1, flow_inner_single]
  have h2 : ∫ x, inner ℝ (hB.toLp _ x) (w.fst x) = ∫ x, inner ℝ (fderiv ℝ ψ x (ee i)) (w.fst x) := by
    refine integral_congr_ae ?_
    filter_upwards [hB.coeFn_toLp] with x h1
    rw [h1]
  rw [← h1, ← h2, key]

/-- The closed graph is the graph of a map. -/
theorem flow_graph_injective {w : WithLp 2 (L2 × L2G)} (hw : w ∈ flow_graph D)
    (h0 : w.fst = 0) : w.snd = 0 := by
  have h1 : ∀ i j, ∀ᵐ x ∂(volume : Measure E), w.snd x i j = 0 := by
    intro i j
    have hm : MemLp (fun x => w.snd x i j) 2 (volume : Measure E) := by
      refine (Lp.memLp w.snd).of_le ?_ (.of_forall fun x => ?_)
      · have hc : Continuous fun g : G => g i j := by fun_prop
        exact hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w.snd)
      · exact (PiLp.norm_apply_le (w.snd x i) j).trans (PiLp.norm_apply_le (w.snd x) i)
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hm.locallyIntegrable (by norm_num)) ?_
    intro g hg hgc
    have h2 := flow_graph_parts hw (ψ := fun x => g x • ee j) (hg.smul contDiff_const)
      (hgc.smul_right) i
    have h3 : ∫ x, inner ℝ (fderiv ℝ (fun x => g x • ee j) x (ee i)) (w.fst x) = 0 := by
      rw [h0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero E 2 (volume : Measure E)] with x hx
      simp [hx]
    rw [h3, neg_zero] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [ee, inner_smul_left, EuclideanSpace.inner_single_left]
  refine Lp.ext ?_
  have h2 : ∀ᵐ x ∂(volume : Measure E), ∀ i j, w.snd x i j = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h1 i
  filter_upwards [h2, Lp.coeFn_zero G 2 (volume : Measure E)] with x hx h0
  rw [h0]
  ext i j
  simpa using hx i j

end NoSlip
