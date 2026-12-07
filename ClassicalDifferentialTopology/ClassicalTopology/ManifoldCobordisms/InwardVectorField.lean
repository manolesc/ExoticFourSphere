import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ManifoldBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped Topology Manifold ContDiff Bundle
open Set Function Bundle

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma extChartAt_apply_zero_nonneg (p w : W) : 0 ≤ (extChartAt (𝓡∂ (n + 1)) p w) 0 :=
  (chartAt (EuclideanHalfSpace (n + 1)) p w).2

lemma extChartAt_apply_zero_eq_zero_iff {p z : W} (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) p).source) :
    (extChartAt (𝓡∂ (n + 1)) p z) 0 = 0 ↔ z ∈ (𝓡∂ (n + 1)).boundary W := by
  rw [extChartAt_source] at hz
  exact (mem_boundary_iff_of_mem_atlas (chart_mem_atlas _ p) hz).symm

lemma add_mem_range_of_nonneg {a v : EuclideanSpace ℝ (Fin (n + 1))} (ha : a ∈ range (𝓡∂ (n + 1)))
    (hv : 0 ≤ v 0) : a + v ∈ range (𝓡∂ (n + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace] at ha ⊢
  simp only [mem_setOf_eq, PiLp.add_apply] at ha ⊢
  linarith

theorem tangentCoordChange_apply_zero_nonneg {x y z : W}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x).source ∩ (extChartAt (𝓡∂ (n + 1)) y).source)
    (hzb : z ∈ (𝓡∂ (n + 1)).boundary W) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : 0 ≤ v 0) :
    0 ≤ (tangentCoordChange (𝓡∂ (n + 1)) x y z v) 0 := by
  set T := (extChartAt (𝓡∂ (n + 1)) y) ∘ (extChartAt (𝓡∂ (n + 1)) x).symm with hT
  set a := extChartAt (𝓡∂ (n + 1)) x z with ha
  have hD := hasFDerivWithinAt_tangentCoordChange hz
  let π₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hg : HasFDerivWithinAt (fun w => (T w) 0)
      (π₀.comp (tangentCoordChange (𝓡∂ (n + 1)) x y z)) (range (𝓡∂ (n + 1))) a :=
    π₀.hasFDerivAt.comp_hasFDerivWithinAt a hD
  have h0 : (T a) 0 = 0 := by
    simp only [hT, ha, comp_apply, (extChartAt (𝓡∂ (n + 1)) x).left_inv hz.1]
    exact (extChartAt_apply_zero_eq_zero_iff hz.2).2 hzb
  have hmin : IsLocalMinOn (fun w => (T w) 0) (range (𝓡∂ (n + 1))) a :=
    Filter.Eventually.of_forall fun w => by
      show (T a) 0 ≤ (T w) 0
      rw [h0]; exact extChartAt_apply_zero_nonneg y _
  have hcone : v ∈ posTangentConeAt (range (𝓡∂ (n + 1))) a :=
    mem_posTangentConeAt_of_segment_subset
      ((𝓡∂ (n + 1)).convex_range.segment_subset (mem_range_self _) (add_mem_range_of_nonneg
        (mem_range_self _) hv))
  exact hmin.hasFDerivWithinAt_nonneg hg hcone

theorem tangentCoordChange_apply_zero_eq_zero {x y z : W}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x).source ∩ (extChartAt (𝓡∂ (n + 1)) y).source)
    (hzb : z ∈ (𝓡∂ (n + 1)).boundary W) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 = 0) :
    (tangentCoordChange (𝓡∂ (n + 1)) x y z v) 0 = 0 := by
  have h1 := tangentCoordChange_apply_zero_nonneg hz hzb (v := v) hv.symm.le
  have h2 := tangentCoordChange_apply_zero_nonneg hz hzb (v := -v) (by simp [hv])
  rw [map_neg, PiLp.neg_apply] at h2
  linarith

theorem tangentCoordChange_apply_zero_pos {x y z : W}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x).source ∩ (extChartAt (𝓡∂ (n + 1)) y).source)
    (hzb : z ∈ (𝓡∂ (n + 1)).boundary W) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : 0 < v 0) :
    0 < (tangentCoordChange (𝓡∂ (n + 1)) x y z v) 0 := by
  refine lt_of_le_of_ne (tangentCoordChange_apply_zero_nonneg hz hzb hv.le) fun h => ?_
  have hback : tangentCoordChange (𝓡∂ (n + 1)) y x z (tangentCoordChange (𝓡∂ (n + 1)) x y z v) = v := by
    rw [tangentCoordChange_comp ⟨⟨hz.1, hz.2⟩, hz.1⟩, tangentCoordChange_self hz.1]
  have := tangentCoordChange_apply_zero_eq_zero ⟨hz.2, hz.1⟩ hzb h.symm
  rw [hback] at this
  exact hv.ne' this

def normalCoord {x : W} (v : TangentSpace (𝓡∂ (n + 1)) x) : ℝ := @WithLp.ofLp 2 (Fin (n + 1) → ℝ) v 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
@[simp] lemma normalCoord_eq {x : W} (v : EuclideanSpace ℝ (Fin (n + 1))) : normalCoord (x := x) v = v 0 := rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma normalCoord_add {x : W} (v w : TangentSpace (𝓡∂ (n + 1)) x) : normalCoord (v + w) = normalCoord v + normalCoord w := rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma normalCoord_smul {x : W} (a : ℝ) (v : TangentSpace (𝓡∂ (n + 1)) x) : normalCoord (a • v) = a * normalCoord v := rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
@[simp] lemma normalCoord_zero {x : W} : normalCoord (0 : TangentSpace (𝓡∂ (n + 1)) x) = 0 := rfl

def unitVectorZero (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1

@[simp] lemma unitVectorZero_apply_zero : unitVectorZero n 0 = 1 := by simp [unitVectorZero]

lemma trivializationAt_symm_eq_tangentCoordChange (p : W) {y : W}
    (hy : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) p).symm y v =
      tangentCoordChange (𝓡∂ (n + 1)) p y y v :=
  (tangentBundleCore (𝓡∂ (n + 1)) W).localTriv_symm_apply _ hy v

variable [T2Space W] [SigmaCompactSpace W]

theorem exists_contMDiff_vectorField_inward_on_boundary :
    ∃ X : (x : W) → TangentSpace (𝓡∂ (n + 1)) x,
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ (n + 1)) W)) ∧
        ∀ x ∈ (𝓡∂ (n + 1)).boundary W, 0 < normalCoord (X x) := by
  let t : (x : W) → Set (TangentSpace (𝓡∂ (n + 1)) x) :=
    fun x => {v | x ∈ (𝓡∂ (n + 1)).boundary W → 0 < normalCoord v}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab hx
    have hv' := hv hx; have hw' := hw hx
    change 0 < normalCoord (a • v + b • w)
    rw [normalCoord_add, normalCoord_smul, normalCoord_smul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; rw [hab]; simpa using hw'
    · nlinarith
  have Hloc : ∀ x₀ : W, ∃ U ∈ 𝓝 x₀, ∃ s : (x : W) → TangentSpace (𝓡∂ (n + 1)) x,
      ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun x => (⟨x, s x⟩ : TangentBundle (𝓡∂ (n + 1)) W)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ (𝓡∂ (n + 1)).boundary W
    · set e := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) x₀
      have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      let s : (x : W) → TangentSpace (𝓡∂ (n + 1)) x := fun x => e.symm x (unitVectorZero n)
      have hs : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun x => (⟨x, s x⟩ : TangentBundle (𝓡∂ (n + 1)) W)) e.baseSet := by
        rw [e.contMDiffOn_section_baseSet_iff]
        refine (contMDiffOn_const (c := unitVectorZero n)).congr fun x hx => ?_
        simp only [s, e.apply_mk_symm hx (unitVectorZero n)]
      refine ⟨e.baseSet, e.open_baseSet.mem_nhds hx₀e, s, hs, fun y hy hyb => ?_⟩
      change 0 < normalCoord (e.symm y (unitVectorZero n))
      rw [trivializationAt_symm_eq_tangentCoordChange x₀ hy, normalCoord_eq]
      refine tangentCoordChange_apply_zero_pos ⟨?_, mem_extChartAt_source y⟩ hyb (by simp)
      rwa [extChartAt_source]
    · refine ⟨((𝓡∂ (n + 1)).boundary W)ᶜ, isClosed_boundary.isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (n + 1)))).contMDiffOn, fun y hy hyb => ?_⟩
      exact absurd hyb hy
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ (n + 1))
    (TangentSpace (𝓡∂ (n + 1))) (F_fiber := EuclideanSpace ℝ (Fin (n + 1))) (n := (⊤ : ℕ∞)) t ht Hloc
  exact ⟨s, s.contMDiff, fun x hx => hs x hx⟩

variable (n) in
def inwardVectorField : (x : W) → TangentSpace (𝓡∂ (n + 1)) x :=
  (exists_contMDiff_vectorField_inward_on_boundary (n := n) (W := W)).choose

lemma contMDiff_inwardVectorField :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x => (⟨x, inwardVectorField n x⟩ : TangentBundle (𝓡∂ (n + 1)) W)) :=
  (exists_contMDiff_vectorField_inward_on_boundary (n := n) (W := W)).choose_spec.1

lemma normalCoord_inwardVectorField_pos {x : W} (hx : x ∈ (𝓡∂ (n + 1)).boundary W) :
    0 < normalCoord (inwardVectorField n x) :=
  (exists_contMDiff_vectorField_inward_on_boundary (n := n) (W := W)).choose_spec.2 x hx

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
