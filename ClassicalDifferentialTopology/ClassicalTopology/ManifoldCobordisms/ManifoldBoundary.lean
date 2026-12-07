import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped Topology Manifold ContDiff
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

section

variable (n : ℕ)

def dropFirstCoord : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun i => y i.succ
      map_add' := fun y y' => by ext i; simp
      map_smul' := fun c y => by ext i; simp }

def insertZeroFirstCoord : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp z))
      map_add' := fun z z' => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c z => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

@[simp] lemma dropFirstCoord_apply (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    dropFirstCoord n y i = y i.succ := rfl

@[simp] lemma insertZeroFirstCoord_apply_zero (z : EuclideanSpace ℝ (Fin n)) : insertZeroFirstCoord n z 0 = 0 := rfl

@[simp] lemma insertZeroFirstCoord_apply_succ (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    insertZeroFirstCoord n z i.succ = z i := by
  simp [insertZeroFirstCoord]

@[simp] lemma dropFirstCoord_insertZeroFirstCoord (z : EuclideanSpace ℝ (Fin n)) : dropFirstCoord n (insertZeroFirstCoord n z) = z := by
  ext i; simp

lemma insertZeroFirstCoord_dropFirstCoord {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y 0 = 0) :
    insertZeroFirstCoord n (dropFirstCoord n y) = y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [insertZeroFirstCoord_apply_zero, hy]
  · rw [insertZeroFirstCoord_apply_succ, dropFirstCoord_apply]

def insertZeroHalfSpace (z : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace (n + 1) :=
  ⟨insertZeroFirstCoord n z, by simp⟩

@[simp] lemma insertZeroHalfSpace_val (z : EuclideanSpace ℝ (Fin n)) : (insertZeroHalfSpace n z).val = insertZeroFirstCoord n z := rfl

lemma continuous_insertZeroHalfSpace : Continuous (insertZeroHalfSpace n) :=
  (insertZeroFirstCoord n).continuous.subtype_mk _

lemma insertZeroHalfSpace_dropFirstCoord {y : EuclideanHalfSpace (n + 1)} (hy : y.val 0 = 0) :
    insertZeroHalfSpace n (dropFirstCoord n y.val) = y :=
  Subtype.ext (insertZeroFirstCoord_dropFirstCoord n hy)

@[simp] lemma modelWithCorners_insertZeroHalfSpace (z : EuclideanSpace ℝ (Fin n)) :
    (𝓡∂ (n + 1)) (insertZeroHalfSpace n z) = insertZeroFirstCoord n z := rfl

lemma modelWithCorners_symm_insertZeroFirstCoord (z : EuclideanSpace ℝ (Fin n)) :
    (𝓡∂ (n + 1)).symm (insertZeroFirstCoord n z) = insertZeroHalfSpace n z := by
  rw [← modelWithCorners_insertZeroHalfSpace, ModelWithCorners.left_inv]

lemma insertZeroFirstCoord_mem_range (z : EuclideanSpace ℝ (Fin n)) : insertZeroFirstCoord n z ∈ range (𝓡∂ (n + 1)) :=
  ⟨insertZeroHalfSpace n z, rfl⟩

end

section

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

abbrev ManifoldBoundary (n : ℕ) (W : Type*) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W] :
    Type _ :=
  ↥((𝓡∂ (n + 1)).boundary W)

variable [IsManifold (𝓡∂ (n + 1)) ∞ W]

theorem mem_boundary_iff_of_mem_atlas {e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W) {x : W} (hx : x ∈ e.source) :
    x ∈ (𝓡∂ (n + 1)).boundary W ↔ (e x).val 0 = 0 := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  change (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ _
  rw [(𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint,
    (𝓡∂ (n + 1)).isInteriorPoint_iff_of_mem_atlas hne he hx, e.extend_target, interior_inter,
    (e.open_target.preimage (𝓡∂ (n + 1)).continuous_symm).interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace, e.extend_coe, comp_apply, mem_inter_iff,
    mem_preimage, ModelWithCorners.left_inv]
  simp only [e.map_source hx, true_and, mem_setOf_eq, not_lt]
  exact ⟨fun h => le_antisymm h (e x).2, fun h => h.le⟩

def boundaryChart (e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W) (x₀ : ManifoldBoundary n W) :
    OpenPartialHomeomorph (ManifoldBoundary n W) (EuclideanSpace ℝ (Fin n)) where
  toFun x := dropFirstCoord n (e x.val).val
  invFun z :=
    haveI := Classical.dec (insertZeroHalfSpace n z ∈ e.target)
    if h : insertZeroHalfSpace n z ∈ e.target then
      ⟨e.symm (insertZeroHalfSpace n z), (mem_boundary_iff_of_mem_atlas he (e.map_target h)).2
        (by rw [e.right_inv h]; rfl)⟩
    else x₀
  source := Subtype.val ⁻¹' e.source
  target := insertZeroHalfSpace n ⁻¹' e.target
  map_source' x hx := by
    show insertZeroHalfSpace n (dropFirstCoord n (e x.val).val) ∈ e.target
    rw [insertZeroHalfSpace_dropFirstCoord n ((mem_boundary_iff_of_mem_atlas he hx).1 x.2)]
    exact e.map_source hx
  map_target' z hz := by
    simp only [dif_pos (show insertZeroHalfSpace n z ∈ e.target from hz)]
    exact e.map_target hz
  left_inv' x hx := by
    have h1 : insertZeroHalfSpace n (dropFirstCoord n (e x.val).val) = e x.val :=
      insertZeroHalfSpace_dropFirstCoord n ((mem_boundary_iff_of_mem_atlas he hx).1 x.2)
    have hmem : insertZeroHalfSpace n (dropFirstCoord n (e x.val).val) ∈ e.target := by
      rw [h1]; exact e.map_source hx
    simp only [dif_pos hmem]
    apply Subtype.ext
    show e.symm (insertZeroHalfSpace n (dropFirstCoord n (e x.val).val)) = x.val
    rw [h1]; exact e.left_inv hx
  right_inv' z hz := by
    simp only [dif_pos (show insertZeroHalfSpace n z ∈ e.target from hz)]
    rw [e.right_inv hz, insertZeroHalfSpace_val, dropFirstCoord_insertZeroFirstCoord]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_insertZeroHalfSpace n)
  continuousOn_toFun :=
    (dropFirstCoord n).continuous.comp_continuousOn <| continuous_subtype_val.comp_continuousOn <|
      e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (e.continuousOn_symm.comp (continuous_insertZeroHalfSpace n).continuousOn fun z hz => hz).congr ?_
    intro z hz
    simp only [comp_apply, dif_pos (show insertZeroHalfSpace n z ∈ e.target from hz)]

variable {e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
  {he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W} {x₀ : ManifoldBoundary n W}

@[simp] lemma boundaryChart_apply (x : ManifoldBoundary n W) : boundaryChart e he x₀ x = dropFirstCoord n (e x.val).val := rfl

@[simp] lemma boundaryChart_source : (boundaryChart e he x₀).source = Subtype.val ⁻¹' e.source := rfl

@[simp] lemma boundaryChart_target : (boundaryChart e he x₀).target = insertZeroHalfSpace n ⁻¹' e.target := rfl

lemma boundaryChart_symm_apply {z : EuclideanSpace ℝ (Fin n)} (hz : insertZeroHalfSpace n z ∈ e.target) :
    ((boundaryChart e he x₀).symm z : W) = e.symm (insertZeroHalfSpace n z) := by
  have h : (boundaryChart e he x₀).symm z = ⟨e.symm (insertZeroHalfSpace n z),
      (mem_boundary_iff_of_mem_atlas he (e.map_target hz)).2 (by rw [e.right_inv hz]; rfl)⟩ :=
    dif_pos hz
  rw [h]

instance instChartedSpaceManifoldBoundary : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ManifoldBoundary n W) where
  atlas := {φ | ∃ (e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W) (x₀ : ManifoldBoundary n W), φ = boundaryChart e he x₀}
  chartAt x := boundaryChart (chartAt _ x.val) (chart_mem_atlas _ x.val) x
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, _, x, rfl⟩

lemma chartAt_eq_boundaryChart (x : ManifoldBoundary n W) :
    chartAt (EuclideanSpace ℝ (Fin n)) x = boundaryChart (chartAt _ x.val) (chart_mem_atlas _ x.val) x := rfl

end

section

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

lemma contDiffOn_chartTransition {e e' : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W) (he' : e' ∈ atlas (EuclideanHalfSpace (n + 1)) W) :
    ContDiffOn ℝ ∞ ((𝓡∂ (n + 1)) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ (n + 1)).symm)
      ((𝓡∂ (n + 1)).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ (n + 1))) :=
  (mem_groupoid_of_pregroupoid.1 ((contDiffGroupoid ∞ (𝓡∂ (n + 1))).compatible he he')).1

lemma boundaryChart_transition_eq_dropFirstCoord {e e' : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    {he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W} {he' : e' ∈ atlas (EuclideanHalfSpace (n + 1)) W}
    {x₀ x₀' : ManifoldBoundary n W} {z : EuclideanSpace ℝ (Fin n)} (hz : insertZeroHalfSpace n z ∈ e.target) :
    ((boundaryChart e he x₀).symm ≫ₕ boundaryChart e' he' x₀') z =
      dropFirstCoord n (((𝓡∂ (n + 1)) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ (n + 1)).symm) (insertZeroFirstCoord n z)) := by
  simp only [OpenPartialHomeomorph.coe_trans, comp_apply, boundaryChart_apply, boundaryChart_symm_apply hz,
    modelWithCorners_symm_insertZeroFirstCoord]
  rfl

instance instIsManifoldManifoldBoundary : IsManifold (𝓡 n) ∞ (ManifoldBoundary n W) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, x₀, rfl⟩ ⟨e', he', x₀', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, range_id,
    inter_univ, preimage_id_eq, id_eq]
  have hmaps : MapsTo (insertZeroFirstCoord n) ((boundaryChart e he x₀).symm ≫ₕ boundaryChart e' he' x₀').source
      ((𝓡∂ (n + 1)).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ (n + 1))) := by
    intro z hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, boundaryChart_target,
      mem_inter_iff, mem_preimage, boundaryChart_source] at hz
    refine ⟨?_, insertZeroFirstCoord_mem_range n z⟩
    rw [mem_preimage, modelWithCorners_symm_insertZeroFirstCoord, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage]
    exact ⟨hz.1, by rw [← boundaryChart_symm_apply (he := he) (x₀ := x₀) hz.1]; exact hz.2⟩
  refine ((dropFirstCoord n).contDiff.comp_contDiffOn
    ((contDiffOn_chartTransition he he').comp (insertZeroFirstCoord n).contDiff.contDiffOn hmaps)).congr ?_
  intro z hz
  have hz1 : insertZeroHalfSpace n z ∈ e.target := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, boundaryChart_target,
      mem_inter_iff, mem_preimage] at hz
    exact hz.1
  exact boundaryChart_transition_eq_dropFirstCoord hz1

instance instCompactSpaceManifoldBoundary [CompactSpace W] : CompactSpace (ManifoldBoundary n W) :=
  isCompact_iff_compactSpace.1
    (((𝓡∂ (n + 1)).isClosed_boundary (M := W) (n := ∞) (by simp)).isCompact)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma isClosed_boundary [IsManifold (𝓡∂ (n + 1)) ∞ W] : IsClosed ((𝓡∂ (n + 1)).boundary W) :=
  (𝓡∂ (n + 1)).isClosed_boundary (M := W) (n := ∞) (by simp)

lemma extend_coe_boundaryChart_symm_apply {e e' : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    {he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W} {x₀ : ManifoldBoundary n W} {z : EuclideanSpace ℝ (Fin n)}
    (hz : insertZeroHalfSpace n z ∈ e.target) :
    (e'.extend (𝓡∂ (n + 1))) (((boundaryChart e he x₀).symm z : ManifoldBoundary n W) : W) =
      ((𝓡∂ (n + 1)) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ (n + 1)).symm) (insertZeroFirstCoord n z) := by
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.coe_trans, comp_apply,
    boundaryChart_symm_apply hz, modelWithCorners_symm_insertZeroFirstCoord]

theorem contMDiff_manifoldBoundary_val :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (Subtype.val : ManifoldBoundary n W → W) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x y => ?_⟩
  set e := chartAt (EuclideanHalfSpace (n + 1)) x.val with he_def
  set e' := chartAt (EuclideanHalfSpace (n + 1)) y with he'_def
  have he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W := chart_mem_atlas _ _
  have he' : e' ∈ atlas (EuclideanHalfSpace (n + 1)) W := chart_mem_atlas _ _
  have hmaps : MapsTo (insertZeroFirstCoord n)
      ((extChartAt (𝓡 n) x).target ∩
        (extChartAt (𝓡 n) x).symm ⁻¹' (Subtype.val ⁻¹' (extChartAt (𝓡∂ (n + 1)) y).source))
      ((𝓡∂ (n + 1)).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ (n + 1))) := by
    intro z hz
    simp only [extChartAt, chartAt_eq_boundaryChart, OpenPartialHomeomorph.extend_target,
      OpenPartialHomeomorph.extend_source, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
      ModelWithCorners.range_eq_univ, inter_univ, boundaryChart_target, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.extend_coe_symm, comp_apply] at hz
    refine ⟨?_, insertZeroFirstCoord_mem_range n z⟩
    rw [mem_preimage, modelWithCorners_symm_insertZeroFirstCoord, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage]
    exact ⟨hz.1, by rw [← boundaryChart_symm_apply (he := he) (x₀ := x) hz.1]; exact hz.2⟩
  refine ((contDiffOn_chartTransition he he').comp (insertZeroFirstCoord n).contDiff.contDiffOn hmaps).congr ?_
  intro z hz
  have hz1 : insertZeroHalfSpace n z ∈ e.target := by
    simp only [extChartAt, chartAt_eq_boundaryChart, OpenPartialHomeomorph.extend_target,
      modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq, ModelWithCorners.range_eq_univ,
      inter_univ, boundaryChart_target, mem_inter_iff, mem_preimage] at hz
    exact hz.1
  simp only [comp_apply, extChartAt, chartAt_eq_boundaryChart, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, comp_apply, id_eq]
  exact extend_coe_boundaryChart_symm_apply hz1

end

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
