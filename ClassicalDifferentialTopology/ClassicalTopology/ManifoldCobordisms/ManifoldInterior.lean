import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ManifoldBoundary

open scoped Topology Manifold ContDiff
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

abbrev ManifoldInterior (n : ℕ) (W : Type*) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W] :
    Type _ :=
  ↥((𝓡∂ (n + 1)).interior W)

variable [IsManifold (𝓡∂ (n + 1)) ∞ W]

lemma isOpen_manifoldInterior : IsOpen ((𝓡∂ (n + 1)).interior W) :=
  (𝓡∂ (n + 1)).isOpen_interior (M := W) (n := ∞) (by simp)

theorem mem_interior_iff_of_mem_atlas {e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W) {x : W} (hx : x ∈ e.source) :
    x ∈ (𝓡∂ (n + 1)).interior W ↔ 0 < (e x).val 0 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_iff_of_mem_atlas he hx]
  exact ⟨fun h => lt_of_le_of_ne (e x).2 (Ne.symm h), fun h => h.ne'⟩

lemma modelWithCorners_symm_val {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : 0 ≤ y 0) :
    ((𝓡∂ (n + 1)).symm y).val = y :=
  (𝓡∂ (n + 1)).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hy)

def interiorChart (e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W) (x₀ : ManifoldInterior n W) :
    OpenPartialHomeomorph (ManifoldInterior n W) (EuclideanSpace ℝ (Fin (n + 1))) where
  toFun x := (e x.val).val
  invFun y :=
    haveI := Classical.dec ((𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0)
    if h : (𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0 then
      ⟨e.symm ((𝓡∂ (n + 1)).symm y), (mem_interior_iff_of_mem_atlas he (e.map_target h.1)).2
        (by rw [e.right_inv h.1, modelWithCorners_symm_val h.2.le]; exact h.2)⟩
    else x₀
  source := Subtype.val ⁻¹' e.source
  target := (𝓡∂ (n + 1)).symm ⁻¹' e.target ∩ {y | 0 < y 0}
  map_source' x hx := by
    refine ⟨?_, (mem_interior_iff_of_mem_atlas he hx).1 x.2⟩
    show (𝓡∂ (n + 1)).symm ((𝓡∂ (n + 1)) (e x.val)) ∈ e.target
    rw [ModelWithCorners.left_inv]; exact e.map_source hx
  map_target' y hy := by
    simp only [dif_pos (show (𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0 from hy)]
    exact e.map_target hy.1
  left_inv' x hx := by
    have h1 : (𝓡∂ (n + 1)).symm (e x.val).val = e x.val := (𝓡∂ (n + 1)).left_inv _
    have hmem : (𝓡∂ (n + 1)).symm (e x.val).val ∈ e.target ∧ 0 < (e x.val).val 0 :=
      ⟨by rw [h1]; exact e.map_source hx, (mem_interior_iff_of_mem_atlas he hx).1 x.2⟩
    simp only [dif_pos hmem]
    apply Subtype.ext
    show e.symm ((𝓡∂ (n + 1)).symm (e x.val).val) = x.val
    rw [h1]; exact e.left_inv hx
  right_inv' y hy := by
    simp only [dif_pos (show (𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0 from hy)]
    rw [e.right_inv hy.1, modelWithCorners_symm_val hy.2.le]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := (e.open_target.preimage (𝓡∂ (n + 1)).continuous_symm).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  continuousOn_toFun := continuous_subtype_val.comp_continuousOn <|
      e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (e.continuousOn_symm.comp (𝓡∂ (n + 1)).continuous_symm.continuousOn
      fun y hy => hy.1).congr ?_
    intro y hy
    simp only [comp_apply, dif_pos (show (𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0 from hy)]

variable {e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
  {he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W} {x₀ : ManifoldInterior n W}

@[simp] lemma interiorChart_apply (x : ManifoldInterior n W) : interiorChart e he x₀ x = (e x.val).val := rfl

@[simp] lemma interiorChart_source : (interiorChart e he x₀).source = Subtype.val ⁻¹' e.source := rfl

@[simp] lemma interiorChart_target :
    (interiorChart e he x₀).target = (𝓡∂ (n + 1)).symm ⁻¹' e.target ∩ {y | 0 < y 0} := rfl

lemma interiorChart_symm_apply {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : (𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0) :
    ((interiorChart e he x₀).symm y : W) = e.symm ((𝓡∂ (n + 1)).symm y) := by
  have h : (interiorChart e he x₀).symm y = ⟨e.symm ((𝓡∂ (n + 1)).symm y),
      (mem_interior_iff_of_mem_atlas he (e.map_target hy.1)).2
        (by rw [e.right_inv hy.1, modelWithCorners_symm_val hy.2.le]; exact hy.2)⟩ :=
    dif_pos hy
  rw [h]

instance instChartedSpaceManifoldInterior : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (ManifoldInterior n W) where
  atlas := {φ | ∃ (e : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W) (x₀ : ManifoldInterior n W), φ = interiorChart e he x₀}
  chartAt x := interiorChart (chartAt _ x.val) (chart_mem_atlas _ x.val) x
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, _, x, rfl⟩

lemma chartAt_manifoldInterior (x : ManifoldInterior n W) :
    chartAt (EuclideanSpace ℝ (Fin (n + 1))) x =
      interiorChart (chartAt _ x.val) (chart_mem_atlas _ x.val) x := rfl

lemma interiorChart_symm_trans_apply {e e' : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    {he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W} {he' : e' ∈ atlas (EuclideanHalfSpace (n + 1)) W}
    {x₀ x₀' : ManifoldInterior n W} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : (𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0) :
    ((interiorChart e he x₀).symm ≫ₕ interiorChart e' he' x₀') y =
      ((𝓡∂ (n + 1)) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ (n + 1)).symm) y := by
  simp only [OpenPartialHomeomorph.coe_trans, comp_apply, interiorChart_apply, interiorChart_symm_apply hy]
  rfl

instance instIsManifoldManifoldInterior : IsManifold (𝓡 (n + 1)) ∞ (ManifoldInterior n W) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, x₀, rfl⟩ ⟨e', he', x₀', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, range_id,
    inter_univ, preimage_id_eq, id_eq]
  have hsub : ((interiorChart e he x₀).symm ≫ₕ interiorChart e' he' x₀').source ⊆
      (𝓡∂ (n + 1)).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ (n + 1)) := by
    intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, interiorChart_target,
      mem_inter_iff, mem_preimage, interiorChart_source, mem_setOf_eq] at hy
    refine ⟨?_, by rw [range_modelWithCornersEuclideanHalfSpace]; exact hy.1.2.le⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    exact ⟨hy.1.1, by rw [← interiorChart_symm_apply (he := he) (x₀ := x₀) hy.1]; exact hy.2⟩
  refine ((contDiffOn_chartTransition he he').mono hsub).congr ?_
  intro y hy
  have hy1 : (𝓡∂ (n + 1)).symm y ∈ e.target ∧ 0 < y 0 := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, interiorChart_target,
      mem_inter_iff, mem_preimage, mem_setOf_eq] at hy
    exact hy.1
  exact interiorChart_symm_trans_apply hy1

instance instT2SpaceManifoldInterior [T2Space W] : T2Space (ManifoldInterior n W) := inferInstance

lemma extend_val_interiorChart_symm_apply {e e' : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))}
    {he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W} {x₀ : ManifoldInterior n W} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : (𝓡∂ (n + 1)).symm z ∈ e.target ∧ 0 < z 0) :
    (e'.extend (𝓡∂ (n + 1))) (((interiorChart e he x₀).symm z : ManifoldInterior n W) : W) =
      ((𝓡∂ (n + 1)) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ (n + 1)).symm) z := by
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.coe_trans, comp_apply,
    interiorChart_symm_apply hz]

theorem contMDiff_interior_val :
    ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 1)) ∞ (Subtype.val : ManifoldInterior n W → W) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x y => ?_⟩
  set e := chartAt (EuclideanHalfSpace (n + 1)) x.val with he_def
  set e' := chartAt (EuclideanHalfSpace (n + 1)) y with he'_def
  have he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W := chart_mem_atlas _ _
  have he' : e' ∈ atlas (EuclideanHalfSpace (n + 1)) W := chart_mem_atlas _ _
  have hsub : (extChartAt (𝓡 (n + 1)) x).target ∩
      (extChartAt (𝓡 (n + 1)) x).symm ⁻¹' (Subtype.val ⁻¹' (extChartAt (𝓡∂ (n + 1)) y).source) ⊆
      (𝓡∂ (n + 1)).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ (n + 1)) := by
    intro z hz
    simp only [extChartAt, chartAt_manifoldInterior, OpenPartialHomeomorph.extend_target,
      OpenPartialHomeomorph.extend_source, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
      ModelWithCorners.range_eq_univ, inter_univ, interiorChart_target, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.extend_coe_symm, comp_apply, mem_setOf_eq] at hz
    refine ⟨?_, by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz.1.2.le⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    exact ⟨hz.1.1, by rw [← interiorChart_symm_apply (he := he) (x₀ := x) hz.1]; exact hz.2⟩
  refine ((contDiffOn_chartTransition he he').mono hsub).congr ?_
  intro z hz
  have hz1 : (𝓡∂ (n + 1)).symm z ∈ e.target ∧ 0 < z 0 := by
    simp only [extChartAt, chartAt_manifoldInterior, OpenPartialHomeomorph.extend_target,
      modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq, ModelWithCorners.range_eq_univ,
      inter_univ, interiorChart_target, mem_inter_iff, mem_preimage, mem_setOf_eq] at hz
    exact hz.1
  simp only [comp_apply, extChartAt, chartAt_manifoldInterior, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, comp_apply, id_eq]
  exact extend_val_interiorChart_symm_apply hz1

theorem isOpenEmbedding_interior_val :
    Topology.IsOpenEmbedding (Subtype.val : ManifoldInterior n W → W) :=
  isOpen_manifoldInterior.isOpenEmbedding_subtypeVal

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
