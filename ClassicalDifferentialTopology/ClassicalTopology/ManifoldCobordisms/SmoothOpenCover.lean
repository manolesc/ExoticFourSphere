import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

open scoped Topology Manifold ContDiff
open Set Function Topology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]

structure OpenSmoothPiece where
  carrier : Type u
  [instTopologicalSpaceCarrier : TopologicalSpace carrier]
  [instChartedSpaceCarrier : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  [nonempty : Nonempty carrier]
  embedding : carrier → X
  isOpenEmbedding : IsOpenEmbedding embedding

namespace OpenSmoothPiece

attribute [instance] OpenSmoothPiece.instTopologicalSpaceCarrier OpenSmoothPiece.instChartedSpaceCarrier OpenSmoothPiece.isManifold OpenSmoothPiece.nonempty

variable {I X} (P : OpenSmoothPiece I X)

def toOpenPartialHomeomorph : OpenPartialHomeomorph P.carrier X := P.isOpenEmbedding.toOpenPartialHomeomorph P.embedding

@[simp] lemma toOpenPartialHomeomorph_apply (m : P.carrier) : P.toOpenPartialHomeomorph m = P.embedding m := rfl
@[simp] lemma toOpenPartialHomeomorph_source : P.toOpenPartialHomeomorph.source = univ := P.isOpenEmbedding.toOpenPartialHomeomorph_source P.embedding
@[simp] lemma toOpenPartialHomeomorph_target : P.toOpenPartialHomeomorph.target = range P.embedding := P.isOpenEmbedding.toOpenPartialHomeomorph_target P.embedding

def invFun : X → P.carrier := P.toOpenPartialHomeomorph.symm

@[simp] lemma invFun_embedding (m : P.carrier) : P.invFun (P.embedding m) = m := P.isOpenEmbedding.toOpenPartialHomeomorph_left_inv P.embedding

lemma embedding_invFun {x : X} (hx : x ∈ range P.embedding) : P.embedding (P.invFun x) = x :=
  P.isOpenEmbedding.toOpenPartialHomeomorph_right_inv P.embedding hx

def localChart (m : P.carrier) : OpenPartialHomeomorph X H := P.toOpenPartialHomeomorph.symm.trans (chartAt H m)

lemma chartAt_apply (m : P.carrier) (x : X) : P.localChart m x = chartAt H m (P.invFun x) := rfl

lemma chartAt_symm_apply (m : P.carrier) (y : H) : (P.localChart m).symm y = P.embedding ((chartAt H m).symm y) := rfl

lemma chartAt_source (m : P.carrier) : (P.localChart m).source = range P.embedding ∩ P.invFun ⁻¹' (chartAt H m).source := by
  simp [localChart, invFun]

lemma mem_chartAt_source (m : P.carrier) : P.embedding m ∈ (P.localChart m).source := by
  rw [chartAt_source]; exact ⟨mem_range_self m, by simp⟩

end OpenSmoothPiece

structure SmoothOpenCover where
  indexType : Type v
  piece : indexType → OpenSmoothPiece I X
  exists_mem_range : ∀ x : X, ∃ i, x ∈ range (piece i).embedding
  contMDiffOn_transition : ∀ i j, ContMDiffOn I I ∞ ((piece j).invFun ∘ (piece i).embedding) ((piece i).embedding ⁻¹' range (piece j).embedding)

namespace SmoothOpenCover

variable {I X} (𝒰 : SmoothOpenCover I X)

def indexOf (x : X) : 𝒰.indexType := (𝒰.exists_mem_range x).choose

lemma mem_range_embedding_indexOf (x : X) : x ∈ range (𝒰.piece (𝒰.indexOf x)).embedding := (𝒰.exists_mem_range x).choose_spec

def pointInPiece (x : X) : (𝒰.piece (𝒰.indexOf x)).carrier := (𝒰.piece (𝒰.indexOf x)).invFun x

lemma embedding_pointInPiece (x : X) : (𝒰.piece (𝒰.indexOf x)).embedding (𝒰.pointInPiece x) = x := (𝒰.piece _).embedding_invFun (𝒰.mem_range_embedding_indexOf x)

@[reducible] def chartedSpace : ChartedSpace H X where
  atlas := ⋃ i, range (fun m : (𝒰.piece i).carrier => (𝒰.piece i).localChart m)
  chartAt x := (𝒰.piece (𝒰.indexOf x)).localChart (𝒰.pointInPiece x)
  mem_chart_source x := by
    have := (𝒰.piece (𝒰.indexOf x)).mem_chartAt_source (𝒰.pointInPiece x)
    rwa [𝒰.embedding_pointInPiece x] at this
  chart_mem_atlas x := mem_iUnion.2 ⟨𝒰.indexOf x, mem_range_self _⟩

lemma mem_atlas_iff {e : OpenPartialHomeomorph X H} :
    e ∈ 𝒰.chartedSpace.atlas ↔ ∃ i, ∃ m : (𝒰.piece i).carrier, (𝒰.piece i).localChart m = e := by
  change e ∈ ⋃ i, range (fun m : (𝒰.piece i).carrier => (𝒰.piece i).localChart m) ↔ _
  simp only [mem_iUnion, mem_range]

lemma chartAt_symm_trans_apply {i j : 𝒰.indexType} (m : (𝒰.piece i).carrier) (m' : (𝒰.piece j).carrier) (y : H) :
    ((𝒰.piece i).localChart m).symm.trans ((𝒰.piece j).localChart m') y =
      chartAt H m' (((𝒰.piece j).invFun ∘ (𝒰.piece i).embedding) ((chartAt H m).symm y)) := rfl

theorem isManifold : @IsManifold ℝ _ E _ _ H _ I ∞ X _ 𝒰.chartedSpace := by
  letI := 𝒰.chartedSpace
  refine isManifold_of_contDiffOn I ∞ X fun e e' he he' => ?_
  obtain ⟨i, m, rfl⟩ := 𝒰.mem_atlas_iff.1 he
  obtain ⟨j, m', rfl⟩ := 𝒰.mem_atlas_iff.1 he'
  have hT := (contMDiffOn_iff.1 (𝒰.contMDiffOn_transition i j)).2 m m'
  refine (hT.mono ?_).congr fun y hy => ?_
  · rintro y ⟨⟨hy, hys⟩, hyr⟩
    simp only [mem_preimage] at hy hys
    refine ⟨?_, ?_⟩
    · rw [extChartAt, OpenPartialHomeomorph.extend_target]
      exact ⟨by simpa [OpenSmoothPiece.localChart] using hy, hyr⟩
    · simp only [mem_preimage, extChartAt, OpenPartialHomeomorph.extend_coe_symm, comp_apply,
        OpenPartialHomeomorph.extend_source, mem_inter_iff]
      simp only [OpenPartialHomeomorph.symm_symm] at hys
      rw [OpenSmoothPiece.chartAt_symm_apply, OpenSmoothPiece.chartAt_source] at hys
      exact hys
  · rfl

lemma chartAt_mem_atlas {i : 𝒰.indexType} (m : (𝒰.piece i).carrier) : (𝒰.piece i).localChart m ∈ 𝒰.chartedSpace.atlas :=
  𝒰.mem_atlas_iff.2 ⟨i, m, rfl⟩

lemma extend_chartAt_comp_embedding_eventuallyEq_id {i : 𝒰.indexType} (m : (𝒰.piece i).carrier) :
    (((𝒰.piece i).localChart m).extend I ∘ (𝒰.piece i).embedding ∘ ((chartAt H m).extend I).symm)
      =ᶠ[𝓝[range I] ((chartAt H m).extend I m)] id := by
  have hmem : ((chartAt H m).extend I).target ∈ 𝓝[range I] ((chartAt H m).extend I m) :=
    extChartAt_target_mem_nhdsWithin (I := I) m
  filter_upwards [hmem] with y hy
  have h1 : ((chartAt H m).extend I) (((chartAt H m).extend I).symm y) = y :=
    ((chartAt H m).extend I).right_inv hy
  simp only [comp_apply, id_eq, OpenPartialHomeomorph.extend_coe, OpenSmoothPiece.chartAt_apply,
    OpenSmoothPiece.invFun_embedding]
  simpa only [OpenPartialHomeomorph.extend_coe, comp_apply] using h1

theorem contMDiff_embedding (i : 𝒰.indexType) :
    @ContMDiff ℝ _ E _ _ H _ I (𝒰.piece i).carrier _ _ E _ _ H _ I X _ 𝒰.chartedSpace ∞ (𝒰.piece i).embedding := by
  letI := 𝒰.chartedSpace
  haveI := 𝒰.isManifold
  intro m
  rw [← contMDiffWithinAt_univ,
    contMDiffWithinAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) m)
      (IsManifold.subset_maximalAtlas (I := I) (n := ∞) (𝒰.chartAt_mem_atlas m)) (mem_chart_source H m) ((𝒰.piece i).mem_chartAt_source m)]
  refine ⟨(𝒰.piece i).isOpenEmbedding.continuous.continuousWithinAt, ?_⟩
  simp only [preimage_univ, univ_inter]
  exact contDiffWithinAt_id.congr_of_eventuallyEq (𝒰.extend_chartAt_comp_embedding_eventuallyEq_id m)
    (by simp [OpenSmoothPiece.chartAt_apply])

theorem contMDiffOn_invFun (i : 𝒰.indexType) :
    @ContMDiffOn ℝ _ E _ _ H _ I X _ 𝒰.chartedSpace E _ _ H _ I (𝒰.piece i).carrier _ _ ∞ (𝒰.piece i).invFun
      (range (𝒰.piece i).embedding) := by
  letI := 𝒰.chartedSpace
  haveI := 𝒰.isManifold
  rintro _ ⟨m, rfl⟩
  rw [contMDiffWithinAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := I) (n := ∞) (𝒰.chartAt_mem_atlas m))
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) m) ((𝒰.piece i).mem_chartAt_source m)
      (by rw [(𝒰.piece i).invFun_embedding]; exact mem_chart_source H m)]
  refine ⟨((𝒰.piece i).toOpenPartialHomeomorph.symm.continuousOn.mono
    (by rw [OpenPartialHomeomorph.symm_source, OpenSmoothPiece.toOpenPartialHomeomorph_target])).continuousWithinAt
    (mem_range_self m), ?_⟩
  have hpt : ((𝒰.piece i).localChart m).extend I ((𝒰.piece i).embedding m) = (chartAt H m).extend I m := by
    simp [OpenSmoothPiece.chartAt_apply]
  rw [hpt]
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by simp [OpenSmoothPiece.chartAt_symm_apply])
  have hmem : ((chartAt H m).extend I).target ∈
      𝓝[(((𝒰.piece i).localChart m).extend I).symm ⁻¹' range (𝒰.piece i).embedding ∩ range I] ((chartAt H m).extend I m) :=
    nhdsWithin_mono _ inter_subset_right (extChartAt_target_mem_nhdsWithin (I := I) m)
  filter_upwards [hmem] with y hy
  have h1 : ((chartAt H m).extend I) (((chartAt H m).extend I).symm y) = y :=
    ((chartAt H m).extend I).right_inv hy
  simp only [comp_apply, id_eq, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    OpenSmoothPiece.chartAt_symm_apply, OpenSmoothPiece.invFun_embedding]
  simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, comp_apply] using h1

end SmoothOpenCover

end ClassicalDifferentialTopology.ClassicalTopology
