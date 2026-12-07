import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.SmoothOpenCover
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace SmoothHandleModel

universe u

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

variable (I) in
structure IsDiffeomorphismOntoOpen [Nonempty M] (f : M → X) : Prop where
  contMDiff : ContMDiff I I ∞ f
  isOpenEmbedding : IsOpenEmbedding f
  contMDiffOn_symm : ContMDiffOn I I ∞ (isOpenEmbedding.toOpenPartialHomeomorph f).symm (range f)

theorem contMDiffWithinAt_codRestrict_opens_iff
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM M']
    {m : WithTop ℕ∞} {U : TopologicalSpace.Opens X} {g : M' → X} (hg : ∀ y, g y ∈ U) {s : Set M'} {x : M'} :
    ContMDiffWithinAt IM I m (fun y => (⟨g y, hg y⟩ : U)) s x ↔ ContMDiffWithinAt IM I m g s x := by
  constructor
  · intro h
    rw [contMDiffWithinAt_iff_target] at h ⊢
    exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.1 h.1, h.2⟩
  · intro h
    rw [contMDiffWithinAt_iff_target] at h ⊢
    exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, h.2⟩

namespace IsDiffeomorphismOntoOpen

variable [Nonempty M] {f : M → X} (hf : IsDiffeomorphismOntoOpen I f)
include hf

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]

def toOpenPartialHomeomorph : OpenPartialHomeomorph M X := hf.isOpenEmbedding.toOpenPartialHomeomorph f

@[simp] lemma toOpenPartialHomeomorph_apply (m : M) : hf.toOpenPartialHomeomorph m = f m := rfl
@[simp] lemma toOpenPartialHomeomorph_source : hf.toOpenPartialHomeomorph.source = univ := hf.isOpenEmbedding.toOpenPartialHomeomorph_source f
@[simp] lemma toOpenPartialHomeomorph_target : hf.toOpenPartialHomeomorph.target = range f := hf.isOpenEmbedding.toOpenPartialHomeomorph_target f
@[simp] lemma toOpenPartialHomeomorph_symm_apply_apply (m : M) : hf.toOpenPartialHomeomorph.symm (f m) = m :=
  hf.isOpenEmbedding.toOpenPartialHomeomorph_left_inv f
lemma apply_toOpenPartialHomeomorph_symm {x : X} (hx : x ∈ range f) : f (hf.toOpenPartialHomeomorph.symm x) = x :=
  hf.isOpenEmbedding.toOpenPartialHomeomorph_right_inv f hx

def toPartialDiffeomorph : PartialDiffeomorph I I M X ∞ where
  toPartialEquiv := hf.toOpenPartialHomeomorph.toPartialEquiv
  open_source := hf.toOpenPartialHomeomorph.open_source
  open_target := hf.toOpenPartialHomeomorph.open_target
  contMDiffOn_toFun := by
    rw [show hf.toOpenPartialHomeomorph.toPartialEquiv.source = univ from hf.toOpenPartialHomeomorph_source]
    exact hf.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    rw [show hf.toOpenPartialHomeomorph.toPartialEquiv.target = range f from hf.toOpenPartialHomeomorph_target]
    exact hf.contMDiffOn_symm

lemma isLocalDiffeomorph : IsLocalDiffeomorph I I ∞ f :=
  fun m => ⟨hf.toPartialDiffeomorph, by simp [toPartialDiffeomorph], fun _ _ => rfl⟩

lemma preimage_boundary : f ⁻¹' I.boundary X = I.boundary M :=
  hf.isLocalDiffeomorph.preimage_boundary (by simp)

lemma apply_mem_boundary_iff (m : M) : f m ∈ I.boundary X ↔ m ∈ I.boundary M := by
  rw [← hf.preimage_boundary]; rfl

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J' : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] in
theorem contMDiffOn_range_iff {g : X → N} : ContMDiffOn I J' ∞ g (range f) ↔ ContMDiff I J' ∞ (g ∘ f) := by
  refine ⟨fun h => h.comp_contMDiff hf.contMDiff fun m => mem_range_self m, fun h => ?_⟩
  exact (h.comp_contMDiffOn hf.contMDiffOn_symm).congr fun x hx => (congrArg g (hf.apply_toOpenPartialHomeomorph_symm hx)).symm

end IsDiffeomorphismOntoOpen

namespace IsDiffeomorphismOntoOpen

theorem subtypeVal (U : TopologicalSpace.Opens X) [Nonempty U] :
    IsDiffeomorphismOntoOpen I (Subtype.val : U → X) where
  contMDiff := contMDiff_subtype_val
  isOpenEmbedding := U.2.isOpenEmbedding_subtypeVal
  contMDiffOn_symm := by
    intro x hx
    set loc := U.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X) with hloc
    have hmem : ∀ y, ((loc.symm y : U) : X) ∈ U := fun y => (loc.symm y).2
    have key : ContMDiffWithinAt I I ∞ (fun y => ((loc.symm y : U) : X)) (range (Subtype.val : U → X)) x := by
      refine contMDiffWithinAt_id.congr (fun y hy => ?_) ?_
      · exact U.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (f := Subtype.val) hy
      · exact U.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (f := Subtype.val) hx
    exact (contMDiffWithinAt_codRestrict_opens_iff hmem).2 key

theorem smoothOpenCover_embedding {X' : Type u} [TopologicalSpace X'] (𝒰 : ClassicalDifferentialTopology.ClassicalTopology.SmoothOpenCover I X') (i : 𝒰.indexType) :
    letI := 𝒰.chartedSpace
    IsDiffeomorphismOntoOpen I (𝒰.piece i).embedding := by
  let _ := 𝒰.chartedSpace
  exact ⟨𝒰.contMDiff_embedding i, (𝒰.piece i).isOpenEmbedding, 𝒰.contMDiffOn_invFun i⟩

end IsDiffeomorphismOntoOpen

end

end SmoothHandleModel

end
