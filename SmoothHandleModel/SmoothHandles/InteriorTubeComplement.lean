import SmoothHandleModel.SmoothHandles.InteriorBallComplement
import SmoothHandleModel.SmoothHandles.ChangeOfModelSpace

open scoped Manifold ContDiff Topology
open Set Function Topology Metric

noncomputable section

namespace SmoothHandleModel

universe u

open ClassicalDifferentialTopology.ClassicalTopology ClassicalDifferentialTopology.ClassicalTopology.ProductWithInterval SmoothOpenBallEmbedding
open scoped EuclideanSpace
open Fact.Manifold

structure OpenTubularNeighborhood (r k e : ℕ) (W P : Type u) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (e + 1)) W]
    [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [Nonempty P] where
  parametrization : P × EuclideanSpace ℝ (Fin (k + 1)) → W
  contMDiff : ContMDiff ((𝓡 r).prod (𝓡 (k + 1))) (𝓡∂ (e + 1)) ∞ parametrization
  isOpenEmbedding : IsOpenEmbedding parametrization
  contMDiffOn_symm :
    ContMDiffOn (𝓡∂ (e + 1)) ((𝓡 r).prod (𝓡 (k + 1))) ∞ (isOpenEmbedding.toOpenPartialHomeomorph parametrization).symm (range parametrization)
  range_subset_interior : range parametrization ⊆ (𝓡∂ (e + 1)).interior W
  dim_add_eq : r + k = e

namespace OpenTubularNeighborhood

variable {r k e : ℕ}

variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (e + 1)) W]
  {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [Nonempty P]
  (B : OpenTubularNeighborhood r k e W P)

def toOpenPartialHomeomorph : OpenPartialHomeomorph (P × EuclideanSpace ℝ (Fin (k + 1))) W :=
  B.isOpenEmbedding.toOpenPartialHomeomorph B.parametrization

@[simp] lemma toOpenPartialHomeomorph_symm_apply_parametrization (q : P × EuclideanSpace ℝ (Fin (k + 1))) : B.toOpenPartialHomeomorph.symm (B.parametrization q) = q :=
  B.isOpenEmbedding.toOpenPartialHomeomorph_left_inv _
lemma parametrization_toOpenPartialHomeomorph_symm {w : W} (hw : w ∈ range B.parametrization) : B.parametrization (B.toOpenPartialHomeomorph.symm w) = w :=
  B.isOpenEmbedding.toOpenPartialHomeomorph_right_inv _ hw
lemma toOpenPartialHomeomorph_target : B.toOpenPartialHomeomorph.target = range B.parametrization := B.isOpenEmbedding.toOpenPartialHomeomorph_target _
lemma injective_parametrization : Injective B.parametrization := B.isOpenEmbedding.injective
lemma continuous_parametrization : Continuous B.parametrization := B.isOpenEmbedding.continuous
lemma isOpenMap_parametrization : IsOpenMap B.parametrization := B.isOpenEmbedding.isOpenMap
lemma continuousOn_toOpenPartialHomeomorph_symm : ContinuousOn B.toOpenPartialHomeomorph.symm (range B.parametrization) := by
  rw [← B.toOpenPartialHomeomorph_target]; exact B.toOpenPartialHomeomorph.continuousOn_symm

lemma parametrization_mem_image_prod_iff {s : Set (EuclideanSpace ℝ (Fin (k + 1)))} {p : P} {y : EuclideanSpace ℝ (Fin (k + 1))} :
    B.parametrization (p, y) ∈ B.parametrization '' (univ ×ˢ s) ↔ y ∈ s := by
  rw [B.injective_parametrization.mem_set_image]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

def openTubeImage : Set W := B.parametrization '' (univ ×ˢ ball 0 1)

abbrev Exterior : Type u := ↥(B.openTubeImageᶜ)

lemma parametrization_mem_compl_openTubeImage_iff {p : P} {y : EuclideanSpace ℝ (Fin (k + 1))} : B.parametrization (p, y) ∈ B.openTubeImageᶜ ↔ 1 ≤ ‖y‖ := by
  rw [mem_compl_iff, openTubeImage, B.parametrization_mem_image_prod_iff, mem_ball_zero_iff, not_lt]

section

variable [T2Space W] [CompactSpace P]

lemma isClosed_parametrization_image_closedBall :
    IsClosed (B.parametrization '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :=
  ((isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).image B.continuous_parametrization).isClosed

def closedTubeComplement : TopologicalSpace.Opens W :=
  ⟨(B.parametrization '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))ᶜ, B.isClosed_parametrization_image_closedBall.isOpen_compl⟩

lemma mem_closedTubeComplement_iff (w : W) : w ∈ B.closedTubeComplement ↔ w ∉ B.parametrization '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  Iff.rfl

lemma parametrization_mem_closedTubeComplement_iff (p : P) (y : EuclideanSpace ℝ (Fin (k + 1))) : B.parametrization (p, y) ∈ B.closedTubeComplement ↔ 1 < ‖y‖ := by
  rw [mem_closedTubeComplement_iff, B.parametrization_mem_image_prod_iff, mem_closedBall_zero_iff, not_le]

lemma closedTubeComplement_subset_compl_openTubeImage : (B.closedTubeComplement : Set W) ⊆ B.openTubeImageᶜ :=
  compl_subset_compl.2 (image_mono (prod_mono le_rfl ball_subset_closedBall))

instance instNonemptyClosedTubeComplement : Nonempty B.closedTubeComplement :=
  ⟨⟨B.parametrization (Classical.arbitrary P, normTwoVector), by rw [parametrization_mem_closedTubeComplement_iff, norm_normTwoVector]; norm_num⟩⟩

def closedTubeComplementInclusion : B.closedTubeComplement → B.Exterior := Set.inclusion B.closedTubeComplement_subset_compl_openTubeImage

@[simp] lemma coe_closedTubeComplementInclusion (a : B.closedTubeComplement) : ((B.closedTubeComplementInclusion a : B.Exterior) : W) = a := rfl

lemma range_closedTubeComplementInclusion : range B.closedTubeComplementInclusion = {x : B.Exterior | (x : W) ∈ B.closedTubeComplement} := by
  ext x; constructor
  · rintro ⟨a, rfl⟩; exact a.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

lemma isOpenEmbedding_closedTubeComplementInclusion : IsOpenEmbedding B.closedTubeComplementInclusion :=
  ⟨IsEmbedding.inclusion B.closedTubeComplement_subset_compl_openTubeImage, by rw [range_closedTubeComplementInclusion]; exact B.closedTubeComplement.2.preimage continuous_subtype_val⟩

end

def paramPolarMap (q : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    P × EuclideanSpace ℝ (Fin (k + 1)) := (q.1.1, polarMap (q.1.2, q.2))

omit B [TopologicalSpace P] [Nonempty P] in
lemma paramPolarMap_snd (q : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    (paramPolarMap q).2 = polarMap (q.1.2, q.2) := rfl

omit B [TopologicalSpace P] [Nonempty P] in
lemma paramPolarMap_injective : Injective (paramPolarMap : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
    (Icc (0 : ℝ) 1 : Set ℝ) → P × EuclideanSpace ℝ (Fin (k + 1))) := by
  intro q q' h
  have h1 : q.1.1 = q'.1.1 := by have := congrArg Prod.fst h; exact this
  have h2 : polarMap (q.1.2, q.2) = polarMap (q'.1.2, q'.2) := by have := congrArg Prod.snd h; exact this
  obtain ⟨hv, ht⟩ := Prod.mk.inj (polarMap_injective h2)
  exact Prod.ext (Prod.ext h1 hv) ht

omit B [Nonempty P] in
lemma continuous_paramPolarMap : Continuous (paramPolarMap : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
    (Icc (0 : ℝ) 1 : Set ℝ) → P × EuclideanSpace ℝ (Fin (k + 1))) :=
  (continuous_fst.comp continuous_fst).prodMk
    (continuous_polarMap.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

def halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
    (Icc (0 : ℝ) 1 : Set ℝ)) := ⟨{q | q.2 < ⊤}, isOpen_lt continuous_snd continuous_const⟩

omit B [Nonempty P] in
lemma mem_halfOpenCollar_iff (q : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ)) :
    q ∈ (halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) ↔ (q.2 : ℝ) < 1 := by
  change q.2 < ⊤ ↔ _
  rw [← Subtype.coe_lt_coe, Set.Icc.coe_top]

instance instNonemptyProdSphereProdIco :
    Nonempty (halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) :=
  ⟨⟨((Classical.arbitrary P, northPole), ⊥), (mem_halfOpenCollar_iff _).2 (by rw [Set.Icc.coe_bot]; norm_num)⟩⟩

omit B [Nonempty P] in
lemma norm_paramPolarMap_snd_lt_two (q : ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ)))) :
    ‖(paramPolarMap (q : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ))).2‖ < 2 := by
  rw [paramPolarMap_snd, norm_polarMap]
  show 1 + ((q : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ)).2 : ℝ) < 2
  linarith [(mem_halfOpenCollar_iff _).1 q.2]

def collarMap (q : ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ)))) : B.Exterior :=
  ⟨B.parametrization (paramPolarMap (q : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ))),
    B.parametrization_mem_compl_openTubeImage_iff.2 (one_le_norm_polarMap _)⟩

@[simp] lemma coe_collarMap (q : ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ)))) :
    ((B.collarMap q : B.Exterior) : W) = B.parametrization (paramPolarMap q) := rfl

lemma injective_collarMap : Injective B.collarMap := fun _ _ h =>
  Subtype.ext (paramPolarMap_injective (B.injective_parametrization (congrArg (fun x : B.Exterior => (x : W)) h)))

lemma continuous_collarMap : Continuous B.collarMap :=
  (B.continuous_parametrization.comp (continuous_paramPolarMap.comp continuous_subtype_val)).subtype_mk _

def collarPointOfNorm (p : P) (y : EuclideanSpace ℝ (Fin (k + 1))) (h1 : 1 ≤ ‖y‖) (h2 : ‖y‖ < 2) :
    ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) :=
  ⟨((p, ((sphereProdIcoOfNorm y h1 h2 : ↥(sphereProdIco : TopologicalSpace.Opens ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ)))) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ×
      (Icc (0 : ℝ) 1 : Set ℝ)).1),
    ((sphereProdIcoOfNorm y h1 h2 : ↥sphereProdIco) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) × (Icc (0 : ℝ) 1 : Set ℝ)).2),
    (mem_halfOpenCollar_iff _).2 ((mem_sphereProdIco_iff _).1 (sphereProdIcoOfNorm y h1 h2).2)⟩

omit B [Nonempty P] in
lemma paramPolarMap_collarPointOfNorm (p : P) (y : EuclideanSpace ℝ (Fin (k + 1))) (h1 : 1 ≤ ‖y‖) (h2 : ‖y‖ < 2) :
    paramPolarMap ((collarPointOfNorm p y h1 h2 : ↥halfOpenCollar) : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ)) = (p, y) :=
  Prod.ext rfl (polarMap_sphereProdIcoOfNorm y h1 h2)

lemma range_collarMap : range B.collarMap =
    {x : B.Exterior | (x : W) ∈ B.parametrization '' (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 2)} := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    exact ⟨paramPolarMap q, ⟨mem_univ _, mem_ball_zero_iff.2 (norm_paramPolarMap_snd_lt_two q)⟩, rfl⟩
  · rintro ⟨⟨p, y⟩, ⟨-, hy⟩, hyx⟩
    rw [mem_ball_zero_iff] at hy
    have h1 : 1 ≤ ‖y‖ := by rw [← B.parametrization_mem_compl_openTubeImage_iff, hyx]; exact x.2
    refine ⟨collarPointOfNorm p y h1 hy, Subtype.ext ?_⟩
    rw [coe_collarMap, ← hyx, paramPolarMap_collarPointOfNorm]

lemma mem_image_ball_of_mem_range_collarMap {x : B.Exterior} (hx : x ∈ range B.collarMap) :
    (x : W) ∈ B.parametrization '' (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 2) := by
  rw [range_collarMap] at hx; exact hx

lemma isOpen_range_collarMap : IsOpen (range B.collarMap) := by
  rw [range_collarMap]; exact (B.isOpenMap_parametrization _ (isOpen_univ.prod isOpen_ball)).preimage continuous_subtype_val

lemma norm_bounds_of_mem_range_collarMap (x : ↥(range B.collarMap)) :
    1 ≤ ‖(B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W)).2‖ ∧ ‖(B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W)).2‖ < 2 := by
  obtain ⟨⟨p, y⟩, ⟨-, hy⟩, hyx⟩ := B.mem_image_ball_of_mem_range_collarMap x.2
  rw [← hyx, toOpenPartialHomeomorph_symm_apply_parametrization]
  exact ⟨by rw [← B.parametrization_mem_compl_openTubeImage_iff, hyx]; exact (x : B.Exterior).2, mem_ball_zero_iff.1 hy⟩

def collarMapInv (x : ↥(range B.collarMap)) : ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) :=
  collarPointOfNorm (B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W)).1 (B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W)).2
    (B.norm_bounds_of_mem_range_collarMap x).1 (B.norm_bounds_of_mem_range_collarMap x).2

lemma collarMap_collarMapInv (x : ↥(range B.collarMap)) : B.collarMap (B.collarMapInv x) = x := by
  apply Subtype.ext
  rw [coe_collarMap, collarMapInv, paramPolarMap_collarPointOfNorm, Prod.mk.eta]
  exact B.parametrization_toOpenPartialHomeomorph_symm (image_subset_range _ _ (B.mem_image_ball_of_mem_range_collarMap x.2))

lemma collarMapInv_collarMap (q : ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ)))) : B.collarMapInv ⟨B.collarMap q, mem_range_self q⟩ = q :=
  B.injective_collarMap (B.collarMap_collarMapInv ⟨B.collarMap q, mem_range_self q⟩)

lemma continuous_collarMapInv : Continuous B.collarMapInv := by
  have hq : Continuous fun x : ↥(range B.collarMap) => B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W) :=
    B.continuousOn_toOpenPartialHomeomorph_symm.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun x =>
      image_subset_range _ _ (B.mem_image_ball_of_mem_range_collarMap x.2)
  have hy : Continuous fun x : ↥(range B.collarMap) => (B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W)).2 := continuous_snd.comp hq
  have hy0 : ∀ x : ↥(range B.collarMap), (B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W)).2 ≠ 0 := fun x h => by
    have := (B.norm_bounds_of_mem_range_collarMap x).1; rw [h, norm_zero] at this; linarith
  have hn : Continuous fun x : ↥(range B.collarMap) => ‖(B.toOpenPartialHomeomorph.symm ((x : B.Exterior) : W)).2‖ := hy.norm
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk (continuous_fst.comp hq) ?_) ?_) _
  · exact ((hn.inv₀ fun x => norm_ne_zero_iff.2 (hy0 x)).smul hy).subtype_mk _
  · exact (hn.sub continuous_const).subtype_mk _

def collarHomeomorphRange : ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) ≃ₜ ↥(range B.collarMap) where
  toFun := rangeFactorization B.collarMap
  invFun := B.collarMapInv
  left_inv q := B.collarMapInv_collarMap q
  right_inv x := Subtype.ext (B.collarMap_collarMapInv x)
  continuous_toFun := B.continuous_collarMap.rangeFactorization
  continuous_invFun := B.continuous_collarMapInv

lemma isOpenEmbedding_collarMap : IsOpenEmbedding B.collarMap := by
  have : B.collarMap = ((↑) : range B.collarMap → B.Exterior) ∘ B.collarHomeomorphRange := rfl
  rw [this]
  exact B.isOpen_range_collarMap.isOpenEmbedding_subtypeVal.comp B.collarHomeomorphRange.isOpenEmbedding

variable [T2Space W] [CompactSpace P]

@[reducible] def chartedSpaceProdSphereOfDimEq : ChartedSpace (EuclideanSpace ℝ (Fin e))
    (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :=
  RealCoordinateSpaceProd.prodChartedSpace B.dim_add_eq P (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

@[reducible] def chartedSpaceHalfSpaceProdSphereProdUnitInterval : ChartedSpace (EuclideanHalfSpace (e + 1))
    ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ)) :=
  letI := B.chartedSpaceProdSphereOfDimEq; inferInstance

variable [IsManifold (𝓡 r) ∞ P]

omit [T2Space W] [CompactSpace P] in
theorem isManifold_prodSphere : letI := B.chartedSpaceProdSphereOfDimEq; IsManifold (𝓡 e) ∞ (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :=
  RealCoordinateSpaceProd.prodChartedSpace_isManifold B.dim_add_eq P (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

omit [T2Space W] [CompactSpace P] in
theorem isManifold_prodSphereProdUnitInterval : letI := B.chartedSpaceHalfSpaceProdSphereProdUnitInterval; IsManifold (𝓡∂ (e + 1)) ∞
    ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) × (Icc (0 : ℝ) 1 : Set ℝ)) := by
  let _ := B.chartedSpaceProdSphereOfDimEq; have := B.isManifold_prodSphere; exact ProductWithInterval.instIsManifoldProdUnitInterval

def prodSphereIdDiffeomorph : letI := B.chartedSpaceProdSphereOfDimEq; Diffeomorph ((𝓡 r).prod (𝓡 k)) (𝓡 e)
    (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
    (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ∞ :=
  RealCoordinateSpaceProd.prodIdDiffeomorph B.dim_add_eq P (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

omit [T2Space W] [CompactSpace P] in
@[simp] lemma prodSphereIdDiffeomorph_apply (v : P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :
    (letI := B.chartedSpaceProdSphereOfDimEq; B.prodSphereIdDiffeomorph v) = v := rfl

variable [IsManifold (𝓡∂ (e + 1)) ∞ W]

def exteriorPiece : OpenSmoothPiece (𝓡∂ (e + 1)) B.Exterior := ⟨B.closedTubeComplement, B.closedTubeComplementInclusion, B.isOpenEmbedding_closedTubeComplementInclusion⟩

def collarPiece : OpenSmoothPiece (𝓡∂ (e + 1)) B.Exterior :=
  let _ := B.chartedSpaceHalfSpaceProdSphereProdUnitInterval; have := B.isManifold_prodSphereProdUnitInterval
  ⟨↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ))), B.collarMap, B.isOpenEmbedding_collarMap⟩

omit [IsManifold (𝓡 r) ∞ P] in
@[simp] lemma exteriorPiece_embedding : B.exteriorPiece.embedding = B.closedTubeComplementInclusion := rfl
omit [IsManifold (𝓡∂ (e + 1)) ∞ W] in
omit [T2Space W] [CompactSpace P] in
@[simp] lemma collarPiece_embedding : B.collarPiece.embedding = B.collarMap := rfl

def boundaryMap (v : P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) : B.Exterior :=
  B.collarMap ⟨(v, ⊥), (mem_halfOpenCollar_iff _).2 (by rw [Set.Icc.coe_bot]; norm_num)⟩

omit [T2Space W] [CompactSpace P] [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡∂ (e + 1)) ∞ W] in
@[simp] lemma boundaryMap_coe (v : P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :
    ((B.boundaryMap v : B.Exterior) : W) = B.parametrization (v.1, v.2) := by
  show B.parametrization (paramPolarMap ((v, ⊥) : (P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
      (Icc (0 : ℝ) 1 : Set ℝ))) = B.parametrization (v.1, v.2)
  rw [paramPolarMap, polarMap, Set.Icc.coe_bot, add_zero, one_smul]

omit [T2Space W] [CompactSpace P] [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡∂ (e + 1)) ∞ W] in
lemma boundaryMap_eq_collarMap_comp : B.boundaryMap = B.collarMap ∘ fun v : P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) =>
    (⟨bottomInclusion v, (mem_halfOpenCollar_iff _).2 (by rw [bottomInclusion_apply, Set.Icc.coe_bot]; norm_num)⟩ :
      ↥(halfOpenCollar : TopologicalSpace.Opens ((P × (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ×
        (Icc (0 : ℝ) 1 : Set ℝ)))) := rfl

variable [T2Space P]

section

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]

def liftOfAvoidClosedTube (g : Y → W) (hg : ∀ y, g y ∈ B.closedTubeComplement) : Y → B.Exterior := B.closedTubeComplementInclusion ∘ fun y => ⟨g y, hg y⟩

omit [IsManifold (𝓡 r) ∞ P] [IsManifold (𝓡∂ (e + 1)) ∞ W] [T2Space P] [TopologicalSpace Y] in
@[simp] lemma liftOfAvoidClosedTube_coe (g : Y → W) (hg : ∀ y, g y ∈ B.closedTubeComplement) (y : Y) : ((B.liftOfAvoidClosedTube g hg y : B.Exterior) : W) = g y := rfl

end

end OpenTubularNeighborhood

end SmoothHandleModel

end
