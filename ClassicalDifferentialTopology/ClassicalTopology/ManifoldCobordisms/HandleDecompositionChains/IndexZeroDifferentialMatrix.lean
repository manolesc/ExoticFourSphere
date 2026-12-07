import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.HandleChainComplex
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DiscBoundaryConnectingHom
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.IndexZeroBoundarySign
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DescendingDiscShrinking
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.AttachingSphereIntersection
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularDifferentialSublevel
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BoundaryCoefficientIntersectionNumber

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology
open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

namespace IndexZeroBoundaryCoefficient

open NondegenerateHeightFunction NondegenerateHeightFunction.DescendingDiscData

section

open IndexWindowData ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ}
  (D : IndexWindowData T ξ lam0) (p : T.CriticalPointOfIndex lam0) {a : ℝ} (w : D.toDiscFamily.BandWidth a p) (ha : a < T.toFun p.1)
  (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

theorem coefficient_pointClass_of_not_mem (z : ↥(T.toFun ⁻¹' Iic D.upperLevel)) (hz : z ∉ D.ascendingPieceInSublevel p w) :
    CategoryStruct.comp (pointClass Cat R (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) z)
      (CategoryStruct.comp (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) 0)
        (D.coefficient p w Cat R ha 0)) = 0 := by
  rw [IndexWindowData.coefficient, NondegenerateHeightFunction.CocoreData.coefficientMap]
  simp only [Category.assoc]
  slice_lhs 2 3 => erw [toRelativeSingularHomology_naturality]
  simp only [Category.assoc]
  have hpt : pointClass Cat R (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) z =
      CategoryStruct.comp (pointClass Cat R (TopCat.of ↥((D.ascendingPieceInSublevel p w)ᶜ)) ⟨z, hz⟩)
        (singularHomologyMap Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ) 0) := by
    rw [pointClass_comp_singularHomologyMap]; rfl
  erw [show inclusionHomologyMap Cat R (𝟙 (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel))) 0 = 𝟙 _ from singularHomologyMap_id Cat R _ 0, Category.id_comp]
  rw [hpt]
  slice_lhs 2 3 => erw [show singularHomologyMap Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ) 0 = inclusionHomologyMap Cat R _ 0 from rfl,
    singularHomologyMap_toRelativeSingularHomology_eq_zero]
  simp only [zero_comp, comp_zero]

theorem coefficient_pointClass_of_mem_flowBox (z : ↥(T.toFun ⁻¹' Iic D.upperLevel)) (hz : z ∈ D.flowBoxInSublevel p w) :
    CategoryStruct.comp (pointClass Cat R (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) z)
      (CategoryStruct.comp (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) 0)
        (D.coefficient p w Cat R ha 0)) =
      CategoryStruct.comp (pointClass Cat R (TopCat.of (EuclideanSpace ℝ (Fin lam0))) (D.flowBoxCoordInSublevel p w ⟨z, hz⟩))
        (toRelativeSingularHomology Cat R (puncturedInclusion lam0) 0) := by
  rw [IndexWindowData.coefficient, NondegenerateHeightFunction.CocoreData.coefficientMap]
  simp only [Category.assoc]
  slice_lhs 2 3 => erw [toRelativeSingularHomology_naturality]
  simp only [Category.assoc]
  erw [show inclusionHomologyMap Cat R (𝟙 (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel))) 0 = 𝟙 _ from singularHomologyMap_id Cat R _ 0, Category.id_comp]
  have hpt : pointClass Cat R (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) z =
      CategoryStruct.comp (pointClass Cat R (TopCat.of ↥(D.flowBoxInSublevel p w)) ⟨z, hz⟩)
        (singularHomologyMap Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.flowBoxInSublevel p w)) 0) := by
    rw [pointClass_comp_singularHomologyMap]; rfl
  have hexc : CategoryStruct.comp (toRelativeSingularHomology Cat R (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ (D.flowBoxInSublevel p w)) 0)
      (D.flowBoxExcision p w Cat R 0).hom =
      CategoryStruct.comp (singularHomologyMap Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.flowBoxInSublevel p w)) 0)
        (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ) 0) := by
    rw [IndexWindowData.flowBoxExcision, NondegenerateHeightFunction.CocoreData.flowBoxExcision, excisionIso_hom, toRelativeSingularHomology_naturality]; rfl
  rw [hpt]
  slice_lhs 2 3 => rw [← hexc]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  rw [NondegenerateHeightFunction.CocoreData.flowBoxCoordHomologyMap]
  erw [toRelativeSingularHomology_naturality]
  rw [← Category.assoc, singularHomologyMap_of_pair_eq, pointClass_comp_singularHomologyMap]
  rfl

end

section

open IndexWindowData ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology NondegenerateHeightFunction.DescendingDiscData

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun}
  (D : IndexWindowData T ξ 0) (p : T.CriticalPointOfIndex 0) (q : T.CriticalPointOfIndex 1)
  (Lr : D.toDiscFamily.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex 0, D.toDiscFamily.BandWidth Lr.value p)
  (U : D.NextIndexUpperLevel) (wd' : ∀ q : T.CriticalPointOfIndex 1, (D.nextIndexDescendingDiscData U).BandWidth (D.nextIndexCollarLevel U).value q)

lemma diskToLocalHomology_generator_zero : (diskToLocalHomology (ModuleCat.{0} ℤ) intModule 0 0) (diskRelativeGenerator (lam0 := 0)) =
    (localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).inv (1 : ℤ) := by
  rw [localHomologyTopIso, Iso.trans_inv, Iso.symm_inv, relativeHomologyDiskIsoLocalHomology, asIso_hom, ModuleCat.comp_apply]; rfl

theorem coefficient_eq_repr_smul_of_index_zero (B : Module.Basis (T.CriticalPointOfIndex 0) ℤ
      ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) 0))
    (hB : ∀ p, B p = (D.toDiscFamily.descendingDiscHomologyMap Lr wd (ModuleCat.{0} ℤ) integerCoefficients p 0) diskRelativeGenerator) (ha : Lr.value < T.toFun p.1)
    (x : ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) 0)) :
    (D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha 0) x = (B.repr x p) • (localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).inv (1 : ℤ) := by
  classical
  let F : ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) 0) →ₗ[ℤ]
      ↑(localHomology (ModuleCat.{0} ℤ) intModule 0 0) := (D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha 0).hom
  let G : ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) 0) →ₗ[ℤ]
      ↑(localHomology (ModuleCat.{0} ℤ) intModule 0 0) :=
    (LinearMap.toSpanSingleton ℤ _ ((localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).inv (1 : ℤ))).comp (B.coord p)
  have hFG : F = G := by
    refine B.ext fun p' => ?_
    have hF : F (B p') = (CategoryStruct.comp (D.descendingDiscClass Lr wd (ModuleCat.{0} ℤ) intModule p' 0)
        (D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha 0)) diskRelativeGenerator := by
      rw [hB]; rfl
    rw [hF]
    simp only [G, LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.toSpanSingleton_apply,
      Finsupp.single_apply]
    by_cases hp : p' = p
    · rw [hp, D.descendingDiscClass_comp_coefficient_self Lr wd (ModuleCat.{0} ℤ) intModule p ha, if_pos rfl]
      erw [one_smul]
      exact diskToLocalHomology_generator_zero
    · rw [D.descendingDiscClass_comp_coefficient_of_ne Lr wd (ModuleCat.{0} ℤ) intModule hp, if_neg hp,
        ← LinearMap.toSpanSingleton_apply ℤ _ ((localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).inv (1 : ℤ)) 0, map_zero]
      rfl
  have := congrArg (fun f => f x) hFG
  simp only [F, G, LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.toSpanSingleton_apply] at this
  rw [this, ← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]

def zeroSphereEndpoint (b : Bool) : unitSphere 0 := diskBoundaryHomeomorphUnitSphere 0 (intervalBoundaryPoint b)

lemma realSign_zeroSphereEndpoint_true : realSign ((zeroSphereEndpoint true : EuclideanSpace ℝ (Fin 1)) 0) = 1 := by
  change realSign ((EuclideanSpace.single (0 : Fin 1) (if true then (1 : ℝ) else -1)) 0) = _
  simp [realSign]

lemma realSign_zeroSphereEndpoint_false : realSign ((zeroSphereEndpoint false : EuclideanSpace ℝ (Fin 1)) 0) = -1 := by
  change realSign ((EuclideanSpace.single (0 : Fin 1) (if false then (1 : ℝ) else -1)) 0) = _
  simp [realSign]

def stableSphereIntersectionIndicator (x : unitSphere 0) : ℤ := by classical exact if x ∈ D.stableSphereIntersection p q then 1 else 0

lemma iso_hom_smul_inv_apply_one {M : ModuleCat.{0} ℤ} (e : M ≅ intModule) (c : ℤ) : e.hom ((c • e.inv) (1 : ℤ)) = c := by
  rw [show (c • e.inv) (1 : ℤ) = c • e.inv (1 : ℤ) from rfl, show e.hom (c • e.inv (1 : ℤ)) = c • e.hom (e.inv (1 : ℤ)) from
    map_zsmul e.hom.hom c _, ← ModuleCat.comp_apply, e.inv_hom_id]
  change c • (1 : ℤ) = c; rw [zsmul_eq_mul, mul_one]; rfl

theorem coefficient_boundary_upperDiscClass_index_zero (ha : Lr.value < T.toFun p.1) (a u : ℤˣ)
    (haδ : (pairConnectingHom (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of (disk 1)) (diskBoundary 1)) (subspaceInclusion_injective _ _) 1 0 rfl)
        (diskRelativeGenerator (lam0 := 1)) = (a : ℤ) • ((pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint true)) (1 : ℤ) -
        (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint false)) (1 : ℤ)))
    (hu : ∀ v : EuclideanSpace ℝ (Fin 0), CategoryStruct.comp (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of (EuclideanSpace ℝ (Fin 0))) v)
      (toRelativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (puncturedInclusion 0) 0) = (u : ℤ) • (localHomologyTopIso (ModuleCat.{0} ℤ) integerCoefficients 0).inv) :
    (localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).hom ((D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha 0)
        ((CategoryStruct.comp (D.sublevelTripleConnectingHom Lr U (ModuleCat.{0} ℤ) intModule 0) (D.middleLowerRelativeHomologyIso Lr U (ModuleCat.{0} ℤ) intModule 0).hom)
          ((D.nextIndexDiscClass U wd' (ModuleCat.{0} ℤ) intModule q 1) (diskRelativeGenerator (lam0 := 1))))) =
      (a : ℤ) * u * (stableSphereIntersectionIndicator D p q (zeroSphereEndpoint true) - stableSphereIntersectionIndicator D p q (zeroSphereEndpoint false)) := by
  classical
  have h1 := D.nextIndexDiscClass_comp_tripleConnectingHom Lr U wd' (ModuleCat.{0} ℤ) intModule q 0
  have h1' := congrArg (fun f => (ModuleCat.Hom.hom f) (diskRelativeGenerator (lam0 := 1))) h1
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1'
  erw [h1', haδ]
  have hpt : ∀ b : Bool, (localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).hom ((D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha 0)
      ((toRelativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) 0)
        ((singularHomologyMap (ModuleCat.{0} ℤ) intModule (TopCat.ofHom (D.nextIndexDiscBoundaryMap U wd' q)) 0)
          ((pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint b)) (1 : ℤ))))) =
      (u : ℤ) * stableSphereIntersectionIndicator D p q (zeroSphereEndpoint b) := by
    intro b
    have hz : (singularHomologyMap (ModuleCat.{0} ℤ) intModule (TopCat.ofHom (D.nextIndexDiscBoundaryMap U wd' q)) 0) ((pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(diskBoundary 1)) (intervalBoundaryPoint b)) (1 : ℤ))
        = (pointClass (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.stableSphereInMiddleSublevel q (zeroSphereEndpoint b))) (1 : ℤ) := by
      rw [← ModuleCat.comp_apply, pointClass_comp_singularHomologyMap, D.nextIndexDiscBoundaryMap_eq_stableSphereInMiddleSublevel_comp U wd' q]; rfl
    rw [hz]
    by_cases hmem : zeroSphereEndpoint b ∈ D.stableSphereIntersection p q
    · have hA : D.stableSphereInMiddleSublevel q (zeroSphereEndpoint b) ∈ D.ascendingPieceInSublevel p (wd p) := (D.stableSphereInMiddleSublevel_mem_iff p (wd p) q _).2 hmem
      have e := coefficient_pointClass_of_mem_flowBox D p (wd p) ha (ModuleCat.{0} ℤ) intModule _ (D.ascendingPieceInSublevel_subset_flowBoxInSublevel p (wd p) hA)
      rw [hu] at e
      have e' := congrArg (fun f => (localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).hom ((ModuleCat.Hom.hom f) (1 : ℤ))) e
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e'
      rw [stableSphereIntersectionIndicator, if_pos hmem, mul_one]
      exact e'.trans (iso_hom_smul_inv_apply_one _ _)
    · have hA : D.stableSphereInMiddleSublevel q (zeroSphereEndpoint b) ∉ D.ascendingPieceInSublevel p (wd p) := fun h => hmem ((D.stableSphereInMiddleSublevel_mem_iff p (wd p) q _).1 h)
      have e := coefficient_pointClass_of_not_mem D p (wd p) ha (ModuleCat.{0} ℤ) intModule _ hA
      have e' := congrArg (fun f => (localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).hom ((ModuleCat.Hom.hom f) (1 : ℤ))) e
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at e'
      rw [stableSphereIntersectionIndicator, if_neg hmem, mul_zero]
      exact e'
  simp only [map_zsmul, map_sub]
  erw [hpt true, hpt false]
  simp only [smul_eq_mul]
  ring

end

section

open IndexWindowData ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology NondegenerateHeightFunction.DescendingDiscData ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun}
  {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)} (D : HandleDecompositionData T ξ oW)

def boolEquivUnitSphereZero : Bool ≃ unitSphere 0 where
  toFun := zeroSphereEndpoint
  invFun x := decide (0 < (x : EuclideanSpace ℝ (Fin 1)) 0)
  left_inv b := by
    cases b <;>
    · change decide (0 < (EuclideanSpace.single (0 : Fin 1) (if _ then (1 : ℝ) else -1)) 0) = _
      simp
  right_inv x := by
    have h := eq_intervalBoundaryPoint_decide_pos ((diskBoundaryHomeomorphUnitSphere 0).symm x)
    have h' : x = diskBoundaryHomeomorphUnitSphere 0 (intervalBoundaryPoint (decide (0 < (x : EuclideanSpace ℝ (Fin 1)) 0))) := by
      conv_lhs => rw [← (diskBoundaryHomeomorphUnitSphere 0).apply_symm_apply x, h]
      rfl
    exact h'.symm

lemma finsum_subtype_zeroSphere (s : Set (unitSphere 0)) (g : unitSphere 0 → ℤ) [DecidablePred (· ∈ s)] :
    ∑ᶠ x : s, g x.1 = (if zeroSphereEndpoint true ∈ s then g (zeroSphereEndpoint true) else 0) + (if zeroSphereEndpoint false ∈ s then g (zeroSphereEndpoint false) else 0) := by
  classical
  letI : Fintype (unitSphere 0) := Fintype.ofFinite _
  rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def, finsum_eq_sum_of_fintype, ← boolEquivUnitSphereZero.sum_comp, Fintype.sum_bool]
  simp only [Set.indicator_apply]
  rfl

theorem unnormalizedDifferentialMatrix_zero_eq_unit_mul [Nonempty (T.CriticalPointOfIndex 0)] (ρ : ℤˣ)
    (hρ : ∀ (p : T.CriticalPointOfIndex 0) (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((D.indexWindowData 0 (Nat.zero_le n)).unstableSphereDim + 1))) 1),
      mapOrientationSign ((D.indexWindowData 0 (Nat.zero_le n)).unstableSphereOrientation p) (D.indexWindowData 0 (Nat.zero_le n)).levelOrientation ((D.indexWindowData 0 (Nat.zero_le n)).sphereToLevelSet p)
        (D.indexWindowData 0 (Nat.zero_le n)).unstableSphereDim_add_index_eq c = ρ * ((D.adaptedChart p).orientationSign oW : ℤ))
    (p : T.CriticalPointOfIndex 0) (q : T.CriticalPointOfIndex 1) :
    D.unnormalizedDifferentialMatrix 0 p q = (connectingHomGeneratorSign * pointClassLocalHomologySign * ρ : ℤˣ) * D.boundaryMatrix 0 p q := by
  classical
  have haδ := pairConnectingHom_diskRelativeGenerator_eq
  have hu := pointClass_comp_toRelativeSingularHomology_eq
  set a := connectingHomGeneratorSign
  set u := pointClassLocalHomologySign
  set W := D.indexWindowData 0 (Nat.zero_le n) with hW
  let Lr := (D.indexWindowLowerRegularLevel 0 (Nat.zero_le n)).toCollarLevel
  let U := D.indexWindowUpperLevel 0 (Nat.zero_le n)
  have ha : Lr.value < T.toFun p.1 := by
    change D.regularLevel 0 < T.toFun p.1; have := (D.criticalValue_between_regularLevels p.1 p.mem_criticalSet).1; rw [p.index_eq] at this; exact this
  have hL : D.unnormalizedDifferentialMatrix 0 p q = (D.descendingDiscBasis 0 (by omega)).repr
      ((CategoryStruct.comp (W.sublevelTripleConnectingHom Lr U (ModuleCat.{0} ℤ) intModule 0) (W.middleLowerRelativeHomologyIso Lr U (ModuleCat.{0} ℤ) intModule 0).hom)
        ((W.nextIndexDiscClass U (D.bandWidths 1 (by omega)) (ModuleCat.{0} ℤ) intModule q 1) (diskRelativeGenerator (lam0 := 1)))) p := by
    change LinearMap.toMatrix (D.rawCellBasis 1) (D.rawCellBasis 0) (D.integralCellularDifferential 0).hom p q = _
    rw [LinearMap.toMatrix_apply]
    have hB1 : D.rawCellBasis 0 = (D.descendingDiscBasis 0 (by omega)).map (D.layerHomologyIsoSublevel 0 (by omega) 0).toLinearEquiv.symm := by
      rw [HandleDecompositionData.rawCellBasis, dif_pos]
    have hB2 : D.rawCellBasis 1 = (D.descendingDiscBasis 1 (by omega)).map (D.layerHomologyIsoSublevel 1 (by omega) 1).toLinearEquiv.symm := by
      rw [HandleDecompositionData.rawCellBasis, dif_pos]
    rw [hB1, hB2, Module.Basis.map_apply, Module.Basis.map_repr]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Iso.toLinearEquiv_apply]
    have key := D.layerHomologyIsoSublevel_conj_cellularDifferential 0 (Nat.zero_le n)
    have key' : ∀ x, (D.layerHomologyIsoSublevel 0 (by omega) 0).hom.hom ((D.integralCellularDifferential 0).hom ((D.layerHomologyIsoSublevel 1 (by omega) 1).inv.hom x)) =
        (CategoryStruct.comp (W.sublevelTripleConnectingHom Lr U (ModuleCat.{0} ℤ) intModule 0) (W.middleLowerRelativeHomologyIso Lr U (ModuleCat.{0} ℤ) intModule 0).hom) x := by
      intro x
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) x
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h
    rw [show (D.layerHomologyIsoSublevel 1 (by omega) 1).toLinearEquiv.symm (D.descendingDiscBasis 1 (by omega) q) =
        (D.layerHomologyIsoSublevel 1 (by omega) 1).inv (D.descendingDiscBasis 1 (by omega) q) from rfl]
    erw [key']
    rw [D.layerBasis_apply 1 (by omega) q]
    rfl
  have hcoord : D.unnormalizedDifferentialMatrix 0 p q = a * u * (stableSphereIntersectionIndicator W p q (zeroSphereEndpoint true) - stableSphereIntersectionIndicator W p q (zeroSphereEndpoint false)) := by
    have hc := coefficient_boundary_upperDiscClass_index_zero W p q Lr (D.bandWidths 0 (by omega)) U (D.bandWidths 1 (by omega)) ha a u haδ hu
    rw [coefficient_eq_repr_smul_of_index_zero W p Lr (D.bandWidths 0 (by omega)) (D.descendingDiscBasis 0 (by omega)) (D.layerBasis_apply 0 (by omega)) ha,
      map_zsmul] at hc
    have hii : (localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).hom ((localHomologyTopIso (ModuleCat.{0} ℤ) intModule 0).inv (1 : ℤ)) = 1 := by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]; rfl
    erw [hii] at hc
    rw [zsmul_eq_mul, mul_one] at hc
    rw [hL]
    exact hc
  have hM : D.intersectionMatrix 0 (Nat.zero_le n) p q = ρ * ((D.adaptedChart p).orientationSign oW : ℤ) * (stableSphereIntersectionIndicator W p q (zeroSphereEndpoint true) - stableSphereIntersectionIndicator W p q (zeroSphereEndpoint false)) := by
    rw [show D.intersectionMatrix 0 (Nat.zero_le n) p q = intersectionNumber (W.unstableSphereOrientation p) (W.stableSphereOrientation q) W.levelOrientation (W.sphereToLevelSet p) (W.stableSphere q) W.unstableSphereDim_add_index_eq from rfl,
      show W.stableSphereOrientation q = standardSphereOrientation 0 from rfl,
      intersectionNumber_unitSphere_zero (W.unstableSphereOrientation p) W.levelOrientation (W.sphereToLevelSet p) (W.stableSphere q) W.unstableSphereDim_add_index_eq ((W.criticalPointBelowLevel p).unstableSphere_injective W.index_add_succ_eq_finrank (W.unstableSphereRadii p))]
    rw [finsum_congr (fun x => by rw [hρ p]),
      show (∑ᶠ x : {x : unitSphere 0 // W.stableSphere q x ∈ range (W.sphereToLevelSet p)}, (ρ : ℤ) * ((D.adaptedChart p).orientationSign oW : ℤ) * realSign ((x.1 : EuclideanSpace ℝ (Fin 1)) 0))
        = ∑ᶠ x : ↥{x : unitSphere 0 | W.stableSphere q x ∈ range (W.sphereToLevelSet p)}, (fun y => (ρ : ℤ) * ((D.adaptedChart p).orientationSign oW : ℤ) * realSign ((y : EuclideanSpace ℝ (Fin 1)) 0)) x.1 from rfl]
    erw [finsum_subtype_zeroSphere {x : unitSphere 0 | W.stableSphere q x ∈ range (W.sphereToLevelSet p)}
      (fun y => (ρ : ℤ) * ((D.adaptedChart p).orientationSign oW : ℤ) * realSign ((y : EuclideanSpace ℝ (Fin 1)) 0))]
    have hhit : ∀ x : unitSphere 0, x ∈ {x : unitSphere 0 | W.stableSphere q x ∈ range (W.sphereToLevelSet p)} ↔ x ∈ W.stableSphereIntersection p q := fun x => by
      constructor
      · rintro ⟨c, hc⟩; exact ⟨(c, x), hc, rfl⟩
      · rintro ⟨⟨c, x'⟩, hc, rfl⟩; exact ⟨c, hc⟩
    simp only [Set.mem_setOf_eq] at hhit
    simp only [Set.mem_setOf_eq, hhit, stableSphereIntersectionIndicator, realSign_zeroSphereEndpoint_true, realSign_zeroSphereEndpoint_false]
    split_ifs <;> ring
  rw [hcoord, HandleDecompositionData.boundaryMatrix, dif_pos (Nat.zero_le n), hM]
  have heta : (HandleDecompositionData.degreeSign n 0 : ℤ) = 1 := by simp [HandleDecompositionData.degreeSign]
  rw [heta, Units.val_mul, Units.val_mul]
  have hρ2 : (ρ : ℤ) * ρ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hc2 : ((D.adaptedChart p).orientationSign oW : ℤ) * ((D.adaptedChart p).orientationSign oW : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  set H := stableSphereIntersectionIndicator W p q (zeroSphereEndpoint true) - stableSphereIntersectionIndicator W p q (zeroSphereEndpoint false)
  set cs : ℤ := ((D.adaptedChart p).orientationSign oW : ℤ)
  linear_combination (-(a : ℤ) * u * H * (cs * cs)) * hρ2 + (-(a : ℤ) * u * H) * hc2

end

end IndexZeroBoundaryCoefficient

namespace HandleDecompositionData

open IndexWindowData NondegenerateHeightFunction ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
  ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun}
  {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)} (D : HandleDecompositionData T ξ oW)

theorem unnormalizedDifferentialMatrix_succ_eq_of_const (l : ℕ) (hln : l + 1 ≤ n) [Nonempty (T.CriticalPointOfIndex (l + 1))]
    (x₀ : Sphere l) (p : T.CriticalPointOfIndex (l + 1)) (q : T.CriticalPointOfIndex (l + 1 + 1))
    (hx₀ : ∀ x ∈ (D.indexWindowData (l + 1) (by omega)).stableSphereIntersection p q, x ≠ -x₀)
    (hconst : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((D.indexWindowData (l + 1) hln).unstableSphereDim + 1))) 1,
      (D.indexWindowData (l + 1) hln).unstableSphereSign p (D.bandWidths (l + 1) (by omega) p) u = (D.indexWindowData (l + 1) hln).unstableSphereSignAtBasePoint p (D.bandWidths (l + 1) (by omega) p)) :
    D.unnormalizedDifferentialMatrix (l + 1) p q =
      (D.indexWindowData (l + 1) (by omega)).stableSphereSign q x₀ * (D.indexWindowData (l + 1) (by omega)).unstableSphereSignAtBasePoint p (D.bandWidths (l + 1) (by omega) p) *
        D.intersectionMatrix (l + 1) (by omega) p q := by
  have hrepr := (D.indexWindowData (l + 1) (by omega)).repr_connectingHom_nextIndexDiscClass_of_sign_const p q (D.indexWindowLowerRegularLevel (l + 1) (by omega)).toCollarLevel
    (D.bandWidths (l + 1) (by omega)) (D.indexWindowUpperLevel (l + 1) (by omega)) (D.bandWidths (l + 1 + 1) (by omega))
    hconst x₀ hx₀
    (by show D.regularLevel (l + 1) < T.toFun p.1; have := (D.criticalValue_between_regularLevels p.1 p.mem_criticalSet).1; rw [p.index_eq] at this; exact this)
    (D.descendingDiscBasis (l + 1) (by omega)) (D.layerBasis_apply (l + 1) (by omega))
  rw [show D.intersectionMatrix (l + 1) (by omega) p q = intersectionNumber ((D.indexWindowData (l + 1) (by omega)).unstableSphereOrientation p)
      ((D.indexWindowData (l + 1) (by omega)).stableSphereOrientation q) (D.indexWindowData (l + 1) (by omega)).levelOrientation ((D.indexWindowData (l + 1) (by omega)).sphereToLevelSet p)
      ((D.indexWindowData (l + 1) (by omega)).stableSphere q) (D.indexWindowData (l + 1) (by omega)).unstableSphereDim_add_index_eq from rfl]
  erw [← hrepr]
  show LinearMap.toMatrix (D.rawCellBasis (l + 1 + 1)) (D.rawCellBasis (l + 1)) (D.integralCellularDifferential (l + 1)).hom p q = _
  rw [LinearMap.toMatrix_apply]
  have hB1 : D.rawCellBasis (l + 1) = (D.descendingDiscBasis (l + 1) (by omega)).map (D.layerHomologyIsoSublevel (l + 1) (by omega) (l + 1)).toLinearEquiv.symm := by
    rw [rawCellBasis, dif_pos]
  have hB2 : D.rawCellBasis (l + 1 + 1) = (D.descendingDiscBasis (l + 1 + 1) (by omega)).map (D.layerHomologyIsoSublevel (l + 1 + 1) (by omega) (l + 1 + 1)).toLinearEquiv.symm := by
    rw [rawCellBasis, dif_pos]
  rw [hB1, hB2, Module.Basis.map_apply, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Iso.toLinearEquiv_apply]
  have key := D.layerHomologyIsoSublevel_conj_cellularDifferential (l + 1) (by omega)
  have key' : ∀ x, (D.layerHomologyIsoSublevel (l + 1) (by omega) (l + 1)).hom.hom ((D.integralCellularDifferential (l + 1)).hom ((D.layerHomologyIsoSublevel (l + 1 + 1) (by omega) (l + 1 + 1)).inv.hom x)) =
      (D.indexWindowData (l + 1) (by omega)).connectingLinearMap (D.indexWindowLowerRegularLevel (l + 1) (by omega)).toCollarLevel (D.indexWindowUpperLevel (l + 1) (by omega)) x := by
    intro x
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  rw [show (D.layerHomologyIsoSublevel (l + 1 + 1) (by omega) (l + 1 + 1)).toLinearEquiv.symm (D.descendingDiscBasis (l + 1 + 1) (by omega) q) =
      (D.layerHomologyIsoSublevel (l + 1 + 1) (by omega) (l + 1 + 1)).inv (D.descendingDiscBasis (l + 1 + 1) (by omega) q) from rfl]
  erw [key']
  rw [D.layerBasis_apply (l + 1 + 1) (by omega) q]
  rfl

end HandleDecompositionData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
