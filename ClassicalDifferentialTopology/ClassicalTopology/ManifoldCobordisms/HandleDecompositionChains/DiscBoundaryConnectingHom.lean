import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DescendingDiscShrinking
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TripleLongExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.SphereLocalHomologyGenerator
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ}
  (D : IndexWindowData T ξ lam0) (L : D.toDiscFamily.CollarLevel) (U : D.NextIndexUpperLevel)
  (wd' : ∀ q : T.CriticalPointOfIndex (lam0 + 1), (D.nextIndexDescendingDiscData U).BandWidth (D.nextIndexCollarLevel U).value q)

namespace IndexWindowData

lemma stableCoordEmbedding_eq_extendByZero {lam k d : ℕ} (h : lam + k = d) (u : EuclideanSpace ℝ (Fin lam)) :
    stableCoordEmbedding lam k h u = extendByZero (WithLp.ofLp u) := by
  funext i
  by_cases hi : (i : ℕ) < lam
  · rw [stableCoordEmbedding_apply_of_lt lam k h u hi]; simp [extendByZero, hi]
  · rw [stableCoordEmbedding_apply_of_le lam k h u (not_lt.1 hi)]; simp [extendByZero, hi]

variable (q : T.CriticalPointOfIndex (lam0 + 1))

def stableDiskRayPoint (r : ℝ) (u : EuclideanSpace ℝ (Fin (lam0 + 1))) : ManifoldInterior n C.total := (D.stableAdaptedChart q).chart.symm (extendByZero (r • WithLp.ofLp u))

omit D U wd' q in
lemma extendByZero_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin (lam0 + 1))) :
    extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (r • WithLp.ofLp u) =
      r • extendByZero (WithLp.ofLp u) := by
  funext i; simp only [extendByZero, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma proj_stableDiskRayPoint_eq_of_le {r r' : ℝ} (hr : 0 < r') (hrr : r' ≤ r) (u : EuclideanSpace ℝ (Fin (lam0 + 1)))
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (r • WithLp.ofLp u) ∈
      (D.stableAdaptedChart q).chart.target)
    (hSat : D.stableDiskRayPoint q r u ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel) : D.gradientSlabData.levelProjection D.upperLevel (D.stableDiskRayPoint q r' u) = D.gradientSlabData.levelProjection D.upperLevel (D.stableDiskRayPoint q r u) := by
  have hr0 : 0 < r := hr.trans_le hrr
  have ht : extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (r • WithLp.ofLp u) ∈ (D.stableAdaptedChart q).chart.target := by
    simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hx : D.stableDiskRayPoint q r u ∈ (D.stableAdaptedChart q).chart.source := (D.stableAdaptedChart q).chart.map_target ht
  have hΦ : (D.stableAdaptedChart q).chart (D.stableDiskRayPoint q r u) = extendByZero (r • WithLp.ofLp u) := (D.stableAdaptedChart q).chart.right_inv ht
  have hst : MemStableSubspace (lam0 + 1) ((D.stableAdaptedChart q).chart (D.stableDiskRayPoint q r u)) := by rw [hΦ]; exact fun i hi => extendByZero_of_le _ hi
  set s := Real.log (r / r') with hs
  have hs0 : 0 ≤ s := Real.log_nonneg ((one_le_div hr).2 hrr)
  have hexp : Real.exp (-s) * r = r' := by
    rw [hs, Real.exp_neg, Real.exp_log (div_pos hr0 hr)]; field_simp
  have hθ := (D.stableAdaptedChart q).flow_eq_symm_exp_neg_smul_of_memStableSubspace hx hst (by rw [hΦ]; exact hseg) hs0
  have : D.stableDiskRayPoint q r' u = D.gradientSlabData.cutoffFlow s (D.stableDiskRayPoint q r u) := by
    rw [hθ, hΦ, stableDiskRayPoint, extendByZero_smul, extendByZero_smul, smul_smul, hexp]
  rw [this, (D.regularInteriorLevel_upperLevel).levelProjection_flow hSat]

lemma descendingCellOfRescaledCoords_eq_stableDiskRayPoint (u : EuclideanSpace ℝ (Fin (lam0 + 1))) :
    ((D.stableAdaptedChart q).toCriticalPassageData ((D.nextIndexDescendingDiscData U).eq_negativeIndex_secondDeriv q) (wd' q).width_pos (wd' q).sumSq_le_subset_target).descendingCellOfRescaledCoords u = D.stableDiskRayPoint q (Real.sqrt (wd' q).width) u := rfl

lemma smallStableSphere_eq_stableDiskRayPoint (u : EuclideanSpace ℝ (Fin (lam0 + 1))) :
    (D.stableAdaptedChart q).stableChartMap D.succ_index_add_eq_finrank (D.stableSphereRadius q) u = D.stableDiskRayPoint q (D.stableSphereRadius q) u := by
  rw [GradientSlabData.AdaptedChart.stableChartMap, GradientSlabData.AdaptedChart.scaledStableEmbedding_apply, stableCoordEmbedding_eq_extendByZero, WithLp.ofLp_smul]; rfl

lemma smul_extendByZero_sqrt_width_mem_chart_target (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    s • extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (Real.sqrt (wd' q).width • WithLp.ofLp u.1) ∈
      (D.stableAdaptedChart q).chart.target := by
  apply (wd' q).sumSq_le_subset_target
  show sumSq _ ≤ 2 * (wd' q).width
  rw [← extendByZero_smul, smul_smul, sumSq_extendByZero (by have := D.succ_index_add_eq_finrank; omega)]
  have h1 : ∑ j, ((s * Real.sqrt (wd' q).width) • WithLp.ofLp u.1) j ^ 2 = (s * Real.sqrt (wd' q).width) ^ 2 * ‖u.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h1, norm_eq_of_mem_sphere u, one_pow, mul_one, mul_pow, Real.sq_sqrt (wd' q).width_pos.le]
  have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  nlinarith [(wd' q).width_pos]

lemma smul_extendByZero_stableSphereRadius_mem_chart_target (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    s • extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (D.stableSphereRadius q • WithLp.ofLp u.1) ∈ (D.stableAdaptedChart q).chart.target := by
  apply (D.stableSphereRadii q).closedBall_subset_target
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((D.stableSphereRadii q).radius_pos.trans (D.stableSphereRadii q).radius_lt_chartRadius).le]
  intro i
  simp only [Pi.smul_apply, extendByZero, smul_eq_mul]
  split_ifs with hi
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_pos (D.stableSphereRadii q).radius_pos]
    have hu : |WithLp.ofLp u.1 ⟨i, hi⟩| ≤ 1 := by
      have h1 : ‖u.1 ⟨i, hi⟩‖ ≤ ‖u.1‖ := PiLp.norm_apply_le u.1 ⟨i, hi⟩
      rw [norm_eq_of_mem_sphere u, Real.norm_eq_abs] at h1; exact h1
    have hε := (D.stableSphereRadii q).radius_pos
    calc s * (D.stableSphereRadius q * |WithLp.ofLp u.1 ⟨i, hi⟩|) ≤ 1 * (D.stableSphereRadius q * 1) := by
          apply mul_le_mul hs.2 (by nlinarith [abs_nonneg (WithLp.ofLp u.1 ⟨i, hi⟩)]) (by positivity) zero_le_one
      _ ≤ D.stableChartRadius q := by rw [one_mul, mul_one]; exact (D.stableSphereRadii q).radius_lt_chartRadius.le
  · simp [((D.stableSphereRadii q).radius_pos.trans (D.stableSphereRadii q).radius_lt_chartRadius).le]

theorem descendingDisc_eq_stableSphere_of_mem_sphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) :
    (D.stableAdaptedChart q).descendingDisc ((D.nextIndexDescendingDiscData U).eq_negativeIndex_secondDeriv q) (wd' q).width_pos (wd' q).sumSq_le_subset_target D.upperLevel u.1 =
      ((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q) u).1 := by
  have hu : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  rw [(D.stableAdaptedChart q).descendingDisc_of_lt_norm ((D.nextIndexDescendingDiscData U).eq_negativeIndex_secondDeriv q) (wd' q).width_pos (wd' q).sumSq_le_subset_target (by rw [hu]; norm_num), hu, inv_one, one_smul]
  norm_num
  show D.gradientSlabData.levelProjection D.upperLevel _ = (D.stableAdaptedChart q).stableSphereToLevel D.upperLevel D.succ_index_add_eq_finrank (D.stableSphereRadius q) u
  rw [GradientSlabData.AdaptedChart.stableSphereToLevel, D.descendingCellOfRescaledCoords_eq_stableDiskRayPoint U wd' q, D.smallStableSphere_eq_stableDiskRayPoint q]
  have hSat₁ : D.stableDiskRayPoint q (Real.sqrt (wd' q).width) u.1 ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := by
    rw [← D.descendingCellOfRescaledCoords_eq_stableDiskRayPoint U wd' q]
    exact (D.stableAdaptedChart q).descendingCellOfRescaledCoords_mem_saturation ((D.nextIndexDescendingDiscData U).eq_negativeIndex_secondDeriv q) (wd' q).width_pos (wd' q).sumSq_le_subset_target ((D.nextIndexCollarLevel U).criticalPointAboveLevel q)
      (by rw [hu]) (by rw [← norm_ne_zero_iff, hu]; norm_num)
  have hSat₂ : D.stableDiskRayPoint q (D.stableSphereRadius q) u.1 ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := by
    rw [← D.smallStableSphere_eq_stableDiskRayPoint q]; exact (D.criticalPointAboveLevel q).stableChartMap_mem_orbitsMeetingLevel D.succ_index_add_eq_finrank (D.stableSphereRadii q) u
  rcases le_total (D.stableSphereRadius q) (Real.sqrt (wd' q).width) with h | h
  · exact (D.proj_stableDiskRayPoint_eq_of_le q (D.stableSphereRadii q).radius_pos h u.1 (D.smul_extendByZero_sqrt_width_mem_chart_target U wd' q u) hSat₁).symm
  · exact D.proj_stableDiskRayPoint_eq_of_le q (Real.sqrt_pos.2 (wd' q).width_pos) h u.1 (D.smul_extendByZero_stableSphereRadius_mem_chart_target q u) hSat₂

section

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

abbrev upperSublevelSet : Set ↥(T.toFun ⁻¹' Iic U.level) := Subtype.val ⁻¹' (T.toFun ⁻¹' Iic D.upperLevel)
abbrev lowerSublevelSet : Set ↥(T.toFun ⁻¹' Iic U.level) := Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value)

lemma lowerSublevelSet_subset_upperSublevelSet : D.lowerSublevelSet L U ⊆ D.upperSublevelSet U := fun z (hz : T.toFun z.1 ≤ L.value) => show T.toFun z.1 ≤ D.upperLevel from hz.trans L.le_topLevel

abbrev lowerToMiddleSublevelInclusion : TopCat.of ↥(D.lowerSublevelSet L U) ⟶ TopCat.of ↥(D.upperSublevelSet U) :=
  subspaceInclusionOfSubset (X := TopCat.of ↥(T.toFun ⁻¹' Iic U.level)) (D.lowerSublevelSet_subset_upperSublevelSet L U)
abbrev middleToTopSublevelInclusion : TopCat.of ↥(D.upperSublevelSet U) ⟶ TopCat.of ↥(T.toFun ⁻¹' Iic U.level) := subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic U.level)) (D.upperSublevelSet U)
abbrev lowerToTopSublevelInclusion : TopCat.of ↥(D.lowerSublevelSet L U) ⟶ TopCat.of ↥(T.toFun ⁻¹' Iic U.level) := subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic U.level)) (D.lowerSublevelSet L U)

abbrev sublevelTripleConnectingHom (k : ℕ) : relativeSingularHomology Cat R (D.middleToTopSublevelInclusion U) (k + 1) ⟶ relativeSingularHomology Cat R (D.lowerToMiddleSublevelInclusion L U) k :=
  tripleConnectingHom Cat R (i := D.lowerToMiddleSublevelInclusion L U) (j := D.middleToTopSublevelInclusion U) (ij := D.lowerToTopSublevelInclusion L U) rfl (subspaceInclusion_injective (TopCat.of ↥(T.toFun ⁻¹' Iic U.level)) (D.upperSublevelSet U)) (k + 1) k rfl

def lowerSublevelHomeomorph : ↥(D.lowerSublevelSet L U) ≃ₜ ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value) : Set ↥(T.toFun ⁻¹' Iic D.upperLevel)) where
  toFun z := ⟨⟨z.1.1, show T.toFun z.1.1 ≤ D.upperLevel from (show T.toFun z.1.1 ≤ L.value from z.2).trans L.le_topLevel⟩, z.2⟩
  invFun z := ⟨⟨z.1.1, z.1.2.trans U.upperLevel_le⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

def middleSublevelHomeomorph : ↥(D.upperSublevelSet U) ≃ₜ ↥(T.toFun ⁻¹' Iic D.upperLevel) where
  toFun z := ⟨z.1.1, z.2⟩
  invFun z := ⟨⟨z.1, z.2.trans U.upperLevel_le⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def middleLowerRelativeHomologyIso (k : ℕ) : relativeSingularHomology Cat R (D.lowerToMiddleSublevelInclusion L U) k ≅
    relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value))) k :=
  relativeSingularHomologyIsoOfIsIsoPair Cat R (D.lowerToMiddleSublevelInclusion L U) (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value)))
    (TopCat.isoOfHomeo (D.lowerSublevelHomeomorph L U)).hom (TopCat.isoOfHomeo (D.middleSublevelHomeomorph U)).hom (by rfl)
    (Set.inclusion_injective (D.lowerSublevelSet_subset_upperSublevelSet L U)) (subspaceInclusion_injective _ _) k

def nextIndexDisc (q : T.CriticalPointOfIndex (lam0 + 1)) : C(disk (lam0 + 1), ↥(T.toFun ⁻¹' Iic U.level)) :=
  (wd' q).discInSublevel U.level (wd' q).add_width_le_topLevel

lemma mapsTo_nextIndexDisc_diskBoundary (q : T.CriticalPointOfIndex (lam0 + 1)) : MapsTo (D.nextIndexDisc U wd' q) (diskBoundary (lam0 + 1)) (D.upperSublevelSet U) :=
  (wd' q).discInSublevel_mapsTo U.level (wd' q).add_width_le_topLevel le_rfl

def nextIndexDiscClass (q : T.CriticalPointOfIndex (lam0 + 1)) (k : ℕ) : relativeSingularHomologyDisk Cat R (lam0 + 1) k ⟶ relativeSingularHomology Cat R (D.middleToTopSublevelInclusion U) k :=
  relativeSingularHomologyMapOfMapsTo Cat R (D.nextIndexDisc U wd' q) (D.mapsTo_nextIndexDisc_diskBoundary U wd' q) k

def nextIndexDiscBoundaryMap (q : T.CriticalPointOfIndex (lam0 + 1)) : C(↥(diskBoundary (lam0 + 1)), ↥(T.toFun ⁻¹' Iic D.upperLevel)) :=
  ⟨fun u => ⟨(D.nextIndexDisc U wd' q u.1).1, D.mapsTo_nextIndexDisc_diskBoundary U wd' q u.2⟩,
    ((continuous_subtype_val.comp ((D.nextIndexDisc U wd' q).continuous.comp continuous_subtype_val))).subtype_mk _⟩

theorem nextIndexDiscClass_comp_tripleConnectingHom (q : T.CriticalPointOfIndex (lam0 + 1)) (k : ℕ) :
    CategoryStruct.comp (D.nextIndexDiscClass U wd' Cat R q (k + 1)) (CategoryStruct.comp (D.sublevelTripleConnectingHom L U Cat R k) (D.middleLowerRelativeHomologyIso L U Cat R k).hom) =
      CategoryStruct.comp (pairConnectingHom Cat R (subspaceInclusion (TopCat.of (disk (lam0 + 1))) (diskBoundary (lam0 + 1))) (subspaceInclusion_injective _ _) (k + 1) k rfl)
        (CategoryStruct.comp (singularHomologyMap Cat R (TopCat.ofHom (D.nextIndexDiscBoundaryMap U wd' q)) k)
          (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value))) k)) := by
  rw [sublevelTripleConnectingHom, ← pairConnectingHom_comp_toRelativeSingularHomology, nextIndexDiscClass, relativeSingularHomologyMapOfMapsTo]
  simp only [Category.assoc]
  have hnat := pairConnectingHom_naturality Cat R (subspaceInclusion (TopCat.of (disk (lam0 + 1))) (diskBoundary (lam0 + 1))) (D.middleToTopSublevelInclusion U)
    (restrictMapsToHom (D.nextIndexDisc U wd' q) (D.mapsTo_nextIndexDisc_diskBoundary U wd' q)) (TopCat.ofHom (D.nextIndexDisc U wd' q)) rfl
    (subspaceInclusion_injective _ _) (subspaceInclusion_injective (TopCat.of ↥(T.toFun ⁻¹' Iic U.level)) (D.upperSublevelSet U)) (k + 1) k rfl
  rw [← Category.assoc, ← hnat, Category.assoc]
  congr 1
  rw [middleLowerRelativeHomologyIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, toRelativeSingularHomology_naturality, ← Category.assoc]
  congr 1
  change singularHomologyMap Cat R _ k ≫ singularHomologyMap Cat R _ k = _
  rw [← singularHomologyMap_comp]
  rfl

end

section

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

lemma stableSphere_mem_preimage_Iic_upperLevel (q : T.CriticalPointOfIndex (lam0 + 1)) (u : unitSphere lam0) :
    ((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q) u).1.1 ∈ T.toFun ⁻¹' Iic D.upperLevel := by
  have h : D.gradientSlabData.heightFunction ((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q) u).1 = D.upperLevel := ((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q) u).2
  have hF := congrFun D.heightFunction_eq ((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q) u).1
  simp only [Function.comp] at hF
  show T.toFun _ ≤ D.upperLevel
  rw [← hF, h]

def stableSphereInMiddleSublevel (q : T.CriticalPointOfIndex (lam0 + 1)) : C(unitSphere lam0, ↥(T.toFun ⁻¹' Iic D.upperLevel)) :=
  ⟨fun u => ⟨((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q) u).1.1, D.stableSphere_mem_preimage_Iic_upperLevel q u⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).comp ((D.criticalPointAboveLevel q).contMDiff_stableSphere D.succ_index_add_eq_finrank (D.stableSphereRadii q)).continuous).subtype_mk
      (D.stableSphere_mem_preimage_Iic_upperLevel q)⟩

lemma coe_stableSphereInMiddleSublevel_apply (q : T.CriticalPointOfIndex (lam0 + 1)) (u : unitSphere lam0) :
    ((D.stableSphereInMiddleSublevel q u : ↥(T.toFun ⁻¹' Iic D.upperLevel)) : C.total) = ((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q) u).1.1 := rfl

theorem nextIndexDiscBoundaryMap_eq_stableSphereInMiddleSublevel_comp (q : T.CriticalPointOfIndex (lam0 + 1)) :
    D.nextIndexDiscBoundaryMap U wd' q = (D.stableSphereInMiddleSublevel q).comp ⟨diskBoundaryHomeomorphUnitSphere lam0, (diskBoundaryHomeomorphUnitSphere lam0).continuous⟩ := by
  ext u : 1
  apply Subtype.ext
  show ((D.stableAdaptedChart q).descendingDisc ((D.nextIndexDescendingDiscData U).eq_negativeIndex_secondDeriv q) (wd' q).width_pos (wd' q).sumSq_le_subset_target D.upperLevel u.1.1).1 = _
  rw [D.descendingDisc_eq_stableSphere_of_mem_sphere U wd' q ⟨u.1.1, mem_sphere_zero_iff_norm.2 u.2⟩]
  rfl

theorem diskGenerator_comp_pairConnectingHom_eq_sphereGenerator (l : ℕ) :
    CategoryStruct.comp (relativeTopHomologyDiskIso Cat R (l + 2)).inv
      (CategoryStruct.comp (pairConnectingHom Cat R (subspaceInclusion (TopCat.of (disk (l + 2))) (diskBoundary (l + 2))) (subspaceInclusion_injective _ _) (l + 2) (l + 1) rfl)
        (singularHomologyMap Cat R (TopCat.ofHom (⟨diskBoundaryHomeomorphUnitSphere (l + 1), (diskBoundaryHomeomorphUnitSphere (l + 1)).continuous⟩ :
          C(↥(diskBoundary (l + 2)), unitSphere (l + 1)))) (l + 1))) =
      sphereGenerator Cat R l := by
  rw [sphereGenerator, relativeSingularHomologyDiskIsoSphere, Iso.trans_hom, pairRelativeHomologyIsoOfContractible, pairConnectingIso, singularHomologyDiskBoundaryIso, singularHomologyIsoOfHomeomorph_hom]
  rfl

end

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
