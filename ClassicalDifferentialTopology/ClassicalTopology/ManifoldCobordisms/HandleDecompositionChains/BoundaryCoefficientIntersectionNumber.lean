import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.FrameSignDeterminant
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DescendingDiscRelativeHomologyBasis
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.LowestIndexLayer
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction
open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameDeterminant
open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {l : ℕ}
  (D : IndexWindowData T ξ (l + 1)) (p : T.CriticalPointOfIndex (l + 1)) {a : ℝ} (w : D.toDiscFamily.BandWidth a p)
  (q : T.CriticalPointOfIndex (l + 1 + 1))

namespace IndexWindowData

omit D p w q in
lemma sign_cast_eq_realSign (d : ℝ) : (SignType.sign d : ℤ) = realSign d := by
  rcases lt_trichotomy d 0 with h | h | h
  · rw [sign_neg h, realSign_of_neg h]; rfl
  · subst h; rw [sign_zero]; simp [realSign]
  · rw [sign_pos h, realSign_of_pos h]; rfl

def sphereCoincidenceEquivIntersection : {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1 × Sphere l // D.sphereToLevelSet p c.1 = D.stableSphere q c.2} ≃ ↥(D.stableSphereIntersection p q) where
  toFun c := ⟨c.1.2, c.1, c.2, rfl⟩
  invFun x := ⟨((Classical.choose x.2).1, x.1), by
    obtain ⟨hc, hx⟩ := Classical.choose_spec x.2
    show D.sphereToLevelSet p (Classical.choose x.2).1 = D.stableSphere q x.1
    have h2 : D.stableSphere q (Classical.choose x.2).2 = D.stableSphere q x.1 := congrArg (D.stableSphere q) hx
    exact hc.trans h2⟩
  left_inv c := by
    apply Subtype.ext
    obtain ⟨hc, hx⟩ := Classical.choose_spec (⟨c.1, c.2, rfl⟩ : c.1.2 ∈ D.stableSphereIntersection p q)
    refine Prod.ext ?_ rfl
    apply (D.criticalPointBelowLevel p).unstableSphere_injective (Ψ := D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p)
    show D.sphereToLevelSet p (Classical.choose (⟨c.1, c.2, rfl⟩ : c.1.2 ∈ D.stableSphereIntersection p q)).1 = D.sphereToLevelSet p c.1.1
    rw [hc, c.2]
    exact congrArg (D.stableSphere q) hx
  right_inv x := Subtype.ext rfl

def unstableSpherePoint (x : ↥(D.stableSphereIntersection p q)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1 := ((D.sphereCoincidenceEquivIntersection p q).symm x).1.1

lemma unstableSphere_unstableSpherePoint (x : ↥(D.stableSphereIntersection p q)) : D.sphereToLevelSet p (D.unstableSpherePoint p q x) = D.stableSphere q x.1 := ((D.sphereCoincidenceEquivIntersection p q).symm x).2

theorem intersectionNumber_eq_sum_stableSphereIntersection :
    intersectionNumber (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq =
      ∑ x : ↥(D.stableSphereIntersection p q), intersectionSign (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq (D.unstableSpherePoint p q x) x.1 := by
  have : Fintype {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1 × Sphere l // D.sphereToLevelSet p c.1 = D.stableSphere q c.2} :=
    Fintype.ofEquiv _ (D.sphereCoincidenceEquivIntersection p q).symm
  rw [intersectionNumber, finsum_eq_sum_of_fintype, ← (D.sphereCoincidenceEquivIntersection p q).symm.sum_comp]
  rfl

def stableSphereSign (x₀ : Sphere l) : ℤ :=
  generatorSign (Classical.choice (nonempty_chartBall (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) (_root_.mem_chart_source _ x₀))) *
    D.chartFrameSign q x₀ (_root_.mem_chart_source _ x₀)

lemma chartBallSign_mul_chartUnit_eq_colUnit (x₀ : Sphere l) {x : Sphere l} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)
    (B : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) x) : generatorSign B * D.chartFrameSign q x hx = D.stableSphereSign q x₀ :=
  D.generatorSign_mul_chartFrameSign_eq q x₀ hx (_root_.mem_chart_source _ x₀) B _

omit p w q in
instance instNonemptyUnitSphere : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

def unstableSphereBasePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1 := Classical.arbitrary _

def unstableSphereSignAtBasePoint : ℤ := D.unstableSphereSign p w D.unstableSphereBasePoint

theorem coefficient_stableSphereClass_eq_of_unstableSphereSign_const (hconst : ∀ u, D.unstableSphereSign p w u = D.unstableSphereSignAtBasePoint p w) (x₀ : Sphere l) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) (ha : a < T.toFun p.1) :
    CategoryStruct.comp (sphereGenerator (ModuleCat.{0} ℤ) intModule l)
      (CategoryStruct.comp (singularHomologyMap (ModuleCat.{0} ℤ) intModule (TopCat.ofHom (D.stableSphereInMiddleSublevel q)) (l + 1))
        (CategoryStruct.comp (toRelativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) (l + 1))
          (D.coefficient p w (ModuleCat.{0} ℤ) intModule ha (l + 1)))) =
      (D.stableSphereSign q x₀ * D.unstableSphereSignAtBasePoint p w * intersectionNumber (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq) •
        (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv := by
  classical
  have hd := fun i : ↥(D.stableSphereIntersection p q) => D.exists_hasFDerivAt_localFlowBoxCoord_equiv p w q (x₀ := x₀) i hx₀
  choose L hL using hd
  have hρ := fun i : ↥(D.stableSphereIntersection p q) => D.exists_radius_localFlowBoxCoord_degree_eq_sign_det p w q x₀ i hx₀ (hL i)
  choose ρ hρpos hρspec using hρ
  obtain ⟨H, hH⟩ := D.exists_intersectionChartBalls p w q x₀ hx₀ ρ hρpos
  rw [D.coeff_stableSphere_eq_sum_localContribution p w q (Cat := ModuleCat.{0} ℤ) (R := intModule) H ha (l + 1), Preadditive.comp_sum]
  have hterm : ∀ i : ↥(D.stableSphereIntersection p q), CategoryStruct.comp (sphereGenerator (ModuleCat.{0} ℤ) intModule l)
      (CategoryStruct.comp
        (FinitePointLocalization.localContribution (ModuleCat.{0} ℤ) intModule (Subtype.val : ↥(D.stableSphereIntersection p q) → _) (fun i => (H.chartBall i).ballPreimage)
          (fun i => (H.chartBall i).isOpen_ballPreimage) (fun i => (H.chartBall i).mem_ballPreimage) H.disjoint_ballPreimage (D.ascendingPieceInSublevel p w)ᶜ (D.stableSphereInMiddleSublevel q) (D.stableSphereInMiddleSublevel_mapsTo_compl p w q) i (l + 1))
        (CategoryStruct.comp (D.flowBoxExcision p w (ModuleCat.{0} ℤ) intModule (l + 1)).inv (D.flowBoxCoordHomology p w (ModuleCat.{0} ℤ) intModule (l + 1)))) =
      (D.stableSphereSign q x₀ * D.unstableSphereSignAtBasePoint p w * intersectionSign (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq (D.unstableSpherePoint p q i) i.1) •
        (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv := by
    intro i
    rw [D.sphereGenerator_localContribution_eq_sign_mul p w q H i (hρspec i) (hH i), sign_cast_eq_realSign,
      D.realSign_det_eq_chartFrameSign_mul_intersectionSign p w q (D.unstableSpherePoint p q i) i.1 (D.unstableSphere_unstableSpherePoint p q i) (H.chartBall i).mem_source (hL i),
      ← mul_assoc, ← mul_assoc, D.chartBallSign_mul_chartUnit_eq_colUnit q x₀ (H.chartBall i).mem_source (H.chartBall i), hconst (D.unstableSpherePoint p q i)]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Finset.mul_sum, D.intersectionNumber_eq_sum_stableSphereIntersection p q]

section

open NondegenerateHeightFunction.DescendingDiscData ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

variable (Lr : D.toDiscFamily.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex (l + 1), D.toDiscFamily.BandWidth Lr.value p)

lemma diskToLocalHomology_diskRelativeGenerator : (diskToLocalHomology (ModuleCat.{0} ℤ) intModule (l + 1) (l + 1)) (diskRelativeGenerator (lam0 := l + 1)) =
    (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv (1 : ℤ) := by
  rw [localHomologyTopIso, Iso.trans_inv, Iso.symm_inv, relativeHomologyDiskIsoLocalHomology, asIso_hom, ModuleCat.comp_apply]; rfl

theorem coefficient_eq_repr_smul (B : Module.Basis (T.CriticalPointOfIndex (l + 1)) ℤ
      ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1)))
    (hB : ∀ p, B p = (D.toDiscFamily.descendingDiscHomologyMap Lr wd (ModuleCat.{0} ℤ) integerCoefficients p (l + 1)) diskRelativeGenerator) (ha : Lr.value < T.toFun p.1)
    (x : ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1))) :
    (D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha (l + 1)) x = (B.repr x p) • (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv (1 : ℤ) := by
  classical
  let F : ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1)) →ₗ[ℤ]
      ↑(localHomology (ModuleCat.{0} ℤ) intModule (l + 1) (l + 1)) := (D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha (l + 1)).hom
  let G : ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1)) →ₗ[ℤ]
      ↑(localHomology (ModuleCat.{0} ℤ) intModule (l + 1) (l + 1)) :=
    (LinearMap.toSpanSingleton ℤ _ ((localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv (1 : ℤ))).comp (B.coord p)
  have hFG : F = G := by
    refine B.ext fun p' => ?_
    have hF : F (B p') = (CategoryStruct.comp (D.descendingDiscClass Lr wd (ModuleCat.{0} ℤ) intModule p' (l + 1))
        (D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha (l + 1))) diskRelativeGenerator := by
      rw [hB]; rfl
    rw [hF]
    simp only [G, LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.toSpanSingleton_apply,
      Finsupp.single_apply]
    by_cases hp : p' = p
    · rw [hp, D.descendingDiscClass_comp_coefficient_self Lr wd (ModuleCat.{0} ℤ) intModule p ha, if_pos rfl, one_smul]
      exact diskToLocalHomology_diskRelativeGenerator
    · rw [D.descendingDiscClass_comp_coefficient_of_ne Lr wd (ModuleCat.{0} ℤ) intModule hp, if_neg hp,
        ← LinearMap.toSpanSingleton_apply ℤ _ ((localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv (1 : ℤ)) 0, map_zero]
      rfl
  have := congrArg (fun f => f x) hFG
  simp only [F, G, LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.toSpanSingleton_apply] at this
  rw [this, ← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]

end

section

open NondegenerateHeightFunction.DescendingDiscData ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

variable (Lr : D.toDiscFamily.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex (l + 1), D.toDiscFamily.BandWidth Lr.value p)
  (U : D.NextIndexUpperLevel) (wd' : ∀ q : T.CriticalPointOfIndex (l + 1 + 1), (D.nextIndexDescendingDiscData U).BandWidth (D.nextIndexCollarLevel U).value q)

def connectingLinearMap : ↑(relativeSingularHomology (ModuleCat.{0} ℤ) intModule (D.middleToTopSublevelInclusion U) (l + 1 + 1)) →ₗ[ℤ]
    ↑(relativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1)) :=
  (CategoryStruct.comp (D.sublevelTripleConnectingHom Lr U (ModuleCat.{0} ℤ) intModule (l + 1)) (D.middleLowerRelativeHomologyIso Lr U (ModuleCat.{0} ℤ) intModule (l + 1)).hom).hom

theorem nextIndexDiscClass_comp_connectingHom_eq_stableSphereClass :
    CategoryStruct.comp (relativeTopHomologyDiskIso (ModuleCat.{0} ℤ) intModule (l + 2)).inv
      (CategoryStruct.comp (D.nextIndexDiscClass U wd' (ModuleCat.{0} ℤ) intModule q (l + 1 + 1))
        (CategoryStruct.comp (D.sublevelTripleConnectingHom Lr U (ModuleCat.{0} ℤ) intModule (l + 1)) (D.middleLowerRelativeHomologyIso Lr U (ModuleCat.{0} ℤ) intModule (l + 1)).hom)) =
      CategoryStruct.comp (sphereGenerator (ModuleCat.{0} ℤ) intModule l)
        (CategoryStruct.comp (singularHomologyMap (ModuleCat.{0} ℤ) intModule (TopCat.ofHom (D.stableSphereInMiddleSublevel q)) (l + 1))
          (toRelativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1))) := by
  rw [D.nextIndexDiscClass_comp_tripleConnectingHom Lr U wd' (ModuleCat.{0} ℤ) intModule q (l + 1), D.nextIndexDiscBoundaryMap_eq_stableSphereInMiddleSublevel_comp U wd' q,
    show TopCat.ofHom ((D.stableSphereInMiddleSublevel q).comp ⟨diskBoundaryHomeomorphUnitSphere (l + 1), (diskBoundaryHomeomorphUnitSphere (l + 1)).continuous⟩) =
      CategoryStruct.comp (TopCat.ofHom (⟨diskBoundaryHomeomorphUnitSphere (l + 1), (diskBoundaryHomeomorphUnitSphere (l + 1)).continuous⟩ :
        C(↥(diskBoundary (l + 1 + 1)), unitSphere (l + 1)))) (TopCat.ofHom (D.stableSphereInMiddleSublevel q)) from rfl, singularHomologyMap_comp,
    ← IndexWindowData.diskGenerator_comp_pairConnectingHom_eq_sphereGenerator (ModuleCat.{0} ℤ) intModule l]
  simp only [Category.assoc]

theorem connectingHom_nextIndexDiscClass_generator :
    D.connectingLinearMap Lr U ((D.nextIndexDiscClass U wd' (ModuleCat.{0} ℤ) intModule q (l + 1 + 1)) (diskRelativeGenerator (lam0 := l + 1 + 1))) =
      (CategoryStruct.comp (sphereGenerator (ModuleCat.{0} ℤ) intModule l)
        (CategoryStruct.comp (singularHomologyMap (ModuleCat.{0} ℤ) intModule (TopCat.ofHom (D.stableSphereInMiddleSublevel q)) (l + 1))
          (toRelativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1))))
        (1 : ℤ) := by
  rw [← D.nextIndexDiscClass_comp_connectingHom_eq_stableSphereClass q Lr U wd', connectingLinearMap, diskRelativeGenerator]
  rfl

theorem repr_connectingHom_nextIndexDiscClass_of_sign_const (hconst : ∀ u, D.unstableSphereSign p (wd p) u = D.unstableSphereSignAtBasePoint p (wd p)) (x₀ : Sphere l) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) (ha : Lr.value < T.toFun p.1)
    (B : Module.Basis (T.CriticalPointOfIndex (l + 1)) ℤ
      ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lr.value))) (l + 1)))
    (hB : ∀ p, B p = (D.toDiscFamily.descendingDiscHomologyMap Lr wd (ModuleCat.{0} ℤ) integerCoefficients p (l + 1)) diskRelativeGenerator) :
    B.repr (D.connectingLinearMap Lr U ((D.nextIndexDiscClass U wd' (ModuleCat.{0} ℤ) intModule q (l + 1 + 1)) (diskRelativeGenerator (lam0 := l + 1 + 1)))) p =
      D.stableSphereSign q x₀ * D.unstableSphereSignAtBasePoint p (wd p) * intersectionNumber (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq := by
  set N := D.stableSphereSign q x₀ * D.unstableSphereSignAtBasePoint p (wd p) * intersectionNumber (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq
  set μ := (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv (1 : ℤ)
  have h1 := D.coefficient_eq_repr_smul p Lr wd B hB ha (D.connectingLinearMap Lr U ((D.nextIndexDiscClass U wd' (ModuleCat.{0} ℤ) intModule q (l + 1 + 1)) diskRelativeGenerator))
  have h2 : (D.coefficient p (wd p) (ModuleCat.{0} ℤ) intModule ha (l + 1)) (D.connectingLinearMap Lr U ((D.nextIndexDiscClass U wd' (ModuleCat.{0} ℤ) intModule q (l + 1 + 1)) diskRelativeGenerator)) = N • μ := by
    rw [D.connectingHom_nextIndexDiscClass_generator q Lr U wd', ← ModuleCat.comp_apply]
    simp only [Category.assoc]
    rw [D.coefficient_stableSphereClass_eq_of_unstableSphereSign_const p (wd p) q hconst x₀ hx₀ ha]
    show (N • (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv).hom (1 : ℤ) = N • μ
    rw [ModuleCat.hom_zsmul]
    rfl
  have h3 : (B.repr (D.connectingLinearMap Lr U ((D.nextIndexDiscClass U wd' (ModuleCat.{0} ℤ) intModule q (l + 1 + 1)) diskRelativeGenerator)) p) • μ = N • μ := h1.symm.trans h2
  have hμ : (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).hom μ = (1 : ℤ) := by
    show ((localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv ≫ (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).hom) (1 : ℤ) = 1
    rw [Iso.inv_hom_id]; rfl
  have := congrArg ((localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).hom) h3
  rw [map_zsmul, map_zsmul, hμ] at this
  simpa using this

end

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
