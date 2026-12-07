import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.BundlePairOrientation.SpinorPairDoubletProjection
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open SpinorPairIsomorphism UnitChargeBlockCriterion

theorem bifundamentalRepsPreserveOrientation [Fact BundlePairAxioms] [Fact OrientationSignHomomorphism] [Fact ComplexBlockSignEqOne] [Fact DoubletBlockSignEqOne] : BifundamentalRepsPreserveOrientation := by
  have hB := QuaternionicRepresentationFacts.repsHaveUnitChargeBlocks
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    exact (isSpinorPairIsoSignOne_groupAction_of_isUnitChargeBlock QuaternionicRepresentationFacts.bifundamentalRepIsQuaternionicUnitary M k hB.1 hg rfl).2
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    have hv := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
    have h := isSpinorPairIsoSignOne_mul hv (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hB.2.1 hg) (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hB.2.2.1 hg)
    exact (isSpinorPairIsoSignOne_congr h fun a x => mul_add_one_sub_mul_add_one_sub_eq_self_of_add_eq_one hB.2.2.2.2.2.2.1 hB.2.1.proj_mul_proj (hB.2.1.commute_groupAction _)).2
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    have hv := QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepIsQuaternionicUnitary
    have h := isSpinorPairIsoSignOne_mul hv (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hB.2.2.2.1 hg) (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hB.2.2.2.2.1 hg)
    exact (isSpinorPairIsoSignOne_congr h fun a x => mul_add_one_sub_mul_add_one_sub_eq_self_of_add_eq_one hB.2.2.2.2.2.2.1 hB.2.2.2.1.proj_mul_proj (hB.2.2.2.1.commute_groupAction _)).2
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    have hv := QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepIsQuaternionicUnitary
    have g0 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 0) (j := 1) (by decide) isDoubletProjection_one_projInr hg
    have g1 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 1) (j := 0) (by decide) isDoubletProjection_zero_projInr hg
    have g2 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 2) (j := 0) (by decide) isDoubletProjection_zero_projInr hg
    have h := isSpinorPairIsoSignOne_mul hv (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k isUnitChargeBlock_projInl hg) (isSpinorPairIsoSignOne_mul hv (isSpinorPairIsoSignOne_mul hv g0 g1) g2)
    refine (isSpinorPairIsoSignOne_congr h fun a x => ?_).2
    have c : ∀ h' : GaugeAmbientAlgebra 3 1, Commute (QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] _) (bifundamentalTrifundamentalRep.groupAction h') :=
      fun h' => isDoubletProjection_zero_projInr.commute_groupAction h'
    rw [mul_add_one_sub_mul_mul_add_one_sub_of_idempotent isDoubletProjection_zero_projInr.idempotent (c _) (c _), mul_add_one_sub_mul_mul_add_one_sub_of_idempotent isDoubletProjection_zero_projInr.idempotent ((c _).mul_right (c _)) (c _), ← bifundamentalTrifundamentalRep_groupAction_mul_projInr]
    exact mul_add_one_sub_mul_add_one_sub_eq_self_of_add_eq_one projInl_add_projInr isUnitChargeBlock_projInl.proj_mul_proj (isUnitChargeBlock_projInl.commute_groupAction _)
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    have hv := QuaternionicRepresentationFacts.trifundamentalRepValidAndMomentNormSq.1
    have g0 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 0) (j := 1) (by decide) trifundamentalRep_isDoubletProjection_one hg
    have g1 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 1) (j := 0) (by decide) trifundamentalRep_isDoubletProjection_zero hg
    have g2 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 2) (j := 0) (by decide) trifundamentalRep_isDoubletProjection_zero hg
    have h := isSpinorPairIsoSignOne_mul hv (isSpinorPairIsoSignOne_mul hv g0 g1) g2
    refine (isSpinorPairIsoSignOne_congr h fun a x => ?_).2
    rw [trifundamentalRep_groupAction_eq_mul_mulSingle (g a x)]; simp
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    exact (isSpinorPairIsoSignOne_groupAction_of_isUnitChargeBlock QuaternionicRepresentationFacts.circleQuaternionRepIsQuaternionicUnitary M k circleQuaternionRep_isUnitChargeBlock hg rfl).2

instance instFactOrientedRepresentationsOfBundlePairAxioms
    [Fact BundlePairAxioms] [Fact OrientationSignHomomorphism] [Fact ComplexBlockSignEqOne] [Fact DoubletBlockSignEqOne] : Fact BifundamentalRepsPreserveOrientation := ⟨bifundamentalRepsPreserveOrientation⟩

theorem gaugeGroupPreservesOrientation [Fact BundlePairAxioms] [Fact IndexSignAdditive] [Fact AdjointGaugeSignEqOne] [Fact CodiffSelfDualFunctorial] [Fact HasAssociatedBundleCocycles] :
    GaugeGroupPreservesOrientation := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP hor k g hg
  have hCP := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  have hAd : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (inferInstance : Fact HasAssociatedBundleCocycles).out B.adjointCocycle hP
  have hgv := hCP.2.2.2.2.2.1 g hg
  have hC := (hCP.2.2.1 (InfinitesimalGaugeAlgebra r s) B.adjointCocycle hAd.adjointCocycle_isOrthogonalCocycle).1
  have hIsoD : B.spinorPair.IsIso B.spinorPair (fun a x => P.groupAction (g a x)) (fun a x => P.groupAction (g a x)) :=
    hCP.2.2.2.2.1 _ hgv.1 hgv.2.1.1 (fun a x _ p => hP.groupAction_commute_quaternionMul _ _)
  have hIsoδ := (((Fact.out : CodiffSelfDualFunctorial) X 𝒜 r s V P B M hP (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s) B.adjointCocycle B.adjointCocycle hAd.adjointCocycle_isOrthogonalCocycle
    hAd.adjointCocycle_isOrthogonalCocycle).1 _ hgv.2.2.1).1
  have hS := ((Fact.out : IndexSignAdditive) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair B.adjointCocycle) hC V V B.spinorPair hCP.1).2.2 _ _ _ _ k hIsoδ hIsoD
  have e1 : (B.codiffSelfDualPair B.adjointCocycle).orientationSignOfFamilies M.frameGeometry k (fun a x => oneFormMap (InfinitesimalGaugeAlgebra.adjointAction (g a x)))
      (fun a x => scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction (g a x))) = 1 := (Fact.out : AdjointGaugeSignEqOne) X 𝒜 r s V P B M hP k g hg
  have e2 : B.spinorPair.orientationSignOfFamilies M.frameGeometry k (fun a x => P.groupAction (g a x)) (fun a x => P.groupAction (g a x)) = 1 :=
    hor X 𝒜 B M k g hg
  refine ⟨hS.1, ?_⟩
  calc M.deformationSign k (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) (fun a x => P.groupAction (g a x))
      = (B.codiffSelfDualPair B.adjointCocycle).orientationSignOfFamilies M.frameGeometry k (fun a x => oneFormMap (InfinitesimalGaugeAlgebra.adjointAction (g a x))) (fun a x => scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction (g a x))) *
        B.spinorPair.orientationSignOfFamilies M.frameGeometry k (fun a x => P.groupAction (g a x)) (fun a x => P.groupAction (g a x)) := hS.2
    _ = 1 := by rw [e1, e2, mul_one]

instance instFactOrientedGaugeOfCodiffSelfDualFunctorial
    [Fact BundlePairAxioms] [Fact IndexSignAdditive] [Fact AdjointGaugeSignEqOne] [Fact CodiffSelfDualFunctorial] [Fact HasAssociatedBundleCocycles] : Fact GaugeGroupPreservesOrientation :=
  ⟨gaugeGroupPreservesOrientation⟩

end MonopoleEquations
