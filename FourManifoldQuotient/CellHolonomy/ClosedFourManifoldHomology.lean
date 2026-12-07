import FourManifoldQuotient.CellHolonomy.FourSphereRecognitionHypotheses
import FourManifoldQuotient.CellHolonomy.CochainDotProductDuality
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.RelativeHomologyRankDuality
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BoundaryMatrixIntersection
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.InteriorHomotopyEquiv
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationDoubleCover
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.FundamentalGroupFirstHomology
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.FiniteCWComplexIntegralHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import SmoothHandleModel.SmoothHandles.HalfSpaceModelCharts

open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits
open ClassicalDifferentialTopology.ClassicalTopology ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

noncomputable section

namespace FourManifoldQuotient
namespace HandleComplexDuality

variable (M : Type) [TopologicalSpace M] [ChartedSpace RealFourSpace M] [ClosedFourManifold M]

theorem isManifold_three_add_one : IsManifold (𝓡 (3 + 1)) ∞ M := inferInstanceAs (IsManifold (𝓡 4) ∞ M)

attribute [local instance] isManifold_three_add_one

def closedCobordism : ManifoldTriad.{0} 3 :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PEmpty.{1} := ChartedSpace.empty _ _
  { total := SmoothHandleModel.AsHalfSpaceManifold 3 M
    bottom := PEmpty.{1}
    outgoing := PEmpty.{1}
    incomingInclusion := fun x ↦ x.elim
    outgoingInclusion := fun x ↦ x.elim
    contMDiff_incomingInclusion := fun x ↦ x.elim
    contMDiff_outgoingInclusion := fun x ↦ x.elim
    isSmoothEmbedding_incomingInclusion :=
      ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x ↦ x.elim⟩, Topology.IsEmbedding.of_subsingleton _⟩
    isSmoothEmbedding_outgoingInclusion :=
      ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x ↦ x.elim⟩, Topology.IsEmbedding.of_subsingleton _⟩
    disjoint_range := by simp [Set.range_eq_empty]
    range_union_range_eq_boundary := by
      rw [Set.range_eq_empty, Set.empty_union, SmoothHandleModel.AsHalfSpaceManifold.boundary_eq_empty] }

instance instIsEmptyBottomClosedCobordism : IsEmpty (closedCobordism M).bottom := inferInstanceAs (IsEmpty PEmpty)
instance instIsEmptyBottomSymmClosedCobordism : IsEmpty (closedCobordism M).symm.bottom := inferInstanceAs (IsEmpty PEmpty)

def relativeHomologyIso (k : ℕ) :
    relativeSingularHomology (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients (TopCat.ofHom (closedCobordism M).incomingInclusionContinuousMap) k ≅ ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M k :=
  haveI := isIso_toRelativeSingularHomology_of_isEmpty (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients
    (TopCat.ofHom (closedCobordism M).incomingInclusionContinuousMap) (fun x ↦ (IsEmpty.false x).elim) k
  (asIso (toRelativeSingularHomology (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients (TopCat.ofHom (closedCobordism M).incomingInclusionContinuousMap) k)).symm ≪≫
    singularHomologyIsoOfHomeomorph (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients (SmoothHandleModel.AsHalfSpaceManifold.homeomorph (k := 3) (M := M)).symm k

def relativeHomologyIsoSymm (k : ℕ) :
    relativeSingularHomology (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients (TopCat.ofHom (closedCobordism M).symm.incomingInclusionContinuousMap) k ≅ ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M k :=
  haveI := isIso_toRelativeSingularHomology_of_isEmpty (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients
    (TopCat.ofHom (closedCobordism M).symm.incomingInclusionContinuousMap) (fun x ↦ (IsEmpty.false x).elim) k
  (asIso (toRelativeSingularHomology (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients (TopCat.ofHom (closedCobordism M).symm.incomingInclusionContinuousMap) k)).symm ≪≫
    singularHomologyIsoOfHomeomorph (ModuleCat.{0} ℤ) NondegenerateHeightFunction.DescendingDiscData.integerCoefficients (SmoothHandleModel.AsHalfSpaceManifold.homeomorph (k := 3) (M := M)).symm k

def interiorOrientation [SimplyConnectedSpace M] : ContinuousTangentOrientation (3 + 1) (ManifoldInterior 3 (closedCobordism M).total) :=
  haveI : SimplyConnectedSpace (closedCobordism M).total := inferInstanceAs (SimplyConnectedSpace M)
  Classical.choice (nonempty_manifoldOrientation_of_simplyConnected (3 + 1) (ManifoldInterior 3 (closedCobordism M).total))

def homologyZeroIso [SimplyConnectedSpace M] : ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 0 ≅ ModuleCat.of ℤ ℤ :=
  singularHomologyZeroIsoOfPathConnected (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of M)

theorem isZero_integralHomology_one [SimplyConnectedSpace M] : IsZero (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 1) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.firstHomology M, y = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro y
  obtain ⟨g, hg⟩ := ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.fundamentalGroupModCommutatorToFirstHomology_surjective M x₀ (Multiplicative.ofAdd y)
  have hg1 : g = 1 := by
    refine Quot.inductionOn g (fun g' => ?_)
    rw [Abelianization.mk_eq_of, Subsingleton.elim g' 1, map_one]
  rw [hg1, map_one] at hg
  exact ofAdd_eq_one.1 hg.symm

omit [ChartedSpace RealFourSpace M] [ClosedFourManifold M] in
theorem eq_zero_of_smul_eq_zero_of_iso {A B : ModuleCat.{0} ℤ} (e : A ≅ B)
    (h : ∀ (n : ℤ) (x : A), n ≠ 0 → n • x = 0 → x = 0) (n : ℤ) (x : B) (hn : n ≠ 0) (hx : n • x = 0) : x = 0 := by
  have h0 := h n (e.inv.hom x) hn (by rw [← map_zsmul, hx, map_zero])
  have hx' : x = e.hom.hom (e.inv.hom x) := by
    change x = (e.inv ≫ e.hom).hom x
    rw [Iso.inv_hom_id]
    rfl
  rw [hx', h0, map_zero]

open HandleChainComplex in
theorem integralHomology_three_subsingleton_and_torsionFree [SimplyConnectedSpace M] :
    Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 3) ∧
      (∀ (n : ℤ) (x : ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 2), n ≠ 0 → n • x = 0 → x = 0) ∧
      ∀ (n : ℤ) (x : ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4), n ≠ 0 → n • x = 0 → x = 0 := by
  rcases exists_handleDecompositionData_or_criticalSet_empty (closedCobordism M) (interiorOrientation M) with ⟨T, he⟩ | ⟨T, ξ, ⟨D⟩⟩
  · exfalso
    have h : IsZero (ModuleCat.of ℤ ℤ) :=
      (T.isZero_relativeSingularHomology_of_criticalSet_eq_empty he 0).of_iso ((homologyZeroIso M).symm ≪≫ (relativeHomologyIso M 0).symm)
    have h' : Subsingleton ℤ := ModuleCat.isZero_iff_subsingleton.1 h
    exact absurd (Subsingleton.elim (0 : ℤ) 1) (by norm_num)
  · let ρ := D.handleChainComplexReversal (forall_handleChainComplex_boundaryMatrix_eq_signedIntersection 3 _ _ _ _ D) (forall_handleChainComplex_boundaryMatrix_eq_signedIntersection 3 _ _ _ _ D.symm)
    let e : ∀ k, D.handleChainComplex.homology ℤ k ≅ ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M k := fun k => D.homologyIsoRelativeHomologyBottom k ≪≫ relativeHomologyIso M k
    let e' : ∀ k, D.symm.handleChainComplex.homology ℤ k ≅ ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M k :=
      fun k => D.symm.homologyIsoRelativeHomologyBottom k ≪≫ relativeHomologyIsoSymm M k
    have hP : Module.Projective ℤ (D.handleChainComplex.homology ℤ 0) :=
      Module.Projective.of_equiv (e 0 ≪≫ homologyZeroIso M).toLinearEquiv.symm
    have hex1 : LinearMap.range (D.handleChainComplex.boundary ℤ 1) = LinearMap.ker (D.handleChainComplex.boundary ℤ 0) :=
      (D.handleChainComplex.isZero_homology_iff ℤ 1).1 ((isZero_integralHomology_one M).of_iso (e 1))
    obtain ⟨σ, hσ⟩ := exists_generalizedInverse_boundary_zero _ hP
    refine ⟨?_, ?_, ?_⟩
    · have hz : IsZero (D.symm.handleChainComplex.homology ℤ 3) :=
        isZero_homology_of_duality ρ 3 1 rfl (ker_coboundary_one_eq_range _ hex1 σ hσ)
      exact ModuleCat.isZero_iff_subsingleton.1 (hz.of_iso (e' 3).symm)
    · exact eq_zero_of_smul_eq_zero_of_iso (e' 2) fun n x hn hx =>
        torsionFree_homology_of_duality ρ 2 rfl (fun n hn φ hφ => mem_range_coboundary_one_of_smul_mem _ hex1 σ hσ n hn φ hφ) n hn x hx
    · exact eq_zero_of_smul_eq_zero_of_iso (e' 4) fun n x hn hx => torsionFree_homology_of_gt_dim _ 4 (by omega) n hn x hx

theorem nonempty_integralHomology_four_iso_int [SimplyConnectedSpace M] : Nonempty (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4 ≅ ModuleCat.of ℤ ℤ) := by
  have hfin : Module.Finite ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4) := ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.finite_singularHomology_int (𝓡 4) 4
  have htf : Module.IsTorsionFree ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun r x h => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · refine Or.inr ((integralHomology_three_subsingleton_and_torsionFree M).2.2 r x hr ?_)
      rw [← int_smul_eq_zsmul]
      exact h
  have hfree : Module.Free ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4) := Module.free_of_finite_type_torsion_free'
  have hr := relativeSingularHomology_finrank_duality (closedCobordism M) (forall_handleChainComplex_boundaryMatrix_eq_signedIntersection 3) (interiorOrientation M) 4 0 rfl
  rw [(relativeHomologyIsoSymm M 4).toLinearEquiv.finrank_eq, (relativeHomologyIso M 0).toLinearEquiv.finrank_eq,
    (homologyZeroIso M).toLinearEquiv.finrank_eq] at hr
  have h1 : Module.finrank ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4) = 1 := by
    rw [hr]
    exact Module.finrank_self ℤ
  let b := Module.finBasisOfFinrankEq ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4) h1
  exact ⟨(b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)).toModuleIso⟩

end HandleComplexDuality

theorem closedFourManifoldTopHomology_holds : ClosedFourManifoldTopHomology := fun M _ _ _ _ => ⟨(HandleComplexDuality.integralHomology_three_subsingleton_and_torsionFree M).1, HandleComplexDuality.nonempty_integralHomology_four_iso_int M⟩

instance instFactClosedFourManifoldTopHomology : Fact ClosedFourManifoldTopHomology := ⟨closedFourManifoldTopHomology_holds⟩

theorem closedFourManifoldSecondHomologyTorsionFree_holds : ClosedFourManifoldSecondHomologyTorsionFree := fun M _ _ _ _ n x hn hx => (HandleComplexDuality.integralHomology_three_subsingleton_and_torsionFree M).2.1 n x hn hx

instance instFactClosedFourManifoldSecondHomologyTorsionFree : Fact ClosedFourManifoldSecondHomologyTorsionFree := ⟨closedFourManifoldSecondHomologyTorsionFree_holds⟩

end FourManifoldQuotient
