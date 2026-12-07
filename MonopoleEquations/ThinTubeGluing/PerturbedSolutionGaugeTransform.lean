import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalSolutionFamilies

theorem op_col {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : W →L[ℝ] W) : EndColumnSpace.toContinuousLinearMap W (EndColumnSpace.columns W L) = L := by
  ext v
  simp [EndColumnSpace.toContinuousLinearMap, EndColumnSpace.columns]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ W).sum_repr' v]
  simp [map_sum, map_smul]

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem gaugeToFibreAlgebra_ad (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := by
  simp [QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebra.adjointPart, FibreAlgebra.mk, FibreAlgebra.toFibreAlgebraSum, FibreAlgebra.ofOrthogonalSum, op_col]
theorem gaugeToFibreAlgebra_m (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := by
  simp [QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebra.negativePart, FibreAlgebra.mk, FibreAlgebra.toFibreAlgebraSum, FibreAlgebra.ofOrthogonalSum, op_col]

theorem conjImMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits]
theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (u : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ u a = κ (u a) := by
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isPerturbedSolution_gaugeTransform [Fact GaugeInvarianceProperties] [Fact HasGaugeActionLaws] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {M : CompatibleMetric B} {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)}
    (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {c : Configuration 𝒜 2 2 RepresentationSpace} (hs : M.IsPerturbedSolution firstRepCouplings 0 N c) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)}
    (hg : B.IsGaugeTransformation g) : M.IsPerturbedSolution firstRepCouplings 0 N (M.applyGauge g c) := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  refine ⟨((@Fact.out HasGaugeActionLaws _) M firstRepCouplings hP).isSmoothConfiguration_gaugeTransform hg hs.1, fun a x hx => ?_⟩
  have hok : (M.localConfiguration c a).IsSmooth := ⟨M.frame_isSmoothOn a, hs.1.isConnection.smooth a, hs.1.isSmoothSection.1 a⟩
  have hu : IsSmoothUnitaryOn (g a) (M.localConfiguration c a).domain := ⟨hg.smooth a, hg.mem_unitary a⟩
  obtain ⟨-, hGL⟩ := (Fact.out : GaugeInvarianceProperties) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings hP (M.localConfiguration c a) (g a) hok hu
  obtain ⟨-, -, -, -, hη', hD', -⟩ := hGL x hx
  have h := hs.2 a x hx
  have hgu := hg.mem_unitary a x hx
  show _ = N a x (bifundamentalDoubletFirstRep.groupAction (g a x) (c.matterField a x))
  rw [hN.apply_groupAction_eq 0 a x hx (g a x) hgu (c.matterField a x), ← h]
  simp only [FibreAlgebra.actOnEquation, gaugeToFibreAlgebra_ad, gaugeToFibreAlgebra_m, Pi.zero_apply, sub_zero]
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only
    refine PiLp.ext fun b => ?_
    rw [selfDualTensorMap_one_apply]
    exact hη' b
  · exact hD'
end

end LocalSolutionFamilies
end MonopoleEquations
