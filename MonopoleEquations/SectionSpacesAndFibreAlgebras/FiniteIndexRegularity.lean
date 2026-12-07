import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FiniteIndexSplitting
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexSplitting

theorem finiteIndex_prod_and_regularity_of_isGeometric [Fact DeformationOperatorSplitting] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact HypoellipticConsequences] [Fact ContinuousExtensionProperties]
    [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] [Fact BundleCocyclesOrthogonal]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V)
    (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem) (hg : 𝒟.IsGeometric 𝒮) (t : ℝ) :
    (∀ k, IsFiniteIndex ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t)))) ∧
    ∀ k (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : 𝒮.equationScale.CompletedLevel (k + 1)) (z : 𝒮.infinitesimalScale.CompletedLevel (k + 1)),
      𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x = 𝒮.equationScale.inclusion (k + 1) k y →
      𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t) x = 𝒮.infinitesimalScale.inclusion (k + 1) k z →
      ∃ w : 𝒮.configScale.CompletedLevel (k + 2), 𝒮.configScale.inclusion (k + 2) (k + 1) w = x := by
  have hF := (Fact.out : DeformationOperatorSplitting) X 𝒜 r s V P hP B 𝒟 𝒮 hg t 0
  obtain ⟨hWv, hF⟩ := hF
  obtain ⟨T, Ts, pL, pY, iL, iY, hF⟩ := hF
  obtain ⟨hTd, hTsd, hadj, -, hF⟩ := hF
  obtain ⟨hpLT, hpYT, -, hF⟩ := hF
  obtain ⟨dpL, dpY, diL, diY, -, -, hF⟩ := hF
  obtain ⟨hs, hL, hY⟩ := hF
  have KV := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have cxX := (Fact.out : ExistsCoordinateScale) X 𝒜 (ConfigurationFibre r s V) B.configCocycle KV.1
  have cxW := (Fact.out : ExistsCoordinateScale) X 𝒜 (OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) hWv
  have e1 := cxX.1 (𝒟.metric t).frameGeometry
  obtain ⟨τX, hτX⟩ := e1
  have cτX := hτX.1
  have lτX := hτX.2
  have e2 := cxW.1 (𝒟.metric t).frameGeometry
  obtain ⟨τW, hτW⟩ := e2
  have cτW := hτW.1
  have lτW := hτW.2
  have hadj' : ∀ u v, τW.innerForm 0 (T u) v = τX.innerForm 0 u (Ts v) := fun u v => by
    rw [lτW (T u) v, lτX u (Ts v)]; exact hadj u v
  have hellip := (Fact.out : FirstOrderSymmetricIsElliptic) X 𝒜 (ConfigurationFibre r s V) B.configCocycle KV.1 (OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) hWv (𝒟.metric t).frameGeometry
    τX τW cτX cτW lτX lτW T Ts hTd hTsd hadj'
  have gX := hellip.1
  have gW := hellip.2.1
  have hyp := hellip.2.2.2
  have hyp' : InnerProductScale.HasEllipticRegularity 𝒮.configScale τW 1 T :=
    ((Fact.out : HypoellipticConsequences) _ τX _ τW 1 T gX gW hyp).2.2.2.2.2.2 𝒮.configScale τW
      (cxX.2 τX 𝒮.configScale cτX hg.configScale_isEquivalentToCoordinateNorm) (cxW.2 τW τW cτW cτW) |>.2.2
  have cd := (Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 (OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) hWv
  have bpY : ∀ k, τW.IsBoundedLinear 𝒮.equationScale k k pY := fun k =>
    ((cd (EquationFibre r s V) B.equationCocycle KV.2.1 τW 𝒮.equationScale cτW hg.equationScale_isEquivalentToCoordinateNorm pY k).2.1 dpY)
  have bpL : ∀ k, τW.IsBoundedLinear 𝒮.infinitesimalScale k k pL := fun k =>
    ((cd (InfinitesimalGaugeAlgebra r s) B.adjointCocycle KV.2.2.1 τW 𝒮.infinitesimalScale cτW hg.infinitesimalScale_isEquivalent pL k).2.1 dpL)
  have biY : ∀ k, 𝒮.equationScale.IsBoundedLinear τW k k iY := fun k =>
    (((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 (EquationFibre r s V) B.equationCocycle KV.2.1 (OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) hWv 𝒮.equationScale τW hg.equationScale_isEquivalentToCoordinateNorm cτW iY k).2.1 diY)
  have biL : ∀ k, 𝒮.infinitesimalScale.IsBoundedLinear τW k k iL := fun k =>
    (((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 (InfinitesimalGaugeAlgebra r s) B.adjointCocycle KV.2.2.1 (OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) hWv 𝒮.infinitesimalScale τW hg.infinitesimalScale_isEquivalent cτW iL k).2.1 diL)
  have hD : 𝒮.sliceOperator t 0 = 𝒮.sliceBaseOperator t := by simp [ScaledGaugeSystem.sliceOperator]
  have hDF : 𝒮.linearizedEquation t 0 = 𝒮.linearTerm t := by simp [ScaledGaugeSystem.linearizedEquation]
  exact finiteIndex_prod_and_regularity_of_split 𝒮.configScale τW 𝒮.equationScale 𝒮.infinitesimalScale T pY pL iY iL hyp' bpY bpL biY biL hs hL hY _ _
    (hpYT.trans hDF) (hpLT.trans hD)

end FiniteIndexSplitting

theorem finiteIndexRegularity_holds [Fact DeformationOperatorSplitting] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact HypoellipticConsequences]
    [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] [Fact BundleCocyclesOrthogonal] : DeformationFiniteIndexRegular := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hg
  exact ⟨fun t k => (FiniteIndexSplitting.finiteIndex_prod_and_regularity_of_isGeometric X 𝒜 r s V P hP B 𝒟 𝒮 hg t).1 k,
    fun t k x y z hy hz => (FiniteIndexSplitting.finiteIndex_prod_and_regularity_of_isGeometric X 𝒜 r s V P hP B 𝒟 𝒮 hg t).2 k x y z hy hz⟩

instance instFactDeformationFiniteIndexRegular
    [Fact DeformationOperatorSplitting] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact HypoellipticConsequences]
    [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] [Fact BundleCocyclesOrthogonal] : Fact DeformationFiniteIndexRegular := ⟨finiteIndexRegularity_holds⟩

end MonopoleEquations
