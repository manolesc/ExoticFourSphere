import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeActionTriviality
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeElementContinuousExtension
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricGaugeAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
set_option maxHeartbeats 1600000 in
theorem gaugeGroupRealization_holds [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact ContinuousExtensionProperties]
    [Fact ExistsCoordinateScale] [Fact HasSmoothSectionCalculus] [Fact UnitaryCentreAndAdjointKernel] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] : RealizationGaugeGroupsCorrespond := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒟' J J' ℛ ℛ' t t' u₀ he hu₀
  have hE : ContinuousExtensionProperties := Fact.out
  have hV : ℛ.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  have hV' : ℛ'.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟' ℛ'.scaledSystem ℛ'.isGeometric
  obtain ⟨kX, kY, -, kA, -, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  refine ⟨fun γ hγ => ?_, fun γ => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, -, -, -, -, hpr, -, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
    obtain ⟨hgau, -⟩ := (Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
    obtain ⟨g, hg, hval, -⟩ := hgau t γ 0 0 (by rw [hγ])
    obtain ⟨-, hsv, -⟩ := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
    obtain ⟨-, hact, -, -, -, htriv⟩ := hsv g γ hval
    refine htriv.2 (GaugeActionRealization.isTrivial_of_forall_gaugeAction_eq_self (Fact.out (p := HasSmoothSectionCalculus)) (Fact.out : UnitaryCentreAndAdjointKernel) hpr hLg kX ℛ.isGeometric t g hg
      fun u => ?_)
    have h1 := hact t u
    rw [hγ] at h1
    exact ((hE _ ℛ.scaledSystem.configScale _ ℛ.scaledSystem.configScale (7 + 1) (7 + 1)).2.2.2.1 h1).symm
  · have hco : ExistsCoordinateScale := Fact.out
    have hBA := (((hco X 𝒜 _ B.fibreAlgebraCocycle kA).2 ℛ.scaledSystem.algebraScale ℛ'.scaledSystem.algebraScale ℛ.isGeometric.algebraScale_isEquivalent ℛ'.isGeometric.algebraScale_isEquivalent) (7 + 2)).1
    have hBX := (((hco X 𝒜 _ B.configCocycle kX).2 ℛ.scaledSystem.configScale ℛ'.scaledSystem.configScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ'.isGeometric.configScale_isEquivalentToCoordinateNorm) (7 + 1)).1
    have hBY := (((hco X 𝒜 _ B.equationCocycle kY).2 ℛ.scaledSystem.equationScale ℛ'.scaledSystem.equationScale ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm ℛ'.isGeometric.equationScale_isEquivalentToCoordinateNorm) 7).1
    exact GaugeActionRealization.exists_gaugeElement_commute_continuousExtension hE hV hV' ℛ.isLevelCompletion ℛ'.isLevelCompletion t t' u₀ hBA hBX hBY
      (GaugeActionRealization.mem_gaugeGroup_of_isGeometric ℛ.isGeometric ℛ'.isGeometric) (GaugeActionRealization.equationAction_eq_of_isGeometric ℛ.isGeometric ℛ'.isGeometric)
      (GaugeActionRealization.action_add_section_eq_of_eqOnTargets (Fact.out : GeometricSystemCorrespondence) hP ℛ.isGeometric ℛ'.isGeometric t t' u₀ he hu₀) γ

instance instFactRealizationGroupProperties
    [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact ContinuousExtensionProperties]
    [Fact ExistsCoordinateScale] [Fact HasSmoothSectionCalculus] [Fact UnitaryCentreAndAdjointKernel] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] : Fact RealizationGaugeGroupsCorrespond := ⟨gaugeGroupRealization_holds⟩
end MonopoleEquations
