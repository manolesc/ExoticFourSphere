import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraMomentBilinear
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open FibreAlgebraLinearMaps

theorem fibreAlgebraOperationsContinuousLinear_holds : FibreAlgebraOperationsContinuousLinear := by
  intro r s V _ _ _ P hP
  exact ⟨⟨mulBilinearMap, fun _ _ => rfl⟩, ⟨componentwiseStarCLM, fun _ => rfl⟩, ⟨actOnConfigBilinear, fun _ _ => rfl⟩, ⟨actOnEquationBilinear, fun _ _ => rfl⟩,
    ⟨adjointEnd, fun _ => rfl⟩, ⟨positiveSpinorEnd, fun _ => rfl⟩, ⟨negativeSpinorEnd, fun _ => rfl⟩, ⟨algebraComponent, fun _ => rfl⟩,
    ⟨ofComponentsCLM, fun _ => rfl⟩, ⟨negDerivMulStarBilinear, fun _ _ => rfl⟩, ⟨ofInfinitesimalGaugeAlgebraCLM P, fun _ => rfl⟩,
    ⟨fun c => uncoupledBilinearMap P - couplingToBilinearMap P c, contDiff_uncoupledBilinearMap_sub_couplingToBilinearMap P, uncoupledBilinearMap_sub_couplingToBilinearMap_apply P⟩, ⟨momentBilinearCLM P, fun _ _ => rfl⟩, contDiff_gaugeToFibreAlgebra P hP,
    fun g a p m => ⟨gaugePart_mk g a p m, adjointPart_mk g a p m, positivePart_mk g a p m, negativePart_mk g a p m⟩, mk_eta,
    fun w => ⟨gaugePart_star w, inner_adjointPart_star_apply w, inner_star_positivePart w, inner_star_negativePart w⟩⟩

instance instFactFibreAlgebraLinear : Fact FibreAlgebraOperationsContinuousLinear := ⟨fibreAlgebraOperationsContinuousLinear_holds⟩

end MonopoleEquations
