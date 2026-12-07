import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraExponentialLocalInverse

noncomputable section
namespace MonopoleEquations

theorem fibreAlgebraGaugeGroupProperties [Fact FibreAlgebraOperationsContinuousLinear] : FibreAlgebraGaugeGroupProperties := by
  intro r s V _ _ _ P hP L hL
  exact ⟨FibreAlgebraExponential.gaugeToFibreAlgebra_one hP, FibreAlgebraExponential.gaugeToFibreAlgebra_mul hP, FibreAlgebraExponential.gaugeToFibreAlgebra_star hP,
    fun g hg ↦ FibreAlgebraExponential.gaugeToFibreAlgebra_mul_star_of_mem_unitary hP hg, FibreAlgebraExponential.isCompact_image_unitary_gaugeToFibreAlgebra hP,
    FibreAlgebraExponential.exp_infinitesimalToFibreAlgebra_apply_one hP L hL, FibreAlgebraExponential.eq_infinitesimalToFibreAlgebra_of_exp_apply_one_eq hP L hL,
    fun g hg ξ ↦ ⟨FibreAlgebraExponential.gaugeToFibreAlgebra_mul_infinitesimalToFibreAlgebra hP hg ξ, fun _ ↦ FibreAlgebraExponential.fderiv_gaugeToFibreAlgebra_toGaugeAlgebra_mul hP g ξ⟩⟩

instance instFactFibreAlgebraGroup [Fact FibreAlgebraOperationsContinuousLinear] : Fact FibreAlgebraGaugeGroupProperties := ⟨fibreAlgebraGaugeGroupProperties⟩

end MonopoleEquations
