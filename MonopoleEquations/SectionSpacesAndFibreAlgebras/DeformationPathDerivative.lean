import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction

open scoped ContDiff Manifold

noncomputable section

namespace MonopoleEquations

theorem existsDeformationPathDerivative_of_existsDeformationPath [Fact ExistsDeformationPath] : ExistsDeformationPathOfSmooth := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B M c hM hc
  exact ((@Fact.out ExistsDeformationPath _) (B := B) M c hP hM hc).2.1

instance instFactExistsAdmissibleDeformationPath [Fact ExistsDeformationPath] : Fact ExistsDeformationPathOfSmooth := ⟨existsDeformationPathDerivative_of_existsDeformationPath⟩

end MonopoleEquations
