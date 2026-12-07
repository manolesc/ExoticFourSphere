import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AllNormsSmoothLocalConvergence
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothConvergenceComposition
open scoped ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations

open SmoothConvergenceNorms in
theorem scaleConvergenceIffSmoothConvergence [Fact ChartJetNormBound] [Fact AtlasShrinkingExists] : ScaleConvergenceIffSmoothConvergence := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 W _ _ _ κ hκ σ hσ
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  refine ⟨fun ι l u v => ⟨fun h a => tendstoSmoothLocally_of_tendstoInAllNorms hκ hσ K h a, fun h => tendstoInAllNorms_of_tendstoSmoothLocally hσ K h⟩,
    fun ι l t t₀ ht a => tendstoSmoothLocally_comp_of_tendsto (𝒜.chart a).open_target (𝒟.contDiffOn_referencePotential a) ht,
    fun A _ D u t C hD hu htL a => ⟨iteratedFDerivTwoDistBoundedOnCompacts_of_dist_le_mul hκ hσ K hu a, iteratedFDerivTwoDistBoundedOnCompacts_of_dist_le_mul_dist (𝒜.chart a).open_target (𝒟.contDiffOn_referencePotential a) hD htL⟩⟩

instance instFactConvergenceComparison [Fact ChartJetNormBound] [Fact AtlasShrinkingExists] :
    Fact ScaleConvergenceIffSmoothConvergence := ⟨scaleConvergenceIffSmoothConvergence⟩

end MonopoleEquations
