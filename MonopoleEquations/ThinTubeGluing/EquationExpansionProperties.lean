import MonopoleEquations.ThinTubeGluing.FieldEquationExpansion
import MonopoleEquations.ThinTubeGluing.FieldEquationSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions FieldEquationExpansion

theorem equationExpansionProperties_of_deformationExpansion [Fact DeformationExpansion] : EquationExpansionProperties := by
  intro e U N c he _ hc _
  refine ⟨contDiffOn_fieldEquations he hc, contDiffOn_defectDensity he hc, fun v hv x hx => ⟨norm_deformationOperator_sq e N c v x, ?_, linearizedEquations_eq_sub_fderiv e N c v x⟩⟩
  have hn : U ∈ 𝓝 x := he.isOpen.mem_nhds hx
  exact fieldEquations_add e c v x ((hc.differentiableOn (by simp) x hx).differentiableAt hn)
    ((hv.differentiableOn (by simp) x hx).differentiableAt hn)

instance instFactEquationExpansionProperties [Fact DeformationExpansion] : Fact EquationExpansionProperties := ⟨equationExpansionProperties_of_deformationExpansion⟩

end MonopoleEquations
