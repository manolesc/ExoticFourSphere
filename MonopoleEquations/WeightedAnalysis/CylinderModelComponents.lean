import MonopoleEquations.WeightedAnalysis.HalfBracketBasisRotations
import MonopoleEquations.WeightedAnalysis.FixedVectorsKernelIntersection
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ExponentialProductFixedVectors

theorem connectionComponent_zero_fieldSymbolComplexStructure (u : FieldSpace) : connectionComponent 0 (fieldSymbolComplexStructure u) = -connectionComponent 2 u := rfl
theorem connectionComponent_one_fieldSymbolComplexStructure (u : FieldSpace) : connectionComponent 1 (fieldSymbolComplexStructure u) = -connectionComponent 3 u := rfl
theorem connectionComponent_two_fieldSymbolComplexStructure (u : FieldSpace) : connectionComponent 2 (fieldSymbolComplexStructure u) = connectionComponent 0 u := rfl
theorem connectionComponent_three_fieldSymbolComplexStructure (u : FieldSpace) : connectionComponent 3 (fieldSymbolComplexStructure u) = connectionComponent 1 u := rfl
theorem spinorComponent_fieldSymbolComplexStructure (u : FieldSpace) : spinorComponent (fieldSymbolComplexStructure u) = imaginaryUnitAction 1 (spinorComponent u) := rfl
theorem connectionComponent_zero_fieldDiagonal (α β γ : ℝ) (u : FieldSpace) : connectionComponent 0 (fieldDiagonal α β γ u) = α • connectionComponent 0 u := rfl
theorem connectionComponent_one_fieldDiagonal (α β γ : ℝ) (u : FieldSpace) : connectionComponent 1 (fieldDiagonal α β γ u) = β • connectionComponent 1 u := rfl
theorem connectionComponent_two_fieldDiagonal (α β γ : ℝ) (u : FieldSpace) : connectionComponent 2 (fieldDiagonal α β γ u) = α • connectionComponent 2 u := rfl
theorem connectionComponent_three_fieldDiagonal (α β γ : ℝ) (u : FieldSpace) : connectionComponent 3 (fieldDiagonal α β γ u) = β • connectionComponent 3 u := rfl
theorem spinorComponent_fieldDiagonal (α β γ : ℝ) (u : FieldSpace) : spinorComponent (fieldDiagonal α β γ u) = γ • spinorComponent u := rfl
theorem connectionComponent_fieldInfinitesimalAction (ξ : GaugeAlgebra) (i : Fin 4) (u : FieldSpace) : connectionComponent i (fieldInfinitesimalAction ξ u) = InfinitesimalGaugeAlgebra.bracket ξ (connectionComponent i u) := rfl
theorem spinorComponent_fieldInfinitesimalAction (ξ : GaugeAlgebra) (u : FieldSpace) : spinorComponent (fieldInfinitesimalAction ξ u) = infinitesimalRepresentation ξ (spinorComponent u) := rfl

theorem prodMap_apply (f g : GaugeAlgebra →L[ℝ] GaugeAlgebra) (w : GaugeAlgebraPair) : f.prodMap g w = (f w.1, g w.2) := rfl

def connectionComponentsZeroTwo : FieldSpace →L[ℝ] GaugeAlgebraPair := (connectionComponent 0).prod (connectionComponent 2)
def connectionComponentsOneThree : FieldSpace →L[ℝ] GaugeAlgebraPair := (connectionComponent 1).prod (connectionComponent 3)

theorem connectionComponentsZeroTwo_comp_cylinderModel (D : CouplingPath) (e s : ℝ) : connectionComponentsZeroTwo ∘L ((-Real.pi) • (fieldSymbolComplexStructure ∘L D.cylinderModel e s)) =
    ((-Real.pi * (e - 1)) • prodComplexStructure + Real.pi • (InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s))).prodMap (InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s)))) ∘L connectionComponentsZeroTwo := by
  refine ContinuousLinearMap.ext fun u => Prod.ext ?_ ?_
  · simp only [connectionComponentsZeroTwo, ModelDeformationComplex.CouplingPath.cylinderModel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.prod_apply, prodMap_apply,
      map_smul, map_add, connectionComponent_zero_fieldSymbolComplexStructure, connectionComponent_two_fieldSymbolComplexStructure, connectionComponent_zero_fieldDiagonal, connectionComponent_two_fieldDiagonal, connectionComponent_fieldInfinitesimalAction, prodComplexStructure_apply, Prod.fst_add, Prod.smul_fst, map_neg]
    module
  · simp only [connectionComponentsZeroTwo, ModelDeformationComplex.CouplingPath.cylinderModel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.prod_apply, prodMap_apply,
      map_smul, map_add, connectionComponent_zero_fieldSymbolComplexStructure, connectionComponent_two_fieldSymbolComplexStructure, connectionComponent_zero_fieldDiagonal, connectionComponent_two_fieldDiagonal, connectionComponent_fieldInfinitesimalAction, prodComplexStructure_apply, Prod.snd_add, Prod.smul_snd, map_neg]
    module

theorem connectionComponentsOneThree_comp_cylinderModel (D : CouplingPath) (e s : ℝ) : connectionComponentsOneThree ∘L ((-Real.pi) • (fieldSymbolComplexStructure ∘L D.cylinderModel e s)) =
    ((-Real.pi * -(1 / 10)) • prodComplexStructure + Real.pi • (InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s))).prodMap (InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s)))) ∘L connectionComponentsOneThree := by
  refine ContinuousLinearMap.ext fun u => Prod.ext ?_ ?_
  · simp only [connectionComponentsOneThree, ModelDeformationComplex.CouplingPath.cylinderModel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.prod_apply, prodMap_apply,
      map_smul, map_add, connectionComponent_one_fieldSymbolComplexStructure, connectionComponent_three_fieldSymbolComplexStructure, connectionComponent_one_fieldDiagonal, connectionComponent_three_fieldDiagonal, connectionComponent_fieldInfinitesimalAction, prodComplexStructure_apply, Prod.fst_add, Prod.smul_fst, map_neg]
    module
  · simp only [connectionComponentsOneThree, ModelDeformationComplex.CouplingPath.cylinderModel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.prod_apply, prodMap_apply,
      map_smul, map_add, connectionComponent_one_fieldSymbolComplexStructure, connectionComponent_three_fieldSymbolComplexStructure, connectionComponent_one_fieldDiagonal, connectionComponent_three_fieldDiagonal, connectionComponent_fieldInfinitesimalAction, prodComplexStructure_apply, Prod.snd_add, Prod.smul_snd, map_neg]
    module

theorem imaginaryUnitAction_one_apply_apply (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 x) = -x := apply_apply_eq_of_mul_eq imaginaryUnitAction_one_mul_self x

theorem spinorComponent_comp_cylinderModel (D : CouplingPath) (e s : ℝ) : spinorComponent ∘L ((-Real.pi) • (fieldSymbolComplexStructure ∘L D.cylinderModel e s)) =
    ((Real.pi / 2) • imaginaryUnitAction 1 + Real.pi • infinitesimalRepresentation (torusVector (D.path.exponentsAt s))) ∘L spinorComponent := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [ModelDeformationComplex.CouplingPath.cylinderModel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, map_smul, map_add, spinorComponent_fieldSymbolComplexStructure, spinorComponent_fieldDiagonal, spinorComponent_fieldInfinitesimalAction, imaginaryUnitAction_one_apply_apply]
  module

end ExponentialProductFixedVectors
end MonopoleEquations
