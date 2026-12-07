import MonopoleEquations.WeightedAnalysis.NegationSymmetryScaledBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace MassComplexStructureEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity] [Fact SymbolComplexStructureProperties] [Fact StandardScaleOperatorBounds]
  [Fact StandardScaleElliptic]

theorem symmetricModelPart_add_smul_fiberDirectionPart_equivariant (D : CouplingPath) (hD : D.IsAdmissible) (t θ : ℝ) :
    ∀ z ∈ originComplement, (D.symmetricModelPart t z + θ • D.fiberDirectionPart t z) ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L (D.symmetricModelPart t (-z) + θ • D.fiberDirectionPart t (-z)) := by
  intro z hz
  obtain ⟨-, -, -, -, -, -, -, -, -, hEq⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  obtain ⟨e1, e2, -, -⟩ := hEq t z hz
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, e1, e2, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul]

theorem isScaledDerivBounded_symmetricModelPart_add_smul (D : CouplingPath) (hD : D.IsAdmissible) (t θ : ℝ) : IsScaledDerivBounded 0 (fun z => D.symmetricModelPart t z + θ • D.fiberDirectionPart t z) := by
  obtain ⟨hTs, hTp, -⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  exact isScaledDerivBounded_of_eqOn_puncturedPlane ((isScaledDerivBounded_of_family hTs t).add ((isScaledDerivBounded_of_family hTp t).smul θ)) fun z _ => rfl

theorem hasEllipticRegularity_of_representsFirstOrderOperator (D : CouplingPath) (hD : D.IsAdmissible) (sX : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry)) (hsX : IsStandardScale sX)
    (hsW : IsStandardScale sW) (t θ : ℝ) (P : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry)
    (hP : WeightedPuncturedPlane.RepresentsFirstOrderOperator P symbol (fun z => D.symmetricModelPart t z + θ • D.fiberDirectionPart t z)) : InnerProductScale.HasEllipticRegularity sX sW 1 P := by
  set Bθ : ℂ → FieldSpace →L[ℝ] DeformationTarget := fun z => D.symmetricModelPart t z + θ • D.fiberDirectionPart t z with hBθ
  have tB : IsScaledDerivBounded 0 Bθ := isScaledDerivBounded_symmetricModelPart_add_smul D hD t θ
  obtain ⟨cg, cgs, hC, -⟩ := (Fact.out : HomotopyCoercivity) D hD t
  obtain ⟨cP, cPs⟩ := hC θ 0 (IsScaledDerivBounded.zero _)
  simp only [Pi.zero_apply, add_zero] at cP cPs
  obtain ⟨h1, -, -, -, -, h6, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  set Bs' : ℂ → DeformationTarget →L[ℝ] FieldSpace := fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bθ z) with hBs'
  have tB' : IsScaledDerivBounded 0 (adjointZerothOrderTerm symbolAdjoint Bs') := isScaledDerivBounded_adjointZerothOrderTerm symbolAdjoint Bs' (isScaledDerivBounded_adjoint tB)
  have eB' : ∀ z ∈ originComplement, adjointZerothOrderTerm symbolAdjoint Bs' z ∘L deformationNegationSymmetry = fieldNegationSymmetry ∘L adjointZerothOrderTerm symbolAdjoint Bs' (-z) :=
    adjointZerothOrderTerm_comp_equivariant symbolAdjoint Bs' (fun i => (h6 i).2) (fun z hz => adjoint_comp_equivariant fieldNegationSymmetry_isAdjointPair_self deformationNegationSymmetry_isAdjointPair_self Bθ (symmetricModelPart_add_smul_fiberDirectionPart_equivariant D hD t θ) hz)
  have eg : ∀ i, (fun i => -symbolAdjoint i) i ∘L deformationNegationSymmetry = -fieldNegationSymmetry ∘L (fun i => -symbolAdjoint i) i := fun i => by
    simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, (h6 i).2]
  obtain ⟨-, -, -, e4, -, -, -, -⟩ := (Fact.out : StandardScaleOperatorBounds) DeformationTarget deformationNegationSymmetry sW hsW FieldSpace fieldNegationSymmetry sX hsX
  obtain ⟨Ps, hPs⟩ := e4 (fun i => -symbolAdjoint i) (adjointZerothOrderTerm symbolAdjoint Bs') tB' eg eB'
  obtain ⟨-, -, -, -, -, -, -, e8⟩ := (Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry sX hsX DeformationTarget deformationNegationSymmetry sW hsW
  have hip := (e8 P Ps symbol symbolAdjoint Bθ Bs' tB (isScaledDerivBounded_adjoint tB) h1
    (fun z _ v w => (ContinuousLinearMap.adjoint_inner_right _ _ _).symm) hP hPs).2
  obtain ⟨-, hE⟩ := (Fact.out : StandardScaleElliptic) FieldSpace fieldNegationSymmetry sX hsX DeformationTarget deformationNegationSymmetry sW hsW
  exact ((hE P symbol Bθ hP tB cg cP).2.2 Ps (fun i => -symbolAdjoint i) (adjointZerothOrderTerm symbolAdjoint Bs') hPs tB' cgs cPs hip).2
end

section
variable [Fact SymbolComplexStructureProperties] [Fact MassTermProperties]

theorem symmetricModelPart_apply_fieldMassComplexStructure (D : CouplingPath) (hD : D.IsAdmissible) (t : ℝ) (z : ℂ) (v : FieldSpace) : D.symmetricModelPart t z (fieldMassComplexStructure v) = deformationMassComplexStructure (D.symmetricModelPart t z v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, h14, h15, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : MassTermProperties) D hD
  have g : ∀ i w, symbol i (fieldMassComplexStructure w) = deformationMassComplexStructure (symbol i w) := fun i w => by simpa using DFunLike.congr_fun (h13 i) w
  have r : ∀ ξ w, fieldInfinitesimalAction ξ (fieldMassComplexStructure w) = fieldMassComplexStructure (fieldInfinitesimalAction ξ w) := fun ξ w => by
    simpa using DFunLike.congr_fun (h15 ξ).2.1 w
  have d : ∀ α β γ w, fieldDiagonal α β γ (fieldMassComplexStructure w) = fieldMassComplexStructure (fieldDiagonal α β γ w) := fun α β γ w => by
    simpa using DFunLike.congr_fun (h14 α β γ).1 w
  have m : ∀ w, D.massTerm (fieldMassComplexStructure w) = deformationMassComplexStructure (D.massTerm w) := fun w => by simpa using DFunLike.congr_fun h6 w
  simp only [ModelDeformationComplex.CouplingPath.symmetricModelPart, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.comp_apply, map_add, r, d, g, m,
    map_smul, map_sum]

theorem symbol_apply_fieldMassComplexStructure (i : Fin 2) (w : FieldSpace) : symbol i (fieldMassComplexStructure w) = deformationMassComplexStructure (symbol i w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  simpa using DFunLike.congr_fun (h13 i) w

theorem firstOrderOperator_symmetricModelPart_massComplexStructure (D : CouplingPath) (hD : D.IsAdmissible) (t : ℝ) (J : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry) (hJ : WeightedPuncturedPlane.RepresentsMultiplication J (fun _ => fieldMassComplexStructure))
    (u : rapidEquivariantSubmodule fieldNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    firstOrderOperator symbol (D.symmetricModelPart t) (J u).1 z = deformationMassComplexStructure (firstOrderOperator symbol (D.symmetricModelPart t) u.1 z) := by
  have hr : IsRapidlyDecaying u.1 := isRapidlyDecaying_of_mem_rapidEquivariantSubmodule u
  have hd : DifferentiableAt ℝ u.1 z := differentiableAt_of_contDiffOn_puncturedPlane (hr 0).contDiffOn hz
  have hf : fderiv ℝ (J u).1 z = fieldMassComplexStructure.comp (fderiv ℝ u.1 z) := by
    rw [fderiv_congr_of_eqOn_puncturedPlane hz (fun w hw => hJ u w hw)]; exact fderiv_clm_apply_comp fieldMassComplexStructure hd
  simp only [firstOrderOperator, hf, hJ u z hz, ContinuousLinearMap.comp_apply, symbol_apply_fieldMassComplexStructure, symmetricModelPart_apply_fieldMassComplexStructure D hD, map_add, map_smul,
    map_sum]
end

end MassComplexStructureEquivariance
end MonopoleEquations
