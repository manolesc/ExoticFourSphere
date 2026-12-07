import MonopoleEquations.WeightedAnalysis.AdjointFarFieldCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace FarFieldCoercivity
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem isCoerciveOn_innerDisk [Fact ScaledDerivBoundedCalculus] [Fact SymbolComplexStructureProperties] [Fact TipWeightNotExponent] [Fact CoerciveOnInnerDisk] (D : CouplingPath) (hD : D.IsAdmissible) (s e : ℝ)
    (he : e = 1 / 10 ∨ e = -(1 / 10)) (B : ℂ → FieldSpace →L[ℝ] DeformationTarget) (hB : IsScaledDerivBounded 0 B)
    (ht : SmallAtInfinityOn innerDisk (fun z => B z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel e s)) :
    IsOrthonormalAnticommuting symbol ∧ IsOrthonormalAnticommuting (fun i => -symbolAdjoint i) ∧ IsCoerciveOn innerDisk fieldNegationSymmetry symbol B ∧
      IsCoerciveOn innerDisk deformationNegationSymmetry (fun i => -symbolAdjoint i)
        (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  exact (Fact.out : CoerciveOnInnerDisk) FieldSpace DeformationTarget fieldNegationSymmetry fieldSymbolComplexStructure (D.cylinderModel e s) deformationNegationSymmetry symbol symbolAdjoint B
    (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z))
    ((Fact.out : TipWeightNotExponent) D hD s e he) h1 h2 h3 h4 h5 (h6 0).1 hB (isScaledDerivBounded_adjoint hB)
    (fun z _ v w => (ContinuousLinearMap.adjoint_inner_right (B z) v w).symm) ht

theorem isCoerciveOn_outsideUnitDisk [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact MassTermProperties] [Fact CrossTermsVanishFar] [Fact CoerciveOutsideUnitDisk]
    [Fact CoerciveGluingPerturbation] (D : CouplingPath) (hD : D.IsAdmissible) (s θ : ℝ) (B : ℂ → FieldSpace →L[ℝ] DeformationTarget) (hB : IsScaledDerivBounded 0 B)
    (hf : SmallAtInfinityOn outsideUnitDisk (fun z => B z - (D.massTerm + θ • D.fiberDirectionPart s z))) :
    IsCoerciveOn outsideUnitDisk fieldNegationSymmetry symbol B ∧ IsCoerciveOn outsideUnitDisk deformationNegationSymmetry (fun i => -symbolAdjoint i)
      (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z)) := by
  have hM := (Fact.out : MassTermProperties) D hD
  have tBp : IsScaledDerivBounded 0 (D.fiberDirectionPart s) := isScaledDerivBounded_of_family ((Fact.out : CoefficientsScaledBoundedEquivariant) D hD).2.1 s
  have tm : IsScaledDerivBounded 0 (fun z => D.massTerm + θ • D.fiberDirectionPart s z) := (isScaledDerivBounded_const D.massTerm).add (tBp.smul θ)
  constructor
  · have c0 := (Fact.out : CoerciveOutsideUnitDisk) FieldSpace DeformationTarget fieldNegationSymmetry symbol (fun z => D.massTerm + θ • D.fiberDirectionPart s z) D.massTerm tm hM.1 hM.2.2.2.1
      (fun z hz v => by
        have := ((Fact.out : CrossTermsVanishFar) D hD s z hz).1 v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
          add_sub_cancel_left, real_inner_smul_left, this, mul_zero])
    refine ((Fact.out : CoerciveGluingPerturbation) FieldSpace DeformationTarget fieldNegationSymmetry symbol _ tm).2 outsideUnitDisk B hB ?_ c0
    intro ε hε
    obtain ⟨R, hR⟩ := hf ε hε
    exact ⟨R, fun z hz hS hr => by rw [norm_sub_rev]; exact hR z hz hS hr⟩
  · exact adjoint_isCoerciveOn_outsideUnitDisk deformationNegationSymmetry symbolAdjoint D.massTerm (D.fiberDirectionPart s) B θ hB tBp hM.2.1 hM.2.2.2.2.1
      (fun z hz => ((Fact.out : CrossTermsVanishFar) D hD s z hz).2) hf

theorem isCoercive_and_adjoint_isCoercive [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact CrossTermsVanishFar]
    [Fact TipWeightNotExponent] [Fact CoerciveOnInnerDisk] [Fact CoerciveOutsideUnitDisk] [Fact CoerciveGluingPerturbation] (D : CouplingPath) (hD : D.IsAdmissible) (s e θ : ℝ)
    (he : e = 1 / 10 ∨ e = -(1 / 10)) (B : ℂ → FieldSpace →L[ℝ] DeformationTarget) (hB : IsScaledDerivBounded 0 B)
    (ht : SmallAtInfinityOn innerDisk (fun z => B z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel e s))
    (hf : SmallAtInfinityOn outsideUnitDisk (fun z => B z - (D.massTerm + θ • D.fiberDirectionPart s z))) :
    IsOrthonormalAnticommuting symbol ∧ IsOrthonormalAnticommuting (fun i => -symbolAdjoint i) ∧ IsGloballyCoercive fieldNegationSymmetry symbol B ∧
      IsGloballyCoercive deformationNegationSymmetry (fun i => -symbolAdjoint i)
        (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z)) := by
  obtain ⟨c1, c2, t1, t2⟩ := isCoerciveOn_innerDisk D hD s e he B hB ht
  obtain ⟨f1, f2⟩ := isCoerciveOn_outsideUnitDisk D hD s θ B hB hf
  exact ⟨c1, c2, ((Fact.out : CoerciveGluingPerturbation) FieldSpace DeformationTarget fieldNegationSymmetry symbol B hB).1 t1 f1,
    ((Fact.out : CoerciveGluingPerturbation) DeformationTarget FieldSpace deformationNegationSymmetry _ _ (isScaledDerivBounded_adjointZerothOrderTerm symbolAdjoint (isScaledDerivBounded_adjoint hB))).1 t2 f2⟩

end FarFieldCoercivity

open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath FarFieldCoercivity

theorem homotopyCoercivity_holds [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact CoefficientAsymptotics] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties]
    [Fact CrossTermsVanishFar] [Fact TipWeightNotExponent] [Fact CoerciveOnInnerDisk] [Fact CoerciveOutsideUnitDisk] [Fact CoerciveGluingPerturbation] : HomotopyCoercivity := by
  intro D hD s
  have hT := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  have tBs : IsScaledDerivBounded 0 (D.symmetricModelPart s) := isScaledDerivBounded_of_family hT.1 s
  have tBp : IsScaledDerivBounded 0 (D.fiberDirectionPart s) := isScaledDerivBounded_of_family hT.2.1 s
  have tBk : IsScaledDerivBounded (-1) (D.remainderPart s) := isScaledDerivBounded_of_family hT.2.2.1 s
  have tBfl : IsScaledDerivBounded 0 (D.conjugatedZerothOrderPart s) := hT.2.2.2.2.1 s
  have a1 : SmallAtInfinityOn innerDisk (fun z => D.symmetricModelPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (1 / 10) s) := fun ε hε => by
    obtain ⟨R, hR⟩ := (Fact.out : CoefficientAsymptotics) D hD s ε hε
    exact ⟨R, fun z hz hS hr => ((hR z hz hr).1 hS).1⟩
  have a2 : SmallAtInfinityOn innerDisk (D.fiberDirectionPart s) := fun ε hε => by
    obtain ⟨R, hR⟩ := (Fact.out : CoefficientAsymptotics) D hD s ε hε
    exact ⟨R, fun z hz hS hr => ((hR z hz hr).1 hS).2.1⟩
  have a3 : SmallAtInfinityOn innerDisk (fun z => D.conjugatedZerothOrderPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (-(1 / 10)) s) := fun ε hε => by
    obtain ⟨R, hR⟩ := (Fact.out : CoefficientAsymptotics) D hD s ε hε
    exact ⟨R, fun z hz hS hr => ((hR z hz hr).1 hS).2.2⟩
  have a4 : SmallAtInfinityOn outsideUnitDisk (fun z => D.symmetricModelPart s z - D.massTerm) := fun ε hε => by
    obtain ⟨R, hR⟩ := (Fact.out : CoefficientAsymptotics) D hD s ε hε
    exact ⟨R, fun z hz hS hr => ((hR z hz hr).2 hS).1⟩
  have a5 : SmallAtInfinityOn outsideUnitDisk (fun z => D.conjugatedZerothOrderPart s z - D.modelCoefficient s z) := fun ε hε => by
    obtain ⟨R, hR⟩ := (Fact.out : CoefficientAsymptotics) D hD s ε hε
    exact ⟨R, fun z hz hS hr => ((hR z hz hr).2 hS).2⟩
  have hfl : SmallAtInfinityOn outsideUnitDisk (fun z => D.conjugatedZerothOrderPart s z - (D.massTerm + (1 : ℝ) • D.fiberDirectionPart s z)) := by
    refine smallAtInfinityOn_of_norm_le (smallAtInfinityOn_add (smallAtInfinityOn_add a5 a4) (smallAtInfinityOn_of_isScaledDerivBounded outsideUnitDisk tBk)) fun z _ _ => le_of_eq ?_
    congr 1
    simp only [CouplingPath.modelCoefficient, one_smul]
    abel
  obtain ⟨c1, c2, d1, d2⟩ := isCoercive_and_adjoint_isCoercive D hD s (-(1 / 10)) 1 (Or.inr rfl) (D.conjugatedZerothOrderPart s) tBfl a3 hfl
  refine ⟨c1, c2, fun θ K hK => ?_, d1, d2⟩
  have tK0 : IsScaledDerivBounded 0 K := isScaledDerivBounded_mono (by norm_num) hK
  have sK := smallAtInfinityOn_of_isScaledDerivBounded innerDisk hK
  have sKf := smallAtInfinityOn_of_isScaledDerivBounded outsideUnitDisk hK
  have hB : IsScaledDerivBounded 0 (fun z => D.symmetricModelPart s z + θ • D.fiberDirectionPart s z + K z) := (tBs.add (tBp.smul θ)).add tK0
  have ht : SmallAtInfinityOn innerDisk (fun z => (D.symmetricModelPart s z + θ • D.fiberDirectionPart s z + K z) - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (1 / 10) s) := by
    refine smallAtInfinityOn_of_norm_le (smallAtInfinityOn_add (smallAtInfinityOn_add a1 (smallAtInfinityOn_smul θ a2)) sK) fun z _ _ => le_of_eq ?_
    congr 1
    abel
  have hf : SmallAtInfinityOn outsideUnitDisk (fun z => (D.symmetricModelPart s z + θ • D.fiberDirectionPart s z + K z) - (D.massTerm + θ • D.fiberDirectionPart s z)) := by
    refine smallAtInfinityOn_of_norm_le (smallAtInfinityOn_add a4 sKf) fun z _ _ => le_of_eq ?_
    congr 1
    abel
  obtain ⟨-, -, e1, e2⟩ := isCoercive_and_adjoint_isCoercive D hD s (1 / 10) θ (Or.inl rfl) _ hB ht hf
  exact ⟨e1, e2⟩

instance instFactCoerciveEstimate
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact CoefficientAsymptotics] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties]
    [Fact CrossTermsVanishFar] [Fact TipWeightNotExponent] [Fact CoerciveOnInnerDisk] [Fact CoerciveOutsideUnitDisk] [Fact CoerciveGluingPerturbation] : Fact HomotopyCoercivity :=
  ⟨homotopyCoercivity_holds⟩

end MonopoleEquations
