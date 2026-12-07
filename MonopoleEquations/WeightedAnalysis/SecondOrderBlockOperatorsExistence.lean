import MonopoleEquations.WeightedAnalysis.BlockProjectionsGaugeFixing
open scoped Topology RealInnerProductSpace ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockOperators
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def adjointCLM (A B : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] : (A →L[ℝ] B) →L[ℝ] (B →L[ℝ] A) where
  toFun X := ContinuousLinearMap.adjoint (𝕜 := ℝ) X
  map_add' X Y := map_add _ X Y
  map_smul' c X := by simp
  cont := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := A) (F := B)).continuous

theorem adjointMap_apply {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] (X : A →L[ℝ] B) :
    adjointCLM A B X = ContinuousLinearMap.adjoint (𝕜 := ℝ) X := rfl

theorem isAdjoint_adjoint {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] (X : A →L[ℝ] B) :
    IsAdjointPair X (ContinuousLinearMap.adjoint (𝕜 := ℝ) X) :=
  fun v w => (ContinuousLinearMap.adjoint_inner_right X v w).symm

theorem boundedInScale_of_pointwise_tame [Fact StandardScaleOperatorBounds] [Fact OperatorPathLaws] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {t : InnerProductScale (rapidEquivariantSubmodule σ)} {t' : InnerProductScale (rapidEquivariantSubmodule σ')} (ht : IsStandardScale t)
    (ht' : IsStandardScale t') {K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'} {B : ℂ → W →L[ℝ] W'} (hK : WeightedPuncturedPlane.RepresentsMultiplication K B) (hB : IsScaledDerivBounded 0 B) :
    t.IsOrderOne t' K := fun k => by
  have h := ((Fact.out : StandardScaleOperatorBounds) W σ t ht W' σ' t' ht').2.2.2.2.1 K B 0 hK (by simpa using hB) k
  exact ((Fact.out : OperatorPathLaws) _ t _ t').2.2.2.1 K (k + 0) k (k + 1) k h (by omega) le_rfl

section
variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity] [Fact DeformationTargetSplitting]
  [Fact WeightOperatorProperties] [Fact CodiffAdjointInfinitesimalAction] [Fact LinearizationCompActionIsMultiplication] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic]

set_option maxHeartbeats 1600000 in
theorem exists_secondOrderBlockOperators {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮) (s : ℝ) (sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry))
    (hsW : IsStandardScale sW) :
    ∃ O : SecondOrderBlockOperators D 𝒮 s sW, O.IsAdmissible ∧ InnerProductScale.IsElliptic 𝒮.configScale sW O.deformationOperator O.deformationAdjoint ∧ InnerProductScale.IsElliptic sW 𝒮.configScale O.deformationParametrix O.deformationOp ∧ IsRapidlyDecaying O.pointwiseGaugeToEquation := by
  have sX := h𝒮.configScale_isStandard
  have sY := h𝒮.equationScale_isStandard
  have sM := h𝒮.sliceScale_isStandard
  obtain ⟨qY, qM, jY, jM, hqY, hqM, hjY, hjM, hgW, hsplit, hT⟩ := (Fact.out : DeformationTargetSplitting) D hD 𝒮 h𝒮 sW hsW
  obtain ⟨K, -, -, hK, hK0, -⟩ := hT s 0
  obtain rfl := hK0 rfl
  have e0 : (fun z => D.modelCoefficient s z + (0 : ℂ → FieldSpace →L[ℝ] DeformationTarget) z) = D.modelCoefficient s := funext fun z => by simp
  rw [e0] at hK
  obtain ⟨-, -, hBk, hB, hBfl, -, -, -, -, heq⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  obtain ⟨hcl, hcls, hco, hcof, hcofs⟩ := (Fact.out : HomotopyCoercivity) D hD s
  obtain ⟨hga, -, -, -, -, hgσ, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  have hL := (Fact.out : WeightOperatorProperties) D hD s
  obtain ⟨k, hk, hk0, hkσ, hkDF⟩ := (Fact.out : LinearizationCompActionIsMultiplication) D hD 𝒮 h𝒮 s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hN2, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h26, -⟩ := (Fact.out : FieldComponentProperties)
  have tB : IsScaledDerivBounded 0 (D.modelCoefficient s) := isScaledDerivBounded_apply_of_family hB s
  have eB : ∀ z ∈ originComplement, D.modelCoefficient s z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.modelCoefficient s (-z) := fun z hz => by
    obtain ⟨e1, e2, e3, -⟩ := heq s z hz
    simp only [CouplingPath.modelCoefficient, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, e1, e2, e3]
  have tBs : IsScaledDerivBounded 0 (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.modelCoefficient s z)) := isScaledDerivBounded_map_clm (adjointCLM FieldSpace DeformationTarget) tB
  have tFs : IsScaledDerivBounded 0 (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.conjugatedZerothOrderPart s z)) :=
    isScaledDerivBounded_map_clm (adjointCLM FieldSpace DeformationTarget) (hBfl s)
  have hgs : ∀ i, (fun i => -symbolAdjoint i) i ∘L deformationNegationSymmetry = -fieldNegationSymmetry ∘L (fun i => -symbolAdjoint i) i := fun i => by
    ext v
    have h2 := congrArg (fun L : DeformationTarget →L[ℝ] FieldSpace => L v) (hgσ i).2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at h2
    simp [h2]
  have eBs := adjointZerothOrderTerm_comp_eq_comp_neg symbolAdjoint (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.modelCoefficient s z)) (fun i => (hgσ i).2)
    (fun z hz => adjoint_comp_eq_comp_adjoint_neg isAdjointPair_fieldNegationSymmetry isAdjointPair_deformationNegationSymmetry _ eB hz)
  have eFs := adjointZerothOrderTerm_comp_eq_comp_neg symbolAdjoint (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.conjugatedZerothOrderPart s z)) (fun i => (hgσ i).2)
    (fun z hz => adjoint_comp_eq_comp_adjoint_neg isAdjointPair_fieldNegationSymmetry isAdjointPair_deformationNegationSymmetry _ (fun z hz => (heq s z hz).2.2.2) hz)
  have oXW := (Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale sX DeformationTarget deformationNegationSymmetry sW hsW
  have oWX := (Fact.out : StandardScaleOperatorBounds) DeformationTarget deformationNegationSymmetry sW hsW FieldSpace fieldNegationSymmetry 𝒮.configScale sX
  obtain ⟨Ts, rTs⟩ := oWX.2.2.2.1 (fun i => -symbolAdjoint i) _ (isScaledDerivBounded_adjointZerothOrderTerm symbolAdjoint _ tBs) hgs eBs
  obtain ⟨Tf, rTf⟩ := oXW.2.2.2.1 symbol (D.conjugatedZerothOrderPart s) (hBfl s) (fun i => (hgσ i).1) (fun z hz => (heq s z hz).2.2.2)
  obtain ⟨Tp, rTp⟩ := oWX.2.2.2.1 (fun i => -symbolAdjoint i) _ (isScaledDerivBounded_adjointZerothOrderTerm symbolAdjoint _ tFs) hgs eFs
  have TTs := (oXW.2.2.2.2.2.2.2 _ Ts symbol symbolAdjoint (D.modelCoefficient s) _ tB tBs hga (fun z _ => isAdjoint_adjoint _) hK rTs).2
  have TfTp := (oXW.2.2.2.2.2.2.2 Tf Tp symbol symbolAdjoint (D.conjugatedZerothOrderPart s) _ (hBfl s) tFs hga (fun z _ => isAdjoint_adjoint _) rTf rTp).2
  have oXX := (Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale sX FieldSpace fieldNegationSymmetry 𝒮.configScale sX
  have oWW := (Fact.out : StandardScaleOperatorBounds) DeformationTarget deformationNegationSymmetry sW hsW DeformationTarget deformationNegationSymmetry sW hsW
  have oMM := (Fact.out : StandardScaleOperatorBounds) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale sM GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale sM
  have oYM := (Fact.out : StandardScaleOperatorBounds) EquationSpace equationNegationSymmetry 𝒮.equationScale sY GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale sM
  obtain ⟨NX, rNX⟩ := oXX.2.2.1 _ (D.fieldPairingScale s) hL.1 (fun z hz => (hL.2.2 z hz).1)
  obtain ⟨NY, rNY⟩ := oWW.2.2.1 _ (D.equationPairingScale s) hL.2.1 (fun z hz => (hL.2.2 z hz).2.1)
  have tN : IsScaledDerivBounded (-2) (fun z => D.weightedPairingRatio s z • (1 : GaugeAlgebra →L[ℝ] GaugeAlgebra)) :=
    isScaledDerivBounded_congr (isScaledDerivBounded_map_clm (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (1 : GaugeAlgebra →L[ℝ] GaugeAlgebra)) (hN2 s).1)
      (fun z _ => by simp)
  obtain ⟨NM, rNM⟩ := oMM.2.2.1 _ _ tN (fun z hz => by ext v; simp [weightedPairingRatio_neg hD])
  obtain ⟨Sc, rSc⟩ := oMM.2.2.1 0 (fun _ => InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling) (isScaledDerivBounded_const _) (fun z hz => (h26 D.sqrtTwiceCoupling).2.2.1)
  have tR2 : IsScaledDerivBounded 0 (fun z => -(InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) (k z))) :=
    isScaledDerivBounded_congr (isScaledDerivBounded_map_clm (-(ContinuousLinearMap.compL ℝ EquationSpace GaugeAlgebra GaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling)) ∘L adjointCLM GaugeAlgebra EquationSpace) (hk 0))
      (fun z _ => by simp [adjointMap_apply])
  have eR2 : ∀ z ∈ originComplement, -(InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) (k z)) ∘L equationNegationSymmetry =
      gaugeNegationSymmetry ∘L (-(InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) (k (-z)))) :=
    fun z hz => by
      ext v
      have a := congrArg (fun L : EquationSpace →L[ℝ] GaugeAlgebra => L v) (adjoint_comp_eq_comp_adjoint_neg isAdjointPair_gaugeNegationSymmetry_self isAdjointPair_equationNegationSymmetry k hkσ hz)
      have b := congrArg (fun L : GaugeAlgebra →L[ℝ] GaugeAlgebra => L (ContinuousLinearMap.adjoint (𝕜 := ℝ) (k (-z)) v))
        (h26 D.sqrtTwiceCoupling).2.2.1
      simp only [ContinuousLinearMap.comp_apply] at a b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, map_neg, a, b]
  obtain ⟨R2, rR2⟩ := oYM.2.2.1 0 _ tR2 eR2
  have NXa := (oXX.2.2.2.2.2.2.1 NX NX _ _ rNX rNX (isScaledDerivBounded_mono hL.1 (by norm_num)) (isScaledDerivBounded_mono hL.1 (by norm_num))
    fun z hz => (hL.2.2 z hz).2.2.1).inner_apply_eq_inner_adjoint
  have NYa := (oWW.2.2.2.2.2.2.1 NY NY _ _ rNY rNY (isScaledDerivBounded_mono hL.2.1 (by norm_num))
    (isScaledDerivBounded_mono hL.2.1 (by norm_num)) fun z hz => (hL.2.2 z hz).2.2.2.1).inner_apply_eq_inner_adjoint
  refine ⟨⟨qY, qM, jY, jM, Ts, Tf, Tp, NX, NY, NM, Sc, R2, k⟩, ⟨hsW, hgW, hsplit, hqY, hqM, hjY, hjM, hK, rTs,
    TTs, rTf, rTp, TfTp, rNX, rNY, rNM, rSc, NXa, NYa, hk0, hkDF, rR2, sX, sY, sM⟩, ?_, ?_, hk⟩
  · have h1 := (hco 1 (D.remainderPart s) (isScaledDerivBounded_apply_of_family hBk s))
    have e2 : (fun z => D.symmetricModelPart s z + (1 : ℝ) • D.fiberDirectionPart s z + D.remainderPart s z) = D.modelCoefficient s := funext fun z => by simp [CouplingPath.modelCoefficient]
    have e3 : (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z + (1 : ℝ) • D.fiberDirectionPart s z + D.remainderPart s z)) =
        fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.modelCoefficient s z) :=
      funext fun z => by simp [CouplingPath.modelCoefficient]
    rw [e2, e3] at h1
    exact ((((Fact.out : StandardScaleElliptic) FieldSpace fieldNegationSymmetry 𝒮.configScale sX DeformationTarget deformationNegationSymmetry sW hsW).2 _ symbol (D.modelCoefficient s) hK tB hcl h1.1).2.2 Ts
      (fun i => -symbolAdjoint i) _ rTs (isScaledDerivBounded_adjointZerothOrderTerm symbolAdjoint _ tBs) hcls h1.2 TTs).1
  · have hadj : ∀ u v, 𝒮.configScale.innerForm 0 (Tp u) v = sW.innerForm 0 u (Tf v) := fun u v => by
      rw [𝒮.configScale.inner_symm, ← TfTp, sW.inner_symm]
    exact ((((Fact.out : StandardScaleElliptic) DeformationTarget deformationNegationSymmetry sW hsW FieldSpace fieldNegationSymmetry 𝒮.configScale sX).2 Tp (fun i => -symbolAdjoint i) _ rTp
      (isScaledDerivBounded_adjointZerothOrderTerm symbolAdjoint _ tFs) hcls hcofs).2.2 Tf symbol (D.conjugatedZerothOrderPart s) rTf (hBfl s) hcl hcof hadj).1
end

end DeformationBlockOperators
end MonopoleEquations
