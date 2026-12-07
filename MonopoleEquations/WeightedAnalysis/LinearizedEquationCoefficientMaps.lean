import MonopoleEquations.WeightedAnalysis.FibreAlgebraBilinearCoefficientMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.EquationCoefficientMaps
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem isScaledDerivBounded_of_isScaledDerivBoundedFamily [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℝ)
    {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A A; exact (h p β ‹_›).1 t

theorem firstOrderOperator_comp {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] (R : W' →L[ℝ] W'')
    (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (f : ℂ → W) (z : ℂ) :
    firstOrderOperator (fun i => R ∘L γ i) (fun z => R ∘L B z) f z = R (firstOrderOperator γ B f z) := by
  simp [firstOrderOperator, map_sum]

variable [Fact FieldComponentProperties]
theorem deformationEquationProj_normalizedDeformationOperator (D : CouplingPath) (s : ℝ) (c u : ℂ → FieldSpace) (z : ℂ) :
    deformationEquationProj (D.normalizedDeformationOperator s c u z) = D.equationNormalization s z (linearizedEquations D.couplings (D.warpedMetricAt s) c (D.variation s u) z) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, h11, -⟩ := (Fact.out : FieldComponentProperties)
  unfold CouplingPath.normalizedDeformationOperator
  rw [map_add, ← ContinuousLinearMap.comp_apply deformationEquationProj deformationGaugeIncl, h11, ← ContinuousLinearMap.comp_apply deformationEquationProj deformationEquationIncl, h9]
  simp
theorem deformationGaugeProj_normalizedDeformationOperator (D : CouplingPath) (s : ℝ) (c u : ℂ → FieldSpace) (z : ℂ) :
    deformationGaugeProj (D.normalizedDeformationOperator s c u z) = D.gaugeNormalization s z (gaugeFixingCondition D.couplings (D.warpedMetricAt s) c (D.variation s u) z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -, h12, -⟩ := (Fact.out : FieldComponentProperties)
  unfold CouplingPath.normalizedDeformationOperator
  rw [map_add, ← ContinuousLinearMap.comp_apply deformationGaugeProj deformationGaugeIncl, h10, ← ContinuousLinearMap.comp_apply deformationGaugeProj deformationEquationIncl, h12]
  simp

variable (D : CouplingPath) (hD : D.IsAdmissible) [Fact ScaledDerivBoundedCalculus]
include hD

theorem exists_fieldEquations_section [Fact QuadraticTermForm] : ∃ f : ℝ → rapidEquivariantSubmodule equationNegationSymmetry, ∀ s, ∀ z ∈ originComplement, (f s).1 z = D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) := by
  obtain ⟨βQ, βE, -, -, hf, hQF⟩ := (Fact.out : QuadraticTermForm) D hD
  have : ∀ s, ∃ u : rapidEquivariantSubmodule equationNegationSymmetry, ∀ z ∈ originComplement, u.1 z = D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) := fun s =>
    exists_rapidEquivariantSubmodule_eqOn _ (fun p => isScaledDerivBounded_of_isScaledDerivBoundedFamily p (hf p) s) (fun z hz => (hQF s z hz).2.1)
  choose f hf using this
  exact ⟨f, hf⟩

theorem modelCoefficient_comp_fieldNegationSymmetry [Fact CoefficientsScaledBoundedEquivariant] (s : ℝ) : ∀ z ∈ originComplement, D.modelCoefficient s z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.modelCoefficient s (-z) := by
  intro z hz
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  obtain ⟨h1, h2, h3, -⟩ := h s z hz
  unfold CouplingPath.modelCoefficient
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add, h1, h2, h3]

theorem modelCoefficient_isScaledDerivBounded [Fact CoefficientsScaledBoundedEquivariant] (s : ℝ) : IsScaledDerivBounded 0 (D.modelCoefficient s) := by
  obtain ⟨-, -, -, h, -⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  exact isScaledDerivBounded_of_isScaledDerivBoundedFamily 0 h s

theorem comp_modelCoefficient_isScaledDerivBounded [Fact CoefficientsScaledBoundedEquivariant] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (R : DeformationTarget →L[ℝ] W)
    (s : ℝ) : IsScaledDerivBounded 0 fun z => R ∘L D.modelCoefficient s z :=
  ((Fact.out : ScaledDerivBoundedCalculus) (FieldSpace →L[ℝ] DeformationTarget) (FieldSpace →L[ℝ] W) ℝ).2.2.2.2.1
    (ContinuousLinearMap.compL ℝ FieldSpace DeformationTarget W R) 0 _ (modelCoefficient_isScaledDerivBounded D hD s)

variable [Fact StandardScaleOperatorBounds] [Fact NormalisedOperatorAtReference] [Fact CoefficientsScaledBoundedEquivariant] [Fact SymbolComplexStructureProperties]
theorem symbol_comp_fieldNegationSymmetry (i : Fin 2) : symbol i ∘L fieldNegationSymmetry = -deformationNegationSymmetry ∘L symbol i := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : SymbolComplexStructureProperties); exact (h i).1

theorem exists_linearizedEquations_linearMap (sX : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (hsX : IsStandardScale sX) (sY : InnerProductScale (rapidEquivariantSubmodule equationNegationSymmetry)) (hsY : IsStandardScale sY) :
    ∃ P : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry, ∀ s u, ∀ z ∈ originComplement,
      (P s u).1 z = D.equationNormalization s z (linearizedEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hσ, -⟩ := (Fact.out : FieldComponentProperties)
  have : ∀ s, ∃ P : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry, ∀ u, ∀ z ∈ originComplement,
      (P u).1 z = D.equationNormalization s z (linearizedEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z) := by
    intro s
    obtain ⟨P, hP⟩ := ((Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry sX hsX EquationSpace equationNegationSymmetry sY hsY).2.2.2.1 (fun i => deformationEquationProj ∘L symbol i)
      (fun z => deformationEquationProj ∘L D.modelCoefficient s z) (comp_modelCoefficient_isScaledDerivBounded D hD deformationEquationProj s)
      (fun i => by
        have hσ' := fun x => congrArg (fun L => L x) hσ
        ext v
        have h1 := congrArg (fun L => L v) (symbol_comp_fieldNegationSymmetry D hD i)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at h1 hσ' ⊢
        simp [h1, hσ'])
      (fun z hz => by
        rw [ContinuousLinearMap.comp_assoc, modelCoefficient_comp_fieldNegationSymmetry D hD s z hz, ← ContinuousLinearMap.comp_assoc, hσ,
          ContinuousLinearMap.comp_assoc])
    refine ⟨P, fun u z hz => ?_⟩
    rw [hP u z hz, firstOrderOperator_comp, ← map_smul, ← (Fact.out : NormalisedOperatorAtReference) D hD s u.1 z hz (rapidEquivariantSubmodule_differentiableAt u hz), deformationEquationProj_normalizedDeformationOperator]
  choose P hP using this
  exact ⟨P, hP⟩

theorem exists_gaugeFixingCondition_linearMap (sX : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (hsX : IsStandardScale sX) (sM : InnerProductScale (rapidEquivariantSubmodule gaugeNegationSymmetry)) (hsM : IsStandardScale sM) :
    ∃ P : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ s u, ∀ z ∈ originComplement,
      (P s u).1 z = D.gaugeNormalization s z (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hσ, -⟩ := (Fact.out : FieldComponentProperties)
  have : ∀ s, ∃ P : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ u, ∀ z ∈ originComplement,
      (P u).1 z = D.gaugeNormalization s z (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z) := by
    intro s
    obtain ⟨P, hP⟩ := ((Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry sX hsX GaugeAlgebra gaugeNegationSymmetry sM hsM).2.2.2.1 (fun i => deformationGaugeProj ∘L symbol i)
      (fun z => deformationGaugeProj ∘L D.modelCoefficient s z) (comp_modelCoefficient_isScaledDerivBounded D hD deformationGaugeProj s)
      (fun i => by
        have hσ' := fun x => congrArg (fun L => L x) hσ
        ext v
        have h1 := congrArg (fun L => L v) (symbol_comp_fieldNegationSymmetry D hD i)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at h1 hσ' ⊢
        simp [h1, hσ'])
      (fun z hz => by
        rw [ContinuousLinearMap.comp_assoc, modelCoefficient_comp_fieldNegationSymmetry D hD s z hz, ← ContinuousLinearMap.comp_assoc, hσ,
          ContinuousLinearMap.comp_assoc])
    refine ⟨P, fun u z hz => ?_⟩
    rw [hP u z hz, firstOrderOperator_comp, ← map_smul, ← (Fact.out : NormalisedOperatorAtReference) D hD s u.1 z hz (rapidEquivariantSubmodule_differentiableAt u hz), deformationGaugeProj_normalizedDeformationOperator]
  choose P hP using this
  exact ⟨P, hP⟩

theorem exists_equationQuadraticPart_bilinearMap [Fact StandardScaleBilinearBounds] [Fact QuadraticTermForm] (sX : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (hsX : IsStandardScale sX) (sY : InnerProductScale (rapidEquivariantSubmodule equationNegationSymmetry))
    (hsY : IsStandardScale sY) : ∃ Q : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry, ∀ s u v, ∀ z ∈ originComplement,
      (Q s u v).1 z = D.equationNormalization s z (bifundamentalDoubletFirstRep.equationQuadraticPart D.couplings (D.variation s u.1 z) (D.variation s v.1 z)) := by
  obtain ⟨βQ, βE, hQ, hE, -, hQF⟩ := (Fact.out : QuadraticTermForm) D hD
  have : ∀ s, ∃ Q : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry, ∀ u v, ∀ z ∈ originComplement,
      (Q u v).1 z = D.equationNormalization s z (bifundamentalDoubletFirstRep.equationQuadraticPart D.couplings (D.variation s u.1 z) (D.variation s v.1 z)) := by
    intro s
    obtain ⟨Q, hQ'⟩ := ((Fact.out : StandardScaleBilinearBounds) FieldSpace fieldNegationSymmetry sX hsX FieldSpace fieldNegationSymmetry sX hsX EquationSpace equationNegationSymmetry sY hsY (βQ s)).1 0
      (isScaledDerivBounded_of_isScaledDerivBoundedFamily 0 hQ s) (fun z hz u v => ((hQF s z hz).1 u v).2.2.1)
    exact ⟨Q, fun u v z hz => by rw [hQ' u v z hz, ((hQF s z hz).1 _ _).1]; rfl⟩
  choose Q hQ using this
  exact ⟨Q, hQ⟩

theorem exists_gaugeFixingQuadratic_bilinearMap [Fact StandardScaleBilinearBounds] [Fact QuadraticTermForm] (sX : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (hsX : IsStandardScale sX) (sM : InnerProductScale (rapidEquivariantSubmodule gaugeNegationSymmetry))
    (hsM : IsStandardScale sM) : ∃ E : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ s u v, ∀ z ∈ originComplement,
      (E s u v).1 z = D.gaugeNormalization s z (D.gaugeFixingQuadratic (D.variation s u.1 z) (D.variation s v.1 z)) := by
  obtain ⟨βQ, βE, hQ, hE, -, hQF⟩ := (Fact.out : QuadraticTermForm) D hD
  have : ∀ s, ∃ Q : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ u v, ∀ z ∈ originComplement,
      (Q u v).1 z = D.gaugeNormalization s z (D.gaugeFixingQuadratic (D.variation s u.1 z) (D.variation s v.1 z)) := by
    intro s
    obtain ⟨Q, hQ'⟩ := ((Fact.out : StandardScaleBilinearBounds) FieldSpace fieldNegationSymmetry sX hsX FieldSpace fieldNegationSymmetry sX hsX GaugeAlgebra gaugeNegationSymmetry sM hsM (βE s)).1 0
      (isScaledDerivBounded_of_isScaledDerivBoundedFamily 0 hE s) (fun z hz u v => ((hQF s z hz).1 u v).2.2.2)
    exact ⟨Q, fun u v z hz => by rw [hQ' u v z hz, ((hQF s z hz).1 _ _).2.1]; rfl⟩
  choose Q hQ using this
  exact ⟨Q, hQ⟩

end MonopoleEquations.EquationCoefficientMaps
