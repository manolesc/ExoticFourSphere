import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace SmoothOperatorPaths
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem differentiableAt_of_mem_puncturedPlane {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ u.1 z :=
  (((show IsRapidlyDecaying u.1 from u.2.1) 0).contDiffOn.differentiableOn (by simp)).differentiableAt
    (isOpen_puncturedPlane.mem_nhds hz)

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
theorem isScaledDerivBounded_of_isScaledDerivBoundedFamily [Fact ScaledDerivBoundedCalculus] {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).1 t
theorem isScaledDerivBoundedFamily_mono [Fact ScaledDerivBoundedCalculus] {p q : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (hq : p ≤ q) : IsScaledDerivBoundedFamily q β :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.1 q hq
theorem isScaledDerivBoundedFamily_map [Fact ScaledDerivBoundedCalculus] {p : ℝ} {β : ℝ → ℂ → A} (L : A →L[ℝ] A') (h : IsScaledDerivBoundedFamily p β) :
    IsScaledDerivBoundedFamily p fun t z => L (β t z) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A' A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.2.2.1 L
theorem isScaledDerivBoundedFamily_congr [Fact ScaledDerivBoundedCalculus] {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (β' : ℝ → ℂ → A)
    (he : ∀ t, Set.EqOn (β t) (β' t) originComplement) : IsScaledDerivBoundedFamily p β' :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.2.2.1 p β h).2.2.2.2.2.1 β' he
end

theorem isSmoothBilinearPath_quadraticTerm [Fact ScaledDerivBoundedCalculus] [Fact QuadraticTermForm] [Fact StandardScaleBilinearBounds] [Fact StandardScaleSmoothBilinearPaths] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem)
    (h𝒮 : D.IsConcreteRealization 𝒮) : 𝒮.configScale.IsSmoothBilinearPath 𝒮.configScale 𝒮.equationScale 𝒮.equationQuadratic := by
  obtain ⟨βQ, βE, hQt, hEt, hft, hQE⟩ := (Fact.out : QuadraticTermForm) D hD
  have hrep : ∀ t, RepresentsBilinearMultiplication (𝒮.equationQuadratic t) (βQ t) := fun t u v z hz => by
    rw [h𝒮.equationQuadratic_apply t u v z hz, ((hQE t z hz).1 (u.1 z) (v.1 z)).1]; rfl
  have h7 : IsScaledDerivBoundedFamily 7 βQ := isScaledDerivBoundedFamily_mono hQt (by norm_num)
  refine ⟨fun t => ?_, ?_⟩
  · exact ((Fact.out : StandardScaleBilinearBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard (βQ t)).2 (𝒮.equationQuadratic t)
      (hrep t) (isScaledDerivBounded_of_isScaledDerivBoundedFamily h7 t)
  · exact ((Fact.out : StandardScaleSmoothBilinearPaths) EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard).2 FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard 𝒮.equationQuadratic βQ h7 hrep

theorem isSmoothBilinearPath_sliceBilinearTerm [Fact ScaledDerivBoundedCalculus] [Fact QuadraticTermForm] [Fact StandardScaleBilinearBounds] [Fact StandardScaleSmoothBilinearPaths] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem)
    (h𝒮 : D.IsConcreteRealization 𝒮) : 𝒮.configScale.IsSmoothBilinearPath 𝒮.configScale 𝒮.sliceScale 𝒮.gaugeFixingQuadratic := by
  obtain ⟨βQ, βE, hQt, hEt, hft, hQE⟩ := (Fact.out : QuadraticTermForm) D hD
  have hrep : ∀ t, RepresentsBilinearMultiplication (𝒮.gaugeFixingQuadratic t) (βE t) := fun t u v z hz => by
    rw [h𝒮.gaugeFixingQuadratic_apply t u v z hz, ((hQE t z hz).1 (u.1 z) (v.1 z)).2.1]; rfl
  have h7 : IsScaledDerivBoundedFamily 7 βE := isScaledDerivBoundedFamily_mono hEt (by norm_num)
  refine ⟨fun t => ?_, ?_⟩
  · exact ((Fact.out : StandardScaleBilinearBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale h𝒮.sliceScale_isStandard (βE t)).2 (𝒮.gaugeFixingQuadratic t)
      (hrep t) (isScaledDerivBounded_of_isScaledDerivBoundedFamily h7 t)
  · exact ((Fact.out : StandardScaleSmoothBilinearPaths) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale h𝒮.sliceScale_isStandard).2 FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard 𝒮.gaugeFixingQuadratic βE h7 hrep

theorem contDiff_coord_inhomogeneousTerm [Fact ScaledDerivBoundedCalculus] [Fact QuadraticTermForm] [Fact StandardScaleSmoothBilinearPaths] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem)
    (h𝒮 : D.IsConcreteRealization 𝒮) : ∀ k, ContDiff ℝ ∞ fun t => 𝒮.equationScale.toCompletedLevel k (𝒮.equationConst t) := by
  obtain ⟨βQ, βE, -, -, hft, -⟩ := (Fact.out : QuadraticTermForm) D hD
  exact ((Fact.out : StandardScaleSmoothBilinearPaths) EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard).1 𝒮.equationConst fun p =>
    isScaledDerivBoundedFamily_congr (hft p) _ fun t z hz => (h𝒮.equation_apply t z hz).symm

theorem isSmoothFirstOrderPath_equationOperator [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact NormalisedOperatorAtReference] [Fact FieldComponentProperties] [Fact StandardScaleSmoothOperatorPaths] (D : CouplingPath) (hD : D.IsAdmissible)
    (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.equationScale 𝒮.equationLinear := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10, h11, h12, -⟩ := (Fact.out : FieldComponentProperties)
  have hYY : ∀ y, deformationEquationProj (deformationEquationIncl y) = y := fun y => by simpa using congrArg (fun L : EquationSpace →L[ℝ] EquationSpace => L y) h9
  have hYM : ∀ y, deformationEquationProj (deformationGaugeIncl y) = 0 := fun y => by simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] EquationSpace => L y) h11
  have hrep : ∀ t, WeightedPuncturedPlane.RepresentsFirstOrderOperator (𝒮.equationLinear t) (fun i => deformationEquationProj ∘L symbol i) (fun z => deformationEquationProj ∘L D.modelCoefficient t z) := by
    intro t u z hz
    have hT := (Fact.out : NormalisedOperatorAtReference) D hD t u.1 z hz (differentiableAt_of_mem_puncturedPlane u hz)
    have h1 : deformationEquationProj (D.normalizedDeformationOperator t (D.referenceConfigurationAt t) u.1 z) = (𝒮.equationLinear t u).1 z := by
      rw [h𝒮.equationLinear_apply t u z hz]; simp only [CouplingPath.normalizedDeformationOperator, map_add, hYY, hYM, zero_add]
    rw [← h1, hT]
    simp [firstOrderOperator, map_add, map_smul]
  have hB : IsScaledDerivBoundedFamily 0 (fun t z => deformationEquationProj ∘L D.modelCoefficient t z) :=
    isScaledDerivBoundedFamily_map (ContinuousLinearMap.compL ℝ FieldSpace DeformationTarget EquationSpace deformationEquationProj) ((Fact.out : CoefficientsScaledBoundedEquivariant) D hD).2.2.2.1
  exact ((Fact.out : StandardScaleSmoothOperatorPaths) FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard 𝒮.equationLinear _).2 _ hB hrep

theorem isSmoothFirstOrderPath_sliceOperator [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact NormalisedOperatorAtReference] [Fact FieldComponentProperties] [Fact StandardScaleSmoothOperatorPaths] (D : CouplingPath) (hD : D.IsAdmissible)
    (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.sliceScale 𝒮.gaugeFixingLinear := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10, h11, h12, -⟩ := (Fact.out : FieldComponentProperties)
  have hMM : ∀ y, deformationGaugeProj (deformationGaugeIncl y) = y := fun y => by simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] GaugeAlgebra => L y) h10
  have hMY : ∀ y, deformationGaugeProj (deformationEquationIncl y) = 0 := fun y => by simpa using congrArg (fun L : EquationSpace →L[ℝ] GaugeAlgebra => L y) h12
  have hrep : ∀ t, WeightedPuncturedPlane.RepresentsFirstOrderOperator (𝒮.gaugeFixingLinear t) (fun i => deformationGaugeProj ∘L symbol i) (fun z => deformationGaugeProj ∘L D.modelCoefficient t z) := by
    intro t u z hz
    have hT := (Fact.out : NormalisedOperatorAtReference) D hD t u.1 z hz (differentiableAt_of_mem_puncturedPlane u hz)
    have h1 : deformationGaugeProj (D.normalizedDeformationOperator t (D.referenceConfigurationAt t) u.1 z) = (𝒮.gaugeFixingLinear t u).1 z := by
      rw [h𝒮.gaugeFixingLinear_apply t u z hz]; simp only [CouplingPath.normalizedDeformationOperator, map_add, hMM, hMY, add_zero]
    rw [← h1, hT]
    simp [firstOrderOperator, map_add, map_smul]
  have hB : IsScaledDerivBoundedFamily 0 (fun t z => deformationGaugeProj ∘L D.modelCoefficient t z) :=
    isScaledDerivBoundedFamily_map (ContinuousLinearMap.compL ℝ FieldSpace DeformationTarget GaugeAlgebra deformationGaugeProj) ((Fact.out : CoefficientsScaledBoundedEquivariant) D hD).2.2.2.1
  exact ((Fact.out : StandardScaleSmoothOperatorPaths) FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale h𝒮.sliceScale_isStandard 𝒮.gaugeFixingLinear _).2 _ hB hrep

end SmoothOperatorPaths

namespace SmoothOperatorPaths
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem orthogonalSum_eq_fst_smul_add_snd {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (a : OrthogonalSum ℝ Z) :
    a = a.fst • WithLp.toLp 2 ((1 : ℝ), (0 : Z)) + WithLp.toLp 2 ((0 : ℝ), a.snd) := by
  rcases a with ⟨c, w⟩
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_ <;> simp [WithLp.fst, WithLp.snd]

theorem isSmoothFirstOrderPath_covariantDeriv [Fact ScaledDerivBoundedCalculus] [Fact CovariantDerivExplicitForm] [Fact StandardScaleOperatorBounds] [Fact StandardScaleSmoothOperatorPaths] [Fact StandardScaleSmoothBilinearPaths] [Fact ProdScaleLaws]
    [Fact InnerProductSpaceScaleLaws] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) : 𝒮.algebraScale.IsSmoothFirstOrderPath 𝒮.formScale 𝒮.covariantDeriv := by
  obtain ⟨sA, hsA, hσA⟩ := h𝒮.exists_algebraScale_eq_prod
  obtain ⟨γ, γs, B, hB, -, -, -, -, -, -, hdiff, -, hone, hpar⟩ := (Fact.out : CovariantDerivExplicitForm) D hD
  have hext := ((Fact.out : StandardScaleOperatorBounds) FibreTensorSpace fibreTensorNegationSymmetry 𝒮.formScale h𝒮.formScale_isStandard FibreTensorSpace fibreTensorNegationSymmetry 𝒮.formScale h𝒮.formScale_isStandard).1
  rw [hσA]
  refine (((Fact.out : ProdScaleLaws) (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)) (rapidEquivariantSubmodule fibreNegationSymmetry) sA).2.2.2.2
    (rapidEquivariantSubmodule fibreTensorNegationSymmetry) 𝒮.formScale 0 0).2.2.1 𝒮.covariantDeriv ?_ ?_
  · refine (((Fact.out : InnerProductSpaceScaleLaws) (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).2.2 (rapidEquivariantSubmodule fibreTensorNegationSymmetry) 𝒮.formScale).2.1
      (fun t => 𝒮.covariantDeriv t ∘ₗ LinearMap.inl ℝ _ _) ?_ |>.2
    intro a k
    set e1 : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace := WithLp.toLp 2 ((1 : ℝ), (0 : D.fibreAlgebraLimitSubspace))
    set a' : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace := WithLp.toLp 2 ((0 : ℝ), a.snd)
    have h0 : ∀ t, 𝒮.covariantDeriv t (e1, 0) = 0 := by
      intro t
      refine hext _ _ fun z hz => ?_
      rw [h𝒮.covariantDerivative_apply t _ z hz]
      have hf : fibreAlgebraFunction ((e1, 0) : D.FibreAlgebraSectionSpace) = fun _ => fibreOne := by
        funext x; simp [fibreAlgebraFunction, scalarPart, limitValue, e1, CouplingPath.fibreAlgebraAngularTransport]
      have hc : scalarPart ((e1, 0) : D.FibreAlgebraSectionSpace) = 1 := by simp [scalarPart, e1]
      rw [hf, hc, hone t z hz]; rfl
    have hsplit : ∀ t, 𝒮.covariantDeriv t (a, 0) = 𝒮.covariantDeriv t (a', 0) := by
      intro t
      have : ((a, 0) : D.FibreAlgebraSectionSpace) = a.fst • ((e1, 0) : D.FibreAlgebraSectionSpace) + (a', 0) := by
        conv_lhs => rw [orthogonalSum_eq_fst_smul_add_snd a]
        simp [e1, a']
      rw [this, map_add, map_smul, h0, smul_zero, zero_add]
    have hfa : fibreAlgebraFunction ((a', 0) : D.FibreAlgebraSectionSpace) = fun x => diskCutoff x • D.fibreAlgebraAngularTransport (a.snd : ModelFibreAlgebra) x := by
      funext x; simp [fibreAlgebraFunction, scalarPart, limitValue, a']
    have hca : scalarPart ((a', 0) : D.FibreAlgebraSectionSpace) = 0 := by simp [scalarPart, a']
    have hT : ∀ p, IsScaledDerivBoundedFamily p fun t => (𝒮.covariantDeriv t (a', 0)).1 := fun p =>
      isScaledDerivBoundedFamily_congr ((hpar (a.snd : ModelFibreAlgebra) a.snd.2).1 p) _ fun t z hz => by
        rw [h𝒮.covariantDerivative_apply t _ z hz, hfa, hca]
    have := ((Fact.out : StandardScaleSmoothBilinearPaths) FibreTensorSpace fibreTensorNegationSymmetry 𝒮.formScale h𝒮.formScale_isStandard).1 (fun t => 𝒮.covariantDeriv t (a', 0)) hT k
    simpa [hsplit] using this
  · refine ((Fact.out : StandardScaleSmoothOperatorPaths) ModelFibreAlgebra fibreNegationSymmetry sA hsA FibreTensorSpace fibreTensorNegationSymmetry 𝒮.formScale h𝒮.formScale_isStandard
      (fun t => 𝒮.covariantDeriv t ∘ₗ LinearMap.inr ℝ _ _) B).2 γ hB ?_
    intro t u z hz
    simp only [LinearMap.comp_apply, LinearMap.inr_apply]
    rw [h𝒮.covariantDerivative_apply t _ z hz]
    have hf : fibreAlgebraFunction ((0, u) : D.FibreAlgebraSectionSpace) = fun x => connectionWeight x • u.1 x := by
      funext x; simp [fibreAlgebraFunction, scalarPart, limitValue, CouplingPath.fibreAlgebraAngularTransport]
    have hc : scalarPart ((0, u) : D.FibreAlgebraSectionSpace) = 0 := by simp [scalarPart]
    rw [hf, hc]
    exact (hdiff t u.1 z hz (differentiableAt_of_mem_puncturedPlane u hz)).2

end SmoothOperatorPaths
open SmoothOperatorPaths WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem concreteRealization_isSmoothPath [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact NormalisedOperatorAtReference] [Fact CovariantDerivExplicitForm] [Fact QuadraticTermForm] [Fact FieldComponentProperties]
    [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact StandardScaleSmoothOperatorPaths] [Fact StandardScaleSmoothBilinearPaths] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] : OperatorsSmoothInParameter :=
  fun D hD 𝒮 h𝒮 => ⟨isSmoothBilinearPath_quadraticTerm D hD 𝒮 h𝒮, isSmoothBilinearPath_sliceBilinearTerm D hD 𝒮 h𝒮, isSmoothFirstOrderPath_covariantDeriv D hD 𝒮 h𝒮, isSmoothFirstOrderPath_equationOperator D hD 𝒮 h𝒮,
    isSmoothFirstOrderPath_sliceOperator D hD 𝒮 h𝒮, contDiff_coord_inhomogeneousTerm D hD 𝒮 h𝒮⟩

instance instFactOperatorsSmoothInParameter
    [Fact ScaledDerivBoundedCalculus] [Fact CoefficientsScaledBoundedEquivariant] [Fact NormalisedOperatorAtReference] [Fact CovariantDerivExplicitForm] [Fact QuadraticTermForm] [Fact FieldComponentProperties]
    [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact StandardScaleSmoothOperatorPaths] [Fact StandardScaleSmoothBilinearPaths] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] :
    Fact OperatorsSmoothInParameter := ⟨concreteRealization_isSmoothPath⟩

end MonopoleEquations
