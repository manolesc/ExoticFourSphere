import MonopoleEquations.WeightedAnalysis.FibreAlgebraSectionComponents
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.AlgebraScaleTameBounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath InnerProductScale

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}
  {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} {s'' : InnerProductScale (rapidEquivariantSubmodule σ'')}

theorem isAdmissible_of_isStandardScale [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] (hs : IsStandardScale s) : s.IsAdmissible :=
  ⟨((Fact.out : StandardScaleCompactInjective) W σ s hs).1, ((Fact.out : StandardScaleCompactInjective) W σ s hs).2, (Fact.out : StandardScaleComplete) W σ s hs⟩

theorem isOrderZero_of_representsMultiplication [Fact StandardScaleOperatorBounds] (hs : IsStandardScale s) (hs' : IsStandardScale s') {K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'}
    {B : ℂ → W →L[ℝ] W'} (hK : WeightedPuncturedPlane.RepresentsMultiplication K B) (hB : IsScaledDerivBounded 0 B) : s.IsBoundedOfDegreeZero s' K := fun k => by
  have := ((Fact.out : StandardScaleOperatorBounds) W σ s hs W' σ' s' hs').2.2.2.2.1 K B 0 hK (by simpa using hB) k
  simpa using this

theorem isTameBilinear_of_representsBilinearMultiplication [Fact StandardScaleBilinearBounds] (hs : IsStandardScale s) (hs' : IsStandardScale s') (hs'' : IsStandardScale s'')
    {Q : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ''} {β : ℂ → W →L[ℝ] W' →L[ℝ] W''} (hQ : WeightedPuncturedPlane.RepresentsBilinearMultiplication Q β)
    (hβ : IsScaledDerivBounded 7 β) : s.IsTameBilinear s' s'' Q :=
  ((Fact.out : StandardScaleBilinearBounds) W σ s hs W' σ' s' hs' W'' σ'' s'' hs'' β).2 Q hQ hβ
end

section
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem isScaledDerivBounded_const [Fact ScaledDerivBoundedCalculus] (c : E) : IsScaledDerivBounded 0 (fun _ : ℂ => c) := ((Fact.out : ScaledDerivBoundedCalculus) E E E).1 c

theorem isScaledDerivBounded_clm_comp [Fact ScaledDerivBoundedCalculus] (L : E →L[ℝ] E') {f : ℂ → E} (hf : IsScaledDerivBounded 0 f) : IsScaledDerivBounded 0 fun z => L (f z) :=
  ((Fact.out : ScaledDerivBoundedCalculus) E E' E').2.2.2.2.1 L 0 f hf

theorem isScaledDerivBounded_connectionWeight_smul [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] (c : E) : IsScaledDerivBounded 7 fun z => connectionWeight z • c := by
  have h1 := ((Fact.out : ScaledDerivBoundedCalculus) ℝ E E).2.2.2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ) 0 0 connectionWeight (fun _ => c)
    (Fact.out : WeightProperties).2.2.2.1 (isScaledDerivBounded_const c)
  have h2 := ((Fact.out : ScaledDerivBoundedCalculus) E E E).2.1 (0 + 0) 7 _ (by norm_num) h1
  simpa using h2
end

section
variable [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds]
  [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties]
  {D : CouplingPath} {𝒮 : D.GaugeSliceSystem}

theorem algebraScale_isAdmissible (h : D.IsConcreteRealization 𝒮) : 𝒮.algebraScale.IsAdmissible := by
  obtain ⟨s, hs, hσ⟩ := h.exists_algebraScale_eq_prod
  rw [hσ]; exact isAdmissible_prod isAdmissible_ofInnerProductSpace (isAdmissible_of_isStandardScale hs)

theorem infinitesimalScale_isAdmissible (h : D.IsConcreteRealization 𝒮) : 𝒮.infinitesimalScale.IsAdmissible := by
  rw [h.gaugeScale_eq_prod]; exact isAdmissible_prod isAdmissible_ofInnerProductSpace (isAdmissible_of_isStandardScale h.sliceScale_isStandard)

theorem isTameBilinear_mul (hD : D.IsAdmissible) (h : D.IsConcreteRealization 𝒮) : 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul := by
  obtain ⟨s, hs, hσ⟩ := h.exists_algebraScale_eq_prod
  have tA : ∀ g : D.FibreAlgebraSectionSpace, IsScaledDerivBounded 0 (fibreAlgebraFunction g) := fun g => (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).1
  rw [hσ]
  apply isTameBilinear_prod_cod
  · apply isTameBilinear_prod_prod
    · exact isTameBilinear_ofInnerProductSpace_ofInnerProductSpace _ _
    · have e : ((𝒮.mul.compr₂ (LinearMap.fst ℝ _ _)).compl₁₂ (LinearMap.inl ℝ _ _) (LinearMap.inr ℝ _ _)) = 0 :=
        LinearMap.ext fun x => LinearMap.ext fun u => mul_limit_section_fst h x u
      rw [e]; exact isTameBilinear_zero _ _ _
    · have e : ((𝒮.mul.compr₂ (LinearMap.fst ℝ _ _)).compl₁₂ (LinearMap.inr ℝ _ _) (LinearMap.inl ℝ _ _)) = 0 :=
        LinearMap.ext fun u => LinearMap.ext fun x => mul_section_limit_fst h x u
      rw [e]; exact isTameBilinear_zero _ _ _
    · have e : ((𝒮.mul.compr₂ (LinearMap.fst ℝ _ _)).compl₁₂ (LinearMap.inr ℝ _ _) (LinearMap.inr ℝ _ _)) = 0 :=
        LinearMap.ext fun u => LinearMap.ext fun v => mul_section_section_fst h u v
      rw [e]; exact isTameBilinear_zero _ _ _
  · apply isTameBilinear_prod_prod
    · exact isTameBilinear_ofInnerProductSpace_ofInnerProductSpace _ _
    · exact isTameBilinear_ofInnerProductSpace_left _ fun x => isOrderZero_of_representsMultiplication hs hs (B := fun z => mulCLM (fibreAlgebraFunction ((x, 0) : D.FibreAlgebraSectionSpace) z))
        (fun u z hz => mul_limit_section_apply h x u hz) (isScaledDerivBounded_clm_comp mulCLM (tA _))
    · exact isTameBilinear_ofInnerProductSpace_right _ fun x => isOrderZero_of_representsMultiplication hs hs (B := fun z => mulCLM.flip (fibreAlgebraFunction ((x, 0) : D.FibreAlgebraSectionSpace) z))
        (fun u z hz => mul_section_limit_apply h x u hz) (isScaledDerivBounded_clm_comp mulCLM.flip (tA _))
    · exact isTameBilinear_of_representsBilinearMultiplication hs hs hs (β := fun z => connectionWeight z • mulCLM) (fun u v z hz => mul_section_section_apply h u v hz) (isScaledDerivBounded_connectionWeight_smul mulCLM)

theorem isTameBilinear_infinitesimalGaugeAction (hD : D.IsAdmissible) (h : D.IsConcreteRealization 𝒮) : 𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeAction := by
  obtain ⟨s, hs, hσ⟩ := h.exists_algebraScale_eq_prod
  have tA : ∀ g : D.FibreAlgebraSectionSpace, IsScaledDerivBounded 0 (fibreAlgebraFunction g) := fun g => (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).1
  have tL : ∀ ξ : D.GaugeAlgebraSectionSpace, IsScaledDerivBounded 0 (gaugeAlgebraFunction ξ) := fun ξ => (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.2.1 ξ).1
  rw [hσ, h.gaugeScale_eq_prod]
  apply isTameBilinear_prod_cod
  · apply isTameBilinear_prod_prod
    · exact isTameBilinear_ofInnerProductSpace_ofInnerProductSpace _ _
    · have e : ((𝒮.infinitesimalGaugeAction.compr₂ (LinearMap.fst ℝ _ _)).compl₁₂ (LinearMap.inl ℝ _ _) (LinearMap.inr ℝ _ _)) = 0 :=
        LinearMap.ext fun x => LinearMap.ext fun v => infinitesimalGaugeAction_limit_section_fst h x v
      rw [e]; exact isTameBilinear_zero _ _ _
    · have e : ((𝒮.infinitesimalGaugeAction.compr₂ (LinearMap.fst ℝ _ _)).compl₁₂ (LinearMap.inr ℝ _ _) (LinearMap.inl ℝ _ _)) = 0 :=
        LinearMap.ext fun u => LinearMap.ext fun ζ => infinitesimalGaugeAction_section_limit_fst h u ζ
      rw [e]; exact isTameBilinear_zero _ _ _
    · have e : ((𝒮.infinitesimalGaugeAction.compr₂ (LinearMap.fst ℝ _ _)).compl₁₂ (LinearMap.inr ℝ _ _) (LinearMap.inr ℝ _ _)) = 0 :=
        LinearMap.ext fun u => LinearMap.ext fun v => infinitesimalGaugeAction_section_section_fst h u v
      rw [e]; exact isTameBilinear_zero _ _ _
  · apply isTameBilinear_prod_prod
    · exact isTameBilinear_ofInnerProductSpace_ofInnerProductSpace _ _
    · exact isTameBilinear_ofInnerProductSpace_left _ fun x => isOrderZero_of_representsMultiplication h.sliceScale_isStandard h.sliceScale_isStandard (B := fun z => adjointPartCLM (fibreAlgebraFunction ((x, 0) : D.FibreAlgebraSectionSpace) z))
        (fun v z hz => infinitesimalGaugeAction_limit_section_apply h x v hz) (isScaledDerivBounded_clm_comp adjointPartCLM (tA _))
    · exact isTameBilinear_ofInnerProductSpace_right _ fun ζ => isOrderZero_of_representsMultiplication hs h.sliceScale_isStandard (B := fun z => adjointPartCLM.flip (gaugeAlgebraFunction ((ζ, 0) : D.GaugeAlgebraSectionSpace) z))
        (fun u z hz => infinitesimalGaugeAction_section_limit_apply h u ζ hz) (isScaledDerivBounded_clm_comp adjointPartCLM.flip (tL _))
    · exact isTameBilinear_of_representsBilinearMultiplication hs h.sliceScale_isStandard h.sliceScale_isStandard (β := fun z => connectionWeight z • adjointPartCLM) (fun u v z hz => infinitesimalGaugeAction_section_section_apply h u v hz) (isScaledDerivBounded_connectionWeight_smul adjointPartCLM)

theorem isBoundedLinear_star (h : D.IsConcreteRealization 𝒮) (k : ℕ) : 𝒮.algebraScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.star := by
  obtain ⟨s, hs, hσ⟩ := h.exists_algebraScale_eq_prod
  rw [hσ]
  apply isBoundedLinear_prod_prod
  · exact isBoundedLinear_ofInnerProductSpace _ _ _ _
  · exact isBoundedLinear_ofInnerProductSpace _ _ _ _
  · have e : LinearMap.fst ℝ _ _ ∘ₗ 𝒮.star ∘ₗ LinearMap.inr ℝ _ _ = 0 := LinearMap.ext fun u => star_section_fst h u
    rw [e]; exact isBoundedLinear_zero _ _ _ _
  · exact isOrderZero_of_representsMultiplication hs hs (B := fun _ => starCLM) (fun u z hz => star_section_apply h u hz) (isScaledDerivBounded_const _) k

theorem isBoundedLinear_ofInfinitesimalGauge (h : D.IsConcreteRealization 𝒮) (k : ℕ) : 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.ofInfinitesimalGauge := by
  obtain ⟨s, hs, hσ⟩ := h.exists_algebraScale_eq_prod
  rw [hσ, h.gaugeScale_eq_prod]
  apply isBoundedLinear_prod_prod
  · exact isBoundedLinear_ofInnerProductSpace _ _ _ _
  · exact isBoundedLinear_ofInnerProductSpace _ _ _ _
  · have e : LinearMap.fst ℝ _ _ ∘ₗ 𝒮.ofInfinitesimalGauge ∘ₗ LinearMap.inr ℝ _ _ = 0 := LinearMap.ext fun v => ofInfinitesimalGauge_section_fst h v
    rw [e]; exact isBoundedLinear_zero _ _ _ _
  · exact isOrderZero_of_representsMultiplication h.sliceScale_isStandard hs (B := fun _ => infinitesimalToFibreAlgebraCLM) (fun v z hz => ofInfinitesimalGauge_section_apply h v hz) (isScaledDerivBounded_const _) k

theorem isBoundedLinear_toInfinitesimalGauge (h : D.IsConcreteRealization 𝒮) (k : ℕ) : 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.toInfinitesimalGauge := by
  obtain ⟨s, hs, hσ⟩ := h.exists_algebraScale_eq_prod
  rw [hσ, h.gaugeScale_eq_prod]
  apply isBoundedLinear_prod_prod
  · exact isBoundedLinear_ofInnerProductSpace _ _ _ _
  · exact isBoundedLinear_ofInnerProductSpace _ _ _ _
  · have e : LinearMap.fst ℝ _ _ ∘ₗ 𝒮.toInfinitesimalGauge ∘ₗ LinearMap.inr ℝ _ _ = 0 := LinearMap.ext fun u => toInfinitesimalGauge_section_fst h u
    rw [e]; exact isBoundedLinear_zero _ _ _ _
  · exact isOrderZero_of_representsMultiplication hs h.sliceScale_isStandard (B := fun _ => InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L gaugePartCLM) (fun u z hz => toInfinitesimalGauge_section_apply h u hz) (isScaledDerivBounded_const _) k
end
end MonopoleEquations.AlgebraScaleTameBounds

namespace MonopoleEquations
theorem algebraOperationsBounded_of_laws [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds]
    [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] : AlgebraOperationsBounded := by
  intro D hD 𝒮 h
  exact ⟨AlgebraScaleTameBounds.algebraScale_isAdmissible h, AlgebraScaleTameBounds.infinitesimalScale_isAdmissible h, AlgebraScaleTameBounds.isTameBilinear_mul hD h, AlgebraScaleTameBounds.isTameBilinear_infinitesimalGaugeAction hD h,
    fun k => AlgebraScaleTameBounds.isBoundedLinear_star h k, fun k => AlgebraScaleTameBounds.isBoundedLinear_ofInfinitesimalGauge h k, fun k => AlgebraScaleTameBounds.isBoundedLinear_toInfinitesimalGauge h k⟩

instance instFactBilinearTermsBounded
    [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds]
    [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] : Fact AlgebraOperationsBounded :=
  ⟨algebraOperationsBounded_of_laws⟩
end MonopoleEquations
