import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupExponentialClosure
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

open AtlasGaugeGroupExponential in
theorem globalExponentialProperties_hold [Fact PointEvaluationProperties] [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal]
    [Fact BilinearMapsBounded] [Fact HasGaugeActionLaws] : GaugeExponentialChart := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG m hm
  have hE : ContinuousExtensionProperties := Fact.out
  obtain ⟨-, -, hAd, hA, -, hform⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨⟨L, hL⟩, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, ⟨Lj, hLj⟩, -, -, htup, hmk, -, hst⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨-, -, -, -, hcpt, hexp, ⟨ε0, hε0, hlog⟩, -⟩ := (Fact.out : FibreAlgebraGaugeGroupProperties) r s V P hP L hL
  obtain ⟨hev, -, ⟨C, hC⟩, hinj, -⟩ :=
    (Fact.out : PointEvaluationProperties) X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA 𝒮.algebraScale hG.algebraScale_isEquivalent m (by omega)
  have hMk := ((Fact.out : LocalOperatorsExist) X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (FibreAlgebra r s V) B.fibreAlgebraCocycle hA).2.1
  have hGB := (Fact.out : BilinearMapsBounded) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  have hbm : 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul := hGB.1
  have hbj : ∀ k, 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.infinitesimalEmbedding := hGB.2.2.2.2.2.2.2.2.2.2.2.1
  have hbjl : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.infinitesimalGaugeProjection := hGB.2.2.2.2.2.2.2.2.2.2.2.2
  have hb := (hbm m m (by omega) le_rfl).1
  have hGA := (@Fact.out HasGaugeActionLaws _) (𝒟.metric 0) (𝒟.coupling 0) hP
  have hgexp : ∀ ξ : B.adjointCocycle.smoothSections, B.IsGaugeTransformation fun a x => NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ.1 a x)) :=
    fun ξ => hGA.isGaugeTransformation_exp (show B.adjointCocycle.IsSmoothSection ξ.1 ∧ _ from ξ.2).1
  exact ⟨mem_gaugeGroup_of_mem_closure hG m _ hev Lg hLg (fun g a p q => (hmk g a p q).1) (fun w => (hst w).1) hcpt hform,
    exp_mem_image_gaugeGroup hG hE m _ hev hinj hMk L hL hb htup hexp hgexp,
    exists_pos_mem_range_of_exp_mem_gaugeGroup hG hE m _ hev hinj C hC L hL hb ε0 hε0 hlog Lg hLg Lj hLj (hbj m) (hbjl m)⟩

instance instFactGeometricExpansion
    [Fact PointEvaluationProperties] [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal]
    [Fact BilinearMapsBounded] [Fact HasGaugeActionLaws] : Fact GaugeExponentialChart := ⟨globalExponentialProperties_hold⟩
end MonopoleEquations
