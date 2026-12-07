import MonopoleEquations.SectionSpacesAndFibreAlgebras.KernelOperatorContinuousExtension
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelOperatorDerivative

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) {p : ThickeningChoice 𝒜 r s V} {Θ : B.SectionThickening p.numWords}

theorem hasDirectionalDeriv_perturbation_kernelOperator [Fact LocalOperatorsExist] [Fact HasAssociatedBundleCocycles] [Fact DeformationOperatorGlobalProperties] [Fact CoordinateScaleDifferentialBounds] [Fact ContinuousExtensionProperties] [Fact BundleCocyclesOrthogonal]
    [Fact ExistsCoordinateScale] [Fact ExistsWordValueLift] [Fact WordValueDerivGaugeCovariant] (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮)
    (hp : p.IsAdmissible B) (hΘ : 𝒟.IsGeometricThickening p Θ) (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords)
    (v : B.configCocycle.smoothSections) :
    ∃ y' h', 𝒮.equationScale.HasDirectionalDerivAtLevelZero (fun w => Θ.perturbation t w ξ) u v y' ∧ Θ.targetScale.HasDirectionalDerivAtLevelZero (fun w => Θ.kernelOperator t w ξ) u v h' ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, y'.1 a x =
        WithLp.toLp 2 ((p.wordCombinationDeriv (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 v.1 a x).snd.snd, 0) ∧
        h'.1 a x = -∑ i, P.adjointSymbol i (P.infinitesimalAction ((v.1 a x).fst i) (ξ.1.1 a x)) -
          (p.wordCombinationDeriv (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.1 v.1 a x).fst := by
  obtain ⟨hWp, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B (𝒟.metric t) hP
  obtain ⟨σ, hσ, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hWp).1 (𝒟.metric t).frameGeometry
  obtain ⟨Lf, hLf, hLfe⟩ := exists_fst_linearMap_continuousExtension hP (𝒟.metric t) σ hσ Θ.targetScale hΘ.isEquivalentToCoordinateNorm_positiveScale
  obtain ⟨Ly, hLy, hLye⟩ := exists_toEquation_linearMap_continuousExtension hP (𝒟.metric t) σ hσ 𝒮.equationScale h𝒮.equationScale_isEquivalentToCoordinateNorm
  have hF : ∀ i, ∃ F, 𝒟.IsWordValue p.shift (p.word i) 𝒮.configScale σ F := fun i =>
    (Fact.out : ExistsWordValueLift) X 𝒜 r s V P hP B 𝒟 p.shift hp.1 𝒮.configScale σ h𝒮.configScale_isEquivalentToCoordinateNorm hσ (p.word i) (hp.2.1 i)
  choose F hF using hF
  have hF' : ∀ i, ∃ F', σ.HasDirectionalDerivAtLevelZero (F i t) u v F' ∧
      𝒜.EqOnTargets F'.1 ((𝒟.metric t).wordValueDeriv p.shift (𝒟.configuration t u.1) v.1 (p.word i)) := fun i =>
    ((Fact.out : WordValueDerivGaugeCovariant) X 𝒜 r s V P hP B 𝒟 p.shift hp.1 𝒮.configScale σ h𝒮.configScale_isEquivalentToCoordinateNorm hσ (p.word i) (hp.2.1 i) (F i)
      (hF i) t u).1 v
  choose F' hF' using hF'
  have hU : ∀ i w, Θ.thickeningSection i t w = Lf (F i t w) := fun i w =>
    smoothSections_ext fun a x hx => by rw [hΘ.wordSection_apply i t w a x hx, hLf _ a x hx, (hF i).eqOn_wordValue t w a hx]
  have hUF : ∀ i w, Θ.thickeningEquationSection i t w = Ly (F i t w) := fun i w =>
    smoothSections_ext fun a x hx => by rw [hΘ.wordCurvature_apply i t w a x hx, hLy _ a x hx, (hF i).eqOn_wordValue t w a hx]
  refine ⟨∑ i, ξ.2.2 i • Ly (F' i), Θ.operator.coupling v ξ.1 - ∑ i, ξ.2.1 i • Lf (F' i), ?_, ?_, ?_⟩
  · have e : (fun w => Θ.perturbation t w ξ) = fun w => Θ.sectionInclusion ξ.1 + ∑ i, ξ.2.2 i • Ly (F i t w) := by
      funext w
      simp only [ThickeningData.perturbation, hUF]
    rw [e]
    have h := hasDirectionalDerivAtLevelZero_add (hasDirectionalDerivAtLevelZero_const (σ := 𝒮.equationScale) (Θ.sectionInclusion ξ.1) u v)
      (hasDirectionalDerivAtLevelZero_sum Finset.univ fun i _ => hasDirectionalDerivAtLevelZero_smul (ξ.2.2 i) (hasDirectionalDerivAtLevelZero_linearMap_comp Ly hLye (hF' i).1))
    rwa [zero_add] at h
  · have e : (fun w => Θ.kernelOperator t w ξ) =
        fun w => Θ.operator.baseOperator t ξ.1 + Θ.operator.coupling.flip ξ.1 w - ∑ i, ξ.2.1 i • Lf (F i t w) := by
      funext w
      simp only [ThickeningData.kernelOperator, AffineFirstOrderOperator.eval, LinearMap.add_apply, LinearMap.flip_apply, hU]
    rw [e]
    have h := hasDirectionalDerivAtLevelZero_sub (hasDirectionalDerivAtLevelZero_add (hasDirectionalDerivAtLevelZero_const (σ := Θ.targetScale) (Θ.operator.baseOperator t ξ.1) u v)
        (hasDirectionalDerivAtLevelZero_linearMap (Θ.operator.coupling.flip ξ.1) u v))
      (hasDirectionalDerivAtLevelZero_sum Finset.univ fun i _ => hasDirectionalDerivAtLevelZero_smul (ξ.2.1 i) (hasDirectionalDerivAtLevelZero_linearMap_comp Lf hLfe (hF' i).1))
    rwa [zero_add] at h
  · intro a x hx
    constructor
    · simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        hLy _ a x hx, (hF' _).2 a hx, sum_smul_toLp, ThickeningChoice.wordCombinationDeriv]
      simp
    · simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, hΘ.coupling_apply v ξ.1 a x hx, hLf _ a x hx, (hF' _).2 a hx, ThickeningChoice.wordCombinationDeriv,
        orthogonalSum_fst_sum_smul]

end KernelOperatorDerivative
end MonopoleEquations
