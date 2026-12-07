import MonopoleEquations.SectionSpacesAndFibreAlgebras.DirectionalDerivAtLevelZero
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelOperatorDerivative

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) {p : ThickeningChoice 𝒜 r s V} {Θ : B.SectionThickening p.numWords}

theorem kernelOperator_apply (hΘ : 𝒟.IsGeometricThickening p Θ) (t : ℝ) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a)
    (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) :
    (Θ.kernelOperator t u ξ).1 a x = P.chiralOperatorAdjoint ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (ξ.1.1 a) x -
      (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.1 a x).fst := by
  have hU : ∀ i, (Θ.thickeningSection i t u).1 a x = ((𝒟.metric t).wordValue p.shift (𝒟.configuration t u.1) (p.word i) a x).fst :=
    fun i => hΘ.wordSection_apply i t u a x hx
  simp only [ThickeningData.kernelOperator, AffineFirstOrderOperator.eval, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
    LinearMap.add_apply, Submodule.coe_add, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, hΘ.baseOperator_apply t ξ.1 a x hx, hΘ.coupling_apply u ξ.1 a x hx, hU]
  rw [show (𝒟.configuration t u.1).potential a = fun y => 𝒟.referencePotential t a y + (u.1 a y).fst from rfl, chiralOperatorAdjoint_add_potential]
  simp only [ThickeningChoice.wordCombination, orthogonalSum_fst_sum_smul]
  abel

theorem kernelOperator_eq_zero_iff (hΘ : 𝒟.IsGeometricThickening p Θ) (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) :
    Θ.kernelOperator t u ξ = 0 ↔ toExtendedFamily ξ ∈ p.chiralAdjointSolutionSet (𝒟.metric t) (𝒟.configuration t u.1) := by
  simp only [ThickeningChoice.chiralAdjointSolutionSet, toExtendedFamily, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨ξ.1.2, fun a x hx => ?_⟩
    have e := kernelOperator_apply 𝒟 hΘ t u a x hx ξ
    rw [h] at e
    exact (sub_eq_zero.mp e.symm)
  · rintro ⟨-, h⟩
    apply smoothSections_ext
    intro a x hx
    rw [kernelOperator_apply 𝒟 hΘ t u a x hx, h a x hx, sub_self]
    rfl

theorem perturbation_apply (hΘ : 𝒟.IsGeometricThickening p Θ) (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (Θ.perturbation t u ξ).1 a x =
      WithLp.toLp 2 ((p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 a x).snd.snd, ξ.1.1 a x) := by
  have hUF : ∀ i, (Θ.thickeningEquationSection i t u).1 a x =
      WithLp.toLp 2 (((𝒟.metric t).wordValue p.shift (𝒟.configuration t u.1) (p.word i) a x).snd.snd, 0) :=
    fun i => hΘ.wordCurvature_apply i t u a x hx
  simp only [ThickeningData.perturbation, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, hΘ.inclusion_apply ξ.1 a x hx, hUF, sum_smul_toLp, ThickeningChoice.wordCombination]
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

theorem thickeningInner_eq_extendedInner [Fact VolumeDensityRatioWeight] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) (hΘ : 𝒟.IsGeometricThickening p Θ) (t : ℝ)
    (ξ ξ' : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) :
    Θ.innerProduct t ξ ξ' = ThickeningChoice.spinorParameterInner (𝒟.metric t) (toExtendedFamily ξ) (toExtendedFamily ξ') := by
  obtain ⟨w, hw, hσ⟩ := (Fact.out : VolumeDensityRatioWeight) X 𝒜 r s V P hP B 𝒟 V B.negativeActionCocycle
    ((@Fact.out HasAssociatedBundleCocycles _ : HasAssociatedBundleCocycles) (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).negativeActionCocycle_isOrthogonalCocycle
  have hwt : Θ.weight t ξ.1 = w t ξ.1 :=
    smoothSections_ext (fun a x hx => by rw [hΘ.volumeWeight_apply t ξ.1 a x hx, hw t ξ.1 a x hx])
  have h1 := ((hσ Θ.sectionScale hΘ.isEquivalentToCoordinateNorm_sectionScale).2 hΘ.zerothInnerEqIntegral_sectionScale t).1 ξ.1 ξ'.1
  simp only [ThickeningData.innerProduct, ThickeningChoice.spinorParameterInner, hwt, h1, CompatibleMetric.l2Inner, toExtendedFamily]

theorem negativeAction_apply [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (hΘ : 𝒟.IsGeometricThickening p Θ) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (w : B.fibreAlgebraCocycle.smoothSections) (hw : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)) (ψ : B.negativeActionCocycle.smoothSections) (a : Fin 𝒜.numCharts)
    (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) : (Θ.sectionRep w ψ).1 a x = P.groupAction (g a x) (ψ.1 a x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, -, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  rw [hΘ.negativeAction_apply w ψ a x hx, hw a x hx, QuaternionicRepresentation.gaugeToFibreAlgebra, (hmk _ _ _ _).2.2.2]

end KernelOperatorDerivative
end MonopoleEquations
