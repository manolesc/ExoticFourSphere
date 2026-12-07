import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraMonoid
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraLevelZeroBound
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations
open FibreAlgebraMonoid

theorem gaugeGroupAxioms [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal] [Fact HasGaugeActionLaws]
    [Fact AtlasShrinkingExists] : GaugeGroupAxioms := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hS
  have ext : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (κ : TransitionCocycle 𝒜 W), κ.IsOrthogonalCocycle → ∀ u v : κ.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) → u = v :=
    fun κ hκ u v h => ((Fact.out : LocalOperatorsExist) X 𝒜 _ κ hκ _ κ hκ).1 u v h
  obtain ⟨hvX, hvY, hvL, hvA, hvT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨⟨L, hL⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, hpr, heta, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  have H : ProjectionsOfMk r s V := ⟨hpr, heta⟩
  obtain ⟨ht1, htm, hts, hun, hcpt, -⟩ := (Fact.out : FibreAlgebraGaugeGroupProperties) r s V P hP L hL
  obtain ⟨hGA⟩ := (inferInstance : Fact HasGaugeActionLaws)
  have GA := hGA (𝒟.metric 0) (𝒟.coupling 0) hP
  have hGs : ∀ g ∈ 𝒮.gaugeGroup, ∃ g', B.IsGaugeTransformation g' ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, g.1 a x = P.gaugeToFibreAlgebra (g' a x) :=
    fun g hg => (hS.mem_gaugeGroup_iff g).1 hg
  have hone : 𝒮.one ∈ 𝒮.gaugeGroup := (hS.mem_gaugeGroup_iff _).2 ⟨fun _ _ => 1, GA.isGaugeTransformation_one, fun a x hx => by
    rw [hS.one_apply a x hx, ht1]⟩
  have hmulG : ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, 𝒮.mul g h ∈ 𝒮.gaugeGroup := by
    intro g hg h hh
    obtain ⟨g', hg', eg⟩ := hGs g hg
    obtain ⟨h', hh', eh⟩ := hGs h hh
    exact (hS.mem_gaugeGroup_iff _).2 ⟨_, GA.isGaugeTransformation_mul hg' hh', fun a x hx => by
      rw [hS.mul_apply g h a x hx, eg a x hx, eh a x hx, htm]⟩
  have hstarG : ∀ g ∈ 𝒮.gaugeGroup, 𝒮.star g ∈ 𝒮.gaugeGroup ∧ 𝒮.mul g (𝒮.star g) = 𝒮.one ∧
      𝒮.mul (𝒮.star g) g = 𝒮.one := by
    intro g hg
    obtain ⟨g', hg', eg⟩ := hGs g hg
    refine ⟨(hS.mem_gaugeGroup_iff _).2 ⟨_, GA.isGaugeTransformation_star hg', fun a x hx => by
      rw [hS.star_apply g a x hx, eg a x hx, hts]⟩, ext _ hvA _ _ fun a x hx => ?_,
      ext _ hvA _ _ fun a x hx => ?_⟩
    · rw [hS.mul_apply _ _ a x hx, hS.star_apply g a x hx, eg a x hx, hS.one_apply a x hx]
      exact (hun _ (hg'.mem_unitary a x hx)).1
    · rw [hS.mul_apply _ _ a x hx, hS.star_apply g a x hx, eg a x hx, hS.one_apply a x hx]
      exact (hun _ (hg'.mem_unitary a x hx)).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hone, hmulG, hstarG, ?_⟩
  · intro ξ
    refine ext _ hvL _ _ fun a x hx => ?_
    rw [hS.infinitesimalGaugeProjection_apply _ a x hx, hS.infinitesimalInclusion_apply _ a x hx]
    show InfinitesimalGaugeAlgebra.ofGaugeAlgebra (FibreAlgebra.mk _ _ _ _ : FibreAlgebra r s V).gaugePart = _
    rw [(hpr _ _ _ _).1, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]
  · intro g h k
    refine ext _ hvA _ _ fun a x hx => ?_
    rw [hS.mul_apply _ _ a x hx, hS.mul_apply _ _ a x hx, hS.mul_apply _ _ a x hx, hS.mul_apply _ _ a x hx, fibreAlgebra_mul_assoc H]
  · intro g
    constructor
    · refine ext _ hvA _ _ fun a x hx => ?_
      rw [hS.mul_apply _ _ a x hx, hS.one_apply a x hx, fibreAlgebra_one_mul H]
    · refine ext _ hvA _ _ fun a x hx => ?_
      rw [hS.mul_apply _ _ a x hx, hS.one_apply a x hx, fibreAlgebra_mul_one H]
  · refine ⟨fun u => ext _ hvX _ _ fun a x hx => ?_, fun y => ext _ hvY _ _ fun a x hx => ?_,
      fun ξ => ext _ hvL _ _ fun a x hx => ?_⟩
    · rw [hS.configRep_apply _ _ a x hx, hS.one_apply a x hx, actOnConfig_one H]
    · rw [hS.equationRep_apply _ _ a x hx, hS.one_apply a x hx, actOnEquation_one H]
    · rw [hS.adjointRep_apply _ _ a x hx, hS.one_apply a x hx, adjointPart_one H]; rfl
  · intro g h
    refine ⟨fun u => ext _ hvX _ _ fun a x hx => ?_, fun y => ext _ hvY _ _ fun a x hx => ?_,
      fun ξ => ext _ hvL _ _ fun a x hx => ?_⟩
    · rw [hS.configRep_apply _ _ a x hx, hS.configRep_apply _ _ a x hx, hS.configRep_apply _ _ a x hx, hS.mul_apply _ _ a x hx, actOnConfig_mul H]
    · rw [hS.equationRep_apply _ _ a x hx, hS.equationRep_apply _ _ a x hx, hS.equationRep_apply _ _ a x hx, hS.mul_apply _ _ a x hx, actOnEquation_mul H]
    · rw [hS.adjointRep_apply _ _ a x hx, hS.adjointRep_apply _ _ a x hx, hS.adjointRep_apply _ _ a x hx, hS.mul_apply _ _ a x hx, adjointPart_mul H]; rfl
  · intro t
    refine ext _ hvT _ _ fun a x hx => ?_
    rw [hS.covDeriv_apply t 𝒮.one a x hx]
    have hev : 𝒮.one.1 a =ᶠ[𝓝 x] fun _ => (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V) :=
      Filter.eventually_of_mem ((𝒜.chart a).open_target.mem_nhds hx) fun y hy => hS.one_apply a y hy
    ext i
    simp [QuaternionicRepresentation.fibreAlgebraCovariantDeriv, Frame.directionalDeriv, hev.fderiv_eq, hS.one_apply a x hx, fibreAlgebra_one_mul H, fibreAlgebra_mul_one H]
  · obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
    refine exists_norm_zero_le_of_forall_norm_le _ hS.algebraScale_isEquivalent ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1 _ R fun g hg a x hx => ?_
    obtain ⟨g', hg', eg⟩ := hGs g hg
    rw [eg a x hx]
    exact hR _ ⟨_, hg'.mem_unitary a x hx, rfl⟩

instance instFactGeometricAlgebraCorrespondence
    [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal] [Fact HasGaugeActionLaws] [Fact AtlasShrinkingExists] :
    Fact GaugeGroupAxioms := ⟨gaugeGroupAxioms⟩

end MonopoleEquations
