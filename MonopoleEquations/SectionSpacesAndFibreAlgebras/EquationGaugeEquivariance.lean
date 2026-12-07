import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConfigurationGaugeAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace AtlasGaugeEquivariance

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem equation_gaugeAction (hD : GeometricSystemCorrespondence) (hW : FibreAlgebraOperationsContinuousLinear) (hT : ConnectionTransitionCovariance) (hE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary)
    (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) {g : B.fibreAlgebraCocycle.smoothSections} (hg : g ∈ 𝒮.gaugeGroup) (u : B.configCocycle.smoothSections) :
    𝒮.equation t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (𝒮.equation t u) := by
  obtain ⟨γ, hγ, hgγ⟩ := (hG.mem_gaugeGroup_iff g).1 hg
  have dict := hD X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  refine smoothSections_ext fun a x hx => ?_
  obtain ⟨hsw, hDx⟩ := curvatureEquation_covariantDeriv_of_gaugeTransform hT hE hP (𝒟.coupling t) ((𝒟.metric t).frame_isSmoothOn a) (hγ.smooth a) (hγ.mem_unitary a)
    (contDiffOn_configuration hD hP hG t u a).1 (contDiffOn_configuration hD hP hG t u a).2
    (fun y hy => (configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ hgγ t u a hy).1)
    (fun y hy => (configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ hgγ t u a hy).2)
    x hx
  rw [(dict.2.2.2.2.2.2 (𝒮.gaugeAction t g u) a x hx).1, hG.equationRep_apply g (𝒮.equation t u) a x hx, hgγ a x hx,
    (dict.2.2.2.2.2.2 u a x hx).1, gaugeToFibreAlgebra_equationAction hW hP]
  refine withLp_prod_ext ?_ ?_
  · show P.curvatureResidual _ _ _ _ x - 𝒟.perturbation t a x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (γ a x)) (P.curvatureResidual _ _ _ _ x - 𝒟.perturbation t a x)
    rw [map_sub, 𝒟.adjointAction_perturbation_eq t a x (γ a x) (hγ.mem_unitary a x hx), hsw]
  · exact hDx

theorem deformationOperator_gaugeAction (hD : GeometricSystemCorrespondence) (hW : FibreAlgebraOperationsContinuousLinear) (hAT : LeftRightMulIsDoubleCover) (hT : ConnectionTransitionCovariance) (hI : NaturalUnderLocalIsometry)
    (hS : PrincipalSymbolEquivariance) (hDD : CodiffSelfDualIdentities) (hP : P.IsQuaternionicUnitary)
    (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) {g : B.fibreAlgebraCocycle.smoothSections} (hg : g ∈ 𝒮.gaugeGroup) (u v : B.configCocycle.smoothSections) :
    𝒮.sliceOperator t (𝒮.gaugeAction t g u) (𝒮.configRep g v) = 𝒮.infinitesimalGaugeRep g (𝒮.sliceOperator t u v) := by
  obtain ⟨γ, hγ, hgγ⟩ := (hG.mem_gaugeGroup_iff g).1 hg
  have dict := hD X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  refine smoothSections_ext fun a x hx => ?_
  have key : ∀ (u' v' : B.configCocycle.smoothSections), (𝒮.sliceOperator t u' v').1 a x = (P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a)
      ((𝒟.configuration t u'.1).potential a) ((𝒟.configuration t u'.1).matterField a) (v'.1 a) x).fst.fst := by
    intro u' v'
    rw [(dict.2.2.2.2.2.2 u' a x hx).2.1 v']; rfl
  have hvv : ∀ y ∈ 𝒜.chartTarget a, (𝒮.configRep g v).1 a y = WithLp.toLp 2
      (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (γ a y)) (v.1 a y).fst, P.groupAction (γ a y) (v.1 a y).snd) := fun y hy => by
    rw [hG.configRep_apply g v a y hy, hgγ a y hy, gaugeToFibreAlgebra_configAction hW hP]
  rw [key, hG.adjointRep_apply g _ a x hx, key, hgγ a x hx, (gaugeToFibreAlgebra_components hW hP _).1]
  exact deformationOperator_fst_of_gaugeTransform hAT hT hI hS hDD hP (𝒟.coupling t) ((𝒟.metric t).frame_isSmoothOn a) (hγ.smooth a) (hγ.mem_unitary a) (smoothSections_contDiffOn v a)
    (fun y hy => (configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ hgγ t u a hy).1)
    (fun y hy => (configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ hgγ t u a hy).2)
    hvv x hx

theorem infinitesimalAction_gaugeAction (hD : GeometricSystemCorrespondence) (hW : FibreAlgebraOperationsContinuousLinear) (hAT : LeftRightMulIsDoubleCover) (hT : ConnectionTransitionCovariance) (hI : NaturalUnderLocalIsometry) (hP : P.IsQuaternionicUnitary)
    (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) {g : B.fibreAlgebraCocycle.smoothSections} (hg : g ∈ 𝒮.gaugeGroup) (u : B.configCocycle.smoothSections) (ξ : B.adjointCocycle.smoothSections) :
    𝒮.infinitesimalAction t (𝒮.gaugeAction t g u) (𝒮.infinitesimalGaugeRep g ξ) = 𝒮.configRep g (𝒮.infinitesimalAction t u ξ) := by
  obtain ⟨γ, hγ, hgγ⟩ := (hG.mem_gaugeGroup_iff g).1 hg
  have dict := hD X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  refine smoothSections_ext fun a x hx => ?_
  have key : ∀ (u' : B.configCocycle.smoothSections) (ξ' : B.adjointCocycle.smoothSections), (𝒮.infinitesimalAction t u' ξ').1 a x = P.infinitesimalGaugeAction ((𝒟.metric t).frame a)
      ((𝒟.configuration t u'.1).potential a) ((𝒟.configuration t u'.1).matterField a) (ξ'.1 a) x := fun u' ξ' =>
    (dict.2.2.2.2.2.2 u' a x hx).2.2 ξ'
  have hξξ : ∀ y ∈ 𝒜.chartTarget a, (𝒮.infinitesimalGaugeRep g ξ).1 a y = InfinitesimalGaugeAlgebra.adjointAction (γ a y) (ξ.1 a y) := fun y hy => by
    rw [hG.adjointRep_apply g ξ a y hy, hgγ a y hy, (gaugeToFibreAlgebra_components hW hP _).1]
  rw [key, hG.configRep_apply g _ a x hx, key, hgγ a x hx, gaugeToFibreAlgebra_configAction hW hP]
  exact infinitesimalAction_of_gaugeTransform hAT hT hI hP ((𝒟.metric t).frame_isSmoothOn a) (hγ.smooth a) (hγ.mem_unitary a)
    (contDiffOn_configuration hD hP hG t u a).1 (smoothSections_contDiffOn ξ a)
    (fun y hy => (configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ hgγ t u a hy).1)
    (fun y hy => (configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ hgγ t u a hy).2)
    hξξ x hx

end AtlasGaugeEquivariance
end MonopoleEquations
