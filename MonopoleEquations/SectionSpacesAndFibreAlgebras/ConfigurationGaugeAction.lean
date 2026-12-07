import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeToFibreAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace AtlasGaugeEquivariance

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem configuration_gaugeAction_eq_gaugeTransform (hD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) {γ : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hγ : B.IsGaugeTransformation γ) {w : B.fibreAlgebraCocycle.smoothSections} (hw : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (γ a x))
    (t : ℝ) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (𝒟.configuration t (𝒮.gaugeAction t w u).1).potential a x = gaugeTransform ((𝒟.metric t).frame a) (γ a) ((𝒟.configuration t u.1).potential a) x ∧
    (𝒟.configuration t (𝒮.gaugeAction t w u).1).matterField a x = P.groupAction (γ a x) ((𝒟.configuration t u.1).matterField a x) := by
  have h := (hD X 𝒜 r s V P hP B 𝒟 𝒮 hG t).2.2.2.1 γ w hγ hw u
  exact ⟨h.1 a hx, h.2 a hx⟩

theorem contDiffOn_configuration (hD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ ((𝒟.configuration t u.1).potential a) (𝒜.chartTarget a) ∧ ContDiffOn ℝ ∞ ((𝒟.configuration t u.1).matterField a) (𝒜.chartTarget a) := by
  have h := (hD X 𝒜 r s V P hP B 𝒟 𝒮 hG t).1 u
  exact ⟨h.isConnection.smooth a, h.isSmoothSection.1 a⟩

theorem gaugeAction_mul (hD : GeometricSystemCorrespondence) (hW : FibreAlgebraOperationsContinuousLinear) (hWG : FibreAlgebraGaugeGroupProperties) (hGA : HasGaugeActionLaws) (hP : P.IsQuaternionicUnitary)
    (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) {g : B.fibreAlgebraCocycle.smoothSections} (hg : g ∈ 𝒮.gaugeGroup) {h : B.fibreAlgebraCocycle.smoothSections} (hh : h ∈ 𝒮.gaugeGroup)
    (u : B.configCocycle.smoothSections) : 𝒮.gaugeAction t (𝒮.mul g h) u = 𝒮.gaugeAction t g (𝒮.gaugeAction t h u) := by
  obtain ⟨γ, hγ, hgγ⟩ := (hG.mem_gaugeGroup_iff g).1 hg
  obtain ⟨γ', hγ', hhγ⟩ := (hG.mem_gaugeGroup_iff h).1 hh
  have hapi := hGA (𝒟.metric t) (𝒟.coupling t) hP
  have hγγ := hapi.isGaugeTransformation_mul hγ hγ'
  have hm : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.mul g h).1 a x = P.gaugeToFibreAlgebra (γ a x * γ' a x) := fun a x hx => by
    rw [hG.mul_apply g h a x hx, hgγ a x hx, hhγ a x hx, gaugeToFibreAlgebra_mul hW hWG hP]
  have hgm := hapi.gaugeTransform_mul hγ hγ' (𝒟.configuration t u.1)
  refine smoothSections_ext fun a x hx => ?_
  obtain ⟨hL1, hL2⟩ := configuration_gaugeAction_eq_gaugeTransform hD hP hG hγγ hm t u a hx
  obtain ⟨hR1, hR2⟩ := configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ hgγ t (𝒮.gaugeAction t h u) a hx
  obtain ⟨hM1, hM₂⟩ := configuration_gaugeAction_eq_gaugeTransform hD hP hG hγ' hhγ t u a hx
  have eA : (𝒟.configuration t (𝒮.gaugeAction t (𝒮.mul g h) u).1).potential a x = (𝒟.configuration t (𝒮.gaugeAction t g (𝒮.gaugeAction t h u)).1).potential a x := by
    rw [hL1, hR1, gaugeTransform_congr (A' := ((𝒟.metric t).applyGauge γ' (𝒟.configuration t u.1)).potential a) hM1]
    exact (hgm.1 a hx).trans rfl
  have eΦ : (𝒟.configuration t (𝒮.gaugeAction t (𝒮.mul g h) u).1).matterField a x = (𝒟.configuration t (𝒮.gaugeAction t g (𝒮.gaugeAction t h u)).1).matterField a x := by
    rw [hL2, hR2, hM₂]
    exact hgm.2 a hx
  refine withLp_prod_ext ?_ eΦ
  exact add_left_cancel (eA : 𝒟.referencePotential t a x + _ = 𝒟.referencePotential t a x + _)

end AtlasGaugeEquivariance
end MonopoleEquations
