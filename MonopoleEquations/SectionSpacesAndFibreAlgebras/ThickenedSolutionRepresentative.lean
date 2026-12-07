import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.HomotopySectionPreimage
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTargetCongr

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem indicatorTarget_eqOnTargets {α : Type} [Zero α] (f : 𝒜.LocalFamily α) : 𝒜.EqOnTargets (𝒜.indicatorTarget f) f :=
  fun _ _ hx => Set.indicator_of_mem hx _

theorem indicatorTarget_congr {α : Type} [Zero α] {f g : 𝒜.LocalFamily α} (h : 𝒜.EqOnTargets f g) : 𝒜.indicatorTarget f = 𝒜.indicatorTarget g :=
  funext fun a => Set.indicator_congr fun _ hx => h a hx

theorem indicatorTarget_mem_smoothSections {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {f : 𝒜.LocalFamily W}
    (h : κ.IsSmoothSection f) : 𝒜.indicatorTarget f ∈ κ.smoothSections :=
  ⟨⟨fun a => (h.1 a).congr fun _ hx => indicatorTarget_eqOnTargets f a hx, fun a b x hx => by
      rw [indicatorTarget_eqOnTargets f a hx.1, indicatorTarget_eqOnTargets f b (DegreeHomotopyInvariance.transition_mem_chartTarget hx)]; exact h.2 a b x hx⟩,
    fun _ _ hx => Set.indicator_of_notMem hx _⟩

theorem isSmoothSection_orthogonalSum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}
    {u : 𝒜.LocalFamily W} {v : 𝒜.LocalFamily W'} (hu : κ.IsSmoothSection u) (hv : κ'.IsSmoothSection v) :
    (κ.orthogonalSum κ').IsSmoothSection fun a x => WithLp.toLp 2 (u a x, v a x) :=
  ⟨fun a => (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.contDiff.comp_contDiffOn
      ((hu.1 a).prodMk (hv.1 a)), fun a b x hx => by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · show u a x = κ a b x (u b _)
      exact hu.2 a b x hx
    · show v a x = κ' a b x (v b _)
      exact hv.2 a b x hx⟩

theorem integral_congr [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {F H : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, F a x = H a x) :
    G.integral F = G.integral H := by
  unfold OrthonormalFrameMetric.integral
  congr 1
  funext p
  unfold FiniteAtlas.globalize
  exact h _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec)
end

theorem chiralOperatorAdjoint_congr_of_eventuallyEq {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {e : Frame} {A A' : GaugePotential r s} {Ψ Ψ' : RealFourSpace → V} {x : RealFourSpace} (hA : A' x = A x)
    (hΨ : Ψ' =ᶠ[𝓝 x] Ψ) : P.chiralOperatorAdjoint e A' Ψ' x = P.chiralOperatorAdjoint e A Ψ x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, hA, hΨ.eq_of_nhds, Frame.directionalDeriv_congr hΨ]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] in
theorem blockSqNorms_congr (E : BlockWeightedExtension V) (M : CompatibleMetric B) {c c' : Configuration 𝒜 r s V} (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) :
    E.blockSqNorms M c' = E.blockSqNorms M c :=
  funext fun _ => integral_congr _ fun a x hx => by rw [hΦ a hx]

theorem thickeningWordValue_congr [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (M : CompatibleMetric B)
    {c c' : Configuration 𝒜 r s V} (hc : M.IsSmoothConfigurationSection c) (hc' : M.IsSmoothConfigurationSection c') (hA : 𝒜.EqOnTargets c'.potential c.potential)
    (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) (γ : StandardInnerSpace p.numWords) : p.wordCombination M c' γ = p.wordCombination M c γ := by
  funext a x
  have hv : ∀ i, M.wordValue p.shift c' (p.word i) = M.wordValue p.shift c (p.word i) := fun i =>
    (((@Fact.out WordValuesAreSections _) r s V X P 𝒜 B M hP p.shift c hp.1 hc).1 (p.word i) (hp.2.1 i)).2.2.2 c' hc' hA hΦ
  simp only [ThickeningChoice.wordCombination, hv]

theorem isSolution_congr [Fact HasSmoothOperations] [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B)
    {M : ℝ → CompatibleMetric B} {τ : ℝ → GaugeFactor r s → ℝ} {η : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))} {t : ℝ}
    {c c' : Configuration 𝒜 r s V} {γ γF : StandardInnerSpace p.numWords} (hs : StabilizedConfiguration.IsSolution (p := p) ⟨t, c, γ, γF⟩ M τ η)
    (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) (hsec : c'.matterField ∈ B.positiveActionCocycle.smoothSections) :
    StabilizedConfiguration.IsSolution (p := p) ⟨t, c', γ, γF⟩ M τ η := by
  have hcfg' : (M t).IsSmoothConfiguration c' := DegreeHomotopyInvariance.isSmoothConfiguration_congr hP (M t) hs.isSmoothConfiguration hA hΦ
  have h0 : (M t).IsSmoothConfigurationSection c := ⟨hs.isSmoothConfiguration, hs.matterField_mem_smoothSections⟩
  have h0' : (M t).IsSmoothConfigurationSection c' := ⟨hcfg', hsec⟩
  have hU := fun g => thickeningWordValue_congr hP hp (M t) h0 h0' hA hΦ g
  have hn := blockSqNorms_congr p.extension (M t) hΦ
  refine ⟨hcfg', hsec, fun a x hx => ?_, fun a x hx => ?_, fun j => ?_⟩
  · have eA : c'.potential a =ᶠ[𝓝 x] c.potential a := (hA a).eventuallyEq_of_mem (DegreeHomotopyInvariance.chartTarget_mem_nhds hx)
    have := hs.curvature_eq a x hx
    show p.extension.selfDualCurvatureMinusMoment (M t) (τ t) c' a x = η t a x + (p.wordCombination (M t) c' γF a x).snd.snd
    rw [hU]
    refine Eq.trans ?_ this
    show selfDualFieldStrength _ _ _ - _ = selfDualFieldStrength _ _ _ - _
    rw [hn, hΦ a hx]
    simp only [selfDualFieldStrength, DegreeHomotopyInvariance.fieldStrength_congr eA]
  · have eΦ : c'.matterField a =ᶠ[𝓝 x] c.matterField a := (hΦ a).eventuallyEq_of_mem (DegreeHomotopyInvariance.chartTarget_mem_nhds hx)
    have eD : P.chiralOperator ((M t).frame a) (c'.potential a) (c'.matterField a) =ᶠ[𝓝 x] P.chiralOperator ((M t).frame a) (c.potential a) (c.matterField a) := by
      filter_upwards [DegreeHomotopyInvariance.chartTarget_mem_nhds hx] with y hy
      exact DegreeHomotopyInvariance.chiralOperator_congr_of_eventuallyEq (hA a hy) ((hΦ a).eventuallyEq_of_mem (DegreeHomotopyInvariance.chartTarget_mem_nhds hy))
    show P.chiralOperatorAdjoint _ _ _ x = (p.wordCombination (M t) c' γ a x).fst
    rw [hU, chiralOperatorAdjoint_congr_of_eventuallyEq (hA a hx) eD]
    exact hs.chiralOperatorAdjoint_chiralOperator_eq a x hx
  · show γF (p.constraintIndex j) = p.extension.constraint (p.extension.blockSqNorms (M t) c') j
    rw [hn]
    exact hs.curvatureParameter_eq_constraint j

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] [MeasurableSpace X] in
theorem stabilizedSection_congr {p : ThickeningChoice 𝒜 r s V} (M : ℝ → CompatibleMetric B) {t : ℝ} {c c' : Configuration 𝒜 r s V} {γ γF : StandardInnerSpace p.numWords}
    (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) :
    StabilizedConfiguration.stabilizedSection (p := p) ⟨t, c', γ, γF⟩ M = StabilizedConfiguration.stabilizedSection (p := p) ⟨t, c, γ, γF⟩ M := by
  refine Prod.ext (indicatorTarget_congr fun a x hx => ?_) rfl
  exact DegreeHomotopyInvariance.chiralOperator_congr_of_eventuallyEq (hA a hx) ((hΦ a).eventuallyEq_of_mem (DegreeHomotopyInvariance.chartTarget_mem_nhds hx))

end ChartTargetCongr
open ChartTargetCongr

theorem thickenedSolutionHasSectionRepresentative [Fact HasSmoothOperations] [Fact WordValuesAreSections] : ThickenedSolutionHasSectionRepresentative := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 p hp _ z hz
  obtain ⟨t, c, γ, γF⟩ := z
  have hcfg : (𝒟.metric t).IsSmoothConfiguration c := hz.isSmoothConfiguration
  have hops := (@Fact.out HasSmoothOperations _) (𝒟.metric t) (𝒟.coupling t) hP
  let uf : 𝒜.LocalFamily (ConfigurationFibre r s V) := fun a x => WithLp.toLp 2 (c.potential a x - 𝒟.referencePotential t a x, c.matterField a x)
  have hX : B.configCocycle.IsSmoothSection uf := isSmoothSection_orthogonalSum (hops.isSmoothSection_sub_of_isConnection (𝒟.isConnection_referencePotential t) hcfg.isConnection) hcfg.isSmoothSection
  let u : B.configCocycle.smoothSections := ⟨𝒜.indicatorTarget uf, indicatorTarget_mem_smoothSections hX⟩
  let ψ : B.negativeActionCocycle.smoothSections := ⟨_, indicatorTarget_mem_smoothSections (hops.isSmoothSection_chiralOperator hcfg.isConnection hcfg.isSmoothSection)⟩
  have hu : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = WithLp.toLp 2 (c.potential a x - 𝒟.referencePotential t a x, c.matterField a x) :=
    fun a _ hx => indicatorTarget_eqOnTargets uf a hx
  have hA : 𝒜.EqOnTargets (𝒟.configuration t u.1).potential c.potential := fun a x hx => by
    show 𝒟.referencePotential t a x + (u.1 a x).fst = c.potential a x
    rw [hu a x hx]
    simp
  have hΦ : 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField c.matterField := fun a x hx => by
    show (u.1 a x).snd = c.matterField a x
    rw [hu a x hx]
    rfl
  have hsec : (𝒟.configuration t u.1).matterField ∈ B.positiveActionCocycle.smoothSections := by
    have : (𝒟.configuration t u.1).matterField = c.matterField := by
      funext a x
      by_cases hx : x ∈ 𝒜.chartTarget a
      · exact hΦ a hx
      · rw [hz.matterField_mem_smoothSections.2 a x hx]
        show (u.1 a x).snd = 0
        rw [u.2.2 a x hx]
        rfl
    rw [this]
    exact hz.matterField_mem_smoothSections
  have hs : StabilizedConfiguration.IsSolution (p := p) ⟨t, 𝒟.configuration t u.1, γ, γF⟩ 𝒟.metric 𝒟.coupling 𝒟.perturbation := isSolution_congr hP hp hz hA hΦ hsec
  have hsc := stabilizedSection_congr (p := p) (γ := γ) (γF := γF) 𝒟.metric (t := t) hA hΦ
  exact ⟨u, (ψ, γ, γF), ⟨rfl, hA, hΦ, rfl, rfl⟩, hs, hsc.symm, rfl, blockSqNorms_congr p.extension (𝒟.metric t) hΦ⟩

instance instFactThickenedSolutionRepresentation [Fact HasSmoothOperations] [Fact WordValuesAreSections] : Fact ThickenedSolutionHasSectionRepresentative := ⟨thickenedSolutionHasSectionRepresentative⟩

end MonopoleEquations
