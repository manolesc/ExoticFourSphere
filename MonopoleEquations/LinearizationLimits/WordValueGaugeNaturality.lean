import MonopoleEquations.LinearizationLimits.WordValueSections
import MonopoleEquations.LinearizationLimits.GaugeTransformSmoothness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueGaugeNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem shiftedCompositeOperator_gaugeTransform_local [Fact DeformationOperatorLocalCalculus] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U)
    (he : e.IsSmoothOn U) {A A' : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g U)
    (hAA' : ∀ y ∈ U, A' y = gaugeTransform e g A y) {v u f : RealFourSpace → DeformationDomainFiber r s V} (hv : ContDiffOn ℝ ∞ v U)
    (hχ : ContDiffOn ℝ ∞ (P.unperturbedDeformationOperator e A v) U) (hu : ∀ y ∈ U, u y = P.positiveGaugeAction (g y) (v y)) {m : ℝ}
    {x : RealFourSpace} (hx : x ∈ U) (hvf : m • v x + P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A v) x = f x) :
    m • u x + P.adjointChiralCodiffOperator e A' (P.unperturbedDeformationOperator e A' u) x = P.positiveGaugeAction (g x) (f x) := by
  have D := (Fact.out (p := DeformationOperatorLocalCalculus)) r s V P (fun _ => 0) hP
  beta_reduce at D
  obtain ⟨Gp, Gm, -, -, -, -, hGpe, -⟩ := D.2.2.2.2.2.2.2.1
  have cov := D.2.2.2.2.2.2.2.2 e U A g he hA hg
  have hdv : ∀ y ∈ U, DifferentiableAt ℝ v y := fun y hy =>
    (hv.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hdχ : DifferentiableAt ℝ (P.unperturbedDeformationOperator e A v) x :=
    (hχ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have h1 : P.unperturbedDeformationOperator e A' u =ᶠ[𝓝 x] fun y => P.negativeGaugeAction (g y) (P.unperturbedDeformationOperator e A v y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [deformationOperator_congr_potential hP e u (hAA' y hy)]
    have hu' : u =ᶠ[𝓝 y] fun z => P.positiveGaugeAction (g z) (v z) := by
      filter_upwards [hU.mem_nhds hy] with z hz using hu z hz
    rw [deformationOperator_congr_of_eventuallyEq e _ hu']
    exact ((cov y hy).1 v (hdv y hy)).1
  rw [adjointChiralCodiffOperator_congr_potential hP e _ (hAA' x hx), adjointChiralCodiffOperator_congr_of_eventuallyEq e _ h1, (cov x hx).2 _ hdχ, hu x hx, ← hGpe, ← hGpe,
    ← map_smul, ← map_add, hvf, hGpe]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem wordValue_gaugeTransform_eqOnTargets [Fact ShiftedInverseCharacterization] [Fact SourcesAreSmoothSections] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact FieldEquationTransitionCovariance]
    [Fact AtlasPropertiesHold] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hg : IsBundleIsomorphism B B' g) {m : ℝ} {c c' : Configuration 𝒜 r s V} (hm : 0 < m) (hc : M.IsSmoothConfigurationSection c)
    (hc' : (M.ofSameSpinTransitions h).IsSmoothConfigurationSection c') (hA : 𝒜.EqOnTargets c'.potential (M.applyGauge g c).potential)
    (hΦ : 𝒜.EqOnTargets c'.matterField (M.applyGauge g c).matterField) : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B →
    𝒜.EqOnTargets ((M.ofSameSpinTransitions h).wordValue m c' w) fun a x => P.positiveGaugeAction (g a x) (M.wordValue m c w a x) := by
  have AA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have O := (Fact.out (p := SourcesAreSmoothSections)) r s V X P 𝒜 B M hP
  have hCA : HasSmoothSectionCalculus := Fact.out (p := HasSmoothSectionCalculus)
  have GA' := (Fact.out (p := ShiftedInverseCharacterization)) r s V X P 𝒜 B' (M.ofSameSpinTransitions h) hP
  have DG := (Fact.out (p := DeformationOperatorGlobalProperties)) r s V X P 𝒜 B M hP
  have step : ∀ w : OperatorWord 𝒜 r s V, w ≠ .field → w.IsAdmissible B → ∀ f' : 𝒜.LocalFamily (DeformationDomainFiber r s V),
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, f' a x = P.positiveGaugeAction (g a x) (w.sourceTerm P (M.wordValue m c) a x)) →
      𝒜.EqOnTargets ((M.ofSameSpinTransitions h).shiftedCompositeOperatorInverse m c'.potential f') fun a x => P.positiveGaugeAction (g a x) (M.wordValue m c w a x) := by
    intro w hne hw f' hf'
    obtain ⟨hvS, -, hVS, -⟩ := wordValue_spec M hP hm hc w hw
    have hIs : M.IsShiftedCompositeOperatorSolution m c.potential (w.sourceTerm P (M.wordValue m c)) (M.wordValue m c w) := (hVS hne).2
    have hgv := isSmoothSection_positiveGaugeAction hP h hg _ hvS.1
    let u : 𝒜.LocalFamily (DeformationDomainFiber r s V) := 𝒜.indicatorTarget fun a x => P.positiveGaugeAction (g a x) (M.wordValue m c w a x)
    have huS : u ∈ B'.positiveFieldCocycle.smoothSections :=
      ⟨(hCA (M.ofSameSpinTransitions h).frameGeometry B'.positiveFieldCocycle B'.positiveFieldCocycle).isSmoothSection_indicatorTarget hgv, fun a x hx => Set.indicator_of_notMem hx _⟩
    have hχ : ∀ a, ContDiffOn ℝ ∞ (P.unperturbedDeformationOperator (M.frame a) (c.potential a) (M.wordValue m c w a)) (𝒜.chartTarget a) := fun a =>
      ((DG.2.2.2.2.2.2.2.2 c.potential hc.1.isConnection).2.2.1 _ hvS.1).1 a
    have hGr : (M.ofSameSpinTransitions h).IsShiftedCompositeOperatorSolution m c'.potential f' u := by
      refine ⟨huS, fun a x hx => ?_⟩
      have hse : (M.ofSameSpinTransitions h).frame a = M.frame a := rfl
      rw [hse, hf' a x hx]
      have hue : ∀ y ∈ 𝒜.chartTarget a, u a y = P.positiveGaugeAction (g a y) (M.wordValue m c w a y) := fun y hy =>
        Set.indicator_of_mem hy _
      have hAe : ∀ y ∈ 𝒜.chartTarget a, c'.potential a y = gaugeTransform (M.frame a) (g a) (c.potential a) y := fun y hy => hA a hy
      have hvf : m • M.wordValue m c w a x + P.adjointChiralCodiffOperator (M.frame a) (c.potential a) (P.unperturbedDeformationOperator (M.frame a) (c.potential a) (M.wordValue m c w a)) x =
          w.sourceTerm P (M.wordValue m c) a x := hIs.2 a x hx
      exact shiftedCompositeOperator_gaugeTransform_local hP (AA.isOpen_chartTarget a) (M.frame_isSmoothOn a) (hc.1.isConnection.smooth a) (hg.1 a) hAe
        (hvS.1.1 a) (hχ a) hue hx hvf
    have hu := ((GA' m c'.potential hm hc'.1.isConnection).1 f' u hGr).1
    intro a x hx
    rw [← hu]
    exact Set.indicator_of_mem hx _
  intro w
  induction w with
  | field =>
    intro _ a x hx
    show orthogonalSumMk (c'.matterField a x) 0 = P.positiveGaugeAction (g a x) (orthogonalSumMk (c.matterField a x) 0)
    rw [hΦ a hx]
    refine orthogonalSum_ext (by simp [QuaternionicRepresentation.positiveGaugeAction, CompatibleMetric.applyGauge]) ?_
    simp only [QuaternionicRepresentation.positiveGaugeAction, orthogonalSumMk_snd]
    rw [show (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) = orthogonalSumMk 0 0 from rfl, orthogonalSumMk_fst, orthogonalSumMk_snd, map_zero,
      map_zero]
  | applyMap o w ih =>
    intro hw
    exact step (.applyMap o w) (by simp) hw _ fun a x hx => by
      rw [ih hw.2 a hx]
      exact (O.1 o hw.1).2.2.2 a x (g a x) ((hg.1 a).mem_unitary x hx) _
  | momentMap w w' ih ih' =>
    intro hw
    obtain ⟨Q1, Q2, hQ, hQg⟩ := O.2.2.2.2.2.1
    exact step (.momentMap w w') (by simp) hw _ fun a x hx => by
      show orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 ((M.ofSameSpinTransitions h).wordValue m c' w a x).fst ((M.ofSameSpinTransitions h).wordValue m c' w' a x).fst)) = _
      rw [ih hw.1 a hx, ih' hw.2 a hx, ← (hQ _ _).1, (hQg _ ((hg.1 a).mem_unitary x hx) _ _).1, (hQ _ _).1]
      rfl
  | action w w' ih ih' =>
    intro hw
    obtain ⟨Q1, Q2, hQ, hQg⟩ := O.2.2.2.2.2.1
    exact step (.action w w') (by simp) hw _ fun a x hx => by
      show orthogonalSumMk (P.infinitesimalAction ((M.ofSameSpinTransitions h).wordValue m c' w a x).snd.fst ((M.ofSameSpinTransitions h).wordValue m c' w' a x).fst) 0 = _
      rw [ih hw.1 a hx, ih' hw.2 a hx, ← (hQ _ _).2, (hQg _ ((hg.1 a).mem_unitary x hx) _ _).2, (hQ _ _).2]
      rfl
  | constant b =>
    intro hw
    exact step (.constant b) (by simp) hw _ fun a x hx => (O.2.2.2.2.2.2 _ ((hg.1 a).mem_unitary x hx) b).symm

end WordValueGaugeNaturality

theorem wordValuesGaugeNatural_holds [Fact ShiftedInverseCharacterization] [Fact SourcesAreSmoothSections] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact FieldEquationTransitionCovariance]
    [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] [Fact TransitionGroupoidLaws] [Fact ConnectionTransitionCovariance] [Fact CurvatureGaugeCovariant] : WordValuesNaturalUnderIsomorphism := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP B' h g hg
  exact ⟨fun c hc => WordValueGaugeNaturality.isSmoothConfiguration_gaugeTransform hP M h hg c hc, fun u hu => WordValueGaugeNaturality.isSmoothSection_positiveGaugeAction hP h hg u hu,
    fun u hu => WordValueGaugeNaturality.isSmoothSection_negativeGaugeAction hP h hg u hu,
    fun m c c' hm hc hc' hA hΦ w hw => WordValueGaugeNaturality.wordValue_gaugeTransform_eqOnTargets hP M h hg hm hc hc' hA hΦ w hw⟩

instance instFactWordValueNaturality
    [Fact ShiftedInverseCharacterization] [Fact SourcesAreSmoothSections] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact FieldEquationTransitionCovariance]
    [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] [Fact TransitionGroupoidLaws] [Fact ConnectionTransitionCovariance] [Fact CurvatureGaugeCovariant] : Fact WordValuesNaturalUnderIsomorphism :=
  ⟨wordValuesGaugeNatural_holds⟩

end MonopoleEquations
