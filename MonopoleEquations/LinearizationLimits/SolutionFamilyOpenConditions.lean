import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def IsBoundedSolutionFamilyOnWideInterval [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    (b : ℝ) (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) : Prop :=
  ∀ᶠ n in l, (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (-1 : ℝ) 2 ∧ 𝒜.IsNormBoundedBy (z n).configuration.matterField b ∧
    ‖(z n).spinorParameter‖ ≤ 1 ∧ ‖(z n).curvatureParameter‖ ≤ 1 ∧ TopologicalChargeGE 𝒟 (Bn n) (z n).time (z n).configuration.potential ∧ 𝒜.IsNormBoundedBy ((𝒟.metric (z n).time).localSelfDualCurvature (z n).configuration.potential) b
def ExistsSolutionFamilyLimit : Prop := ForallDeformationPathFiniteDimensional fun r s V _ _ _ _ _ _ _ P 𝒜 B _ 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) b, p.IsAdmissible B → p.extension.IsAdmissible P →
  IsLargeShift 𝒟.metric b p.shift → ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) z, IsBoundedSolutionFamilyOnWideInterval (l : Filter ι) 𝒟 p b Bn z →
  ∃ B' z' S g m, IsSolutionFamilyLimit l 𝒟 p Bn z B' z' S g m ∧ TopologicalChargeGE 𝒟 B' z'.time z'.configuration.potential ∧ 𝒜.IsNormBoundedBy z'.configuration.matterField b ∧
    𝒜.IsNormBoundedBy ((𝒟.metric z'.time).localSelfDualCurvature z'.configuration.potential) b

def BoundedAlongConvergentFamily [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (Bn : ι → B.EquivalentOffFinite) (tn : ι → ℝ)
    (cn : ι → Configuration 𝒜 r s V) (B' : B.EquivalentOffFinite) (c' : Configuration 𝒜 r s V) (b : ℝ) : Prop :=
  c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections ∧ ∀ᶠ n in l, (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧ 𝒜.IsNormBoundedBy (cn n).matterField b ∧ 𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b
def BlockwiseSurjectiveIsOpen : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ _ 𝒜 B M ι l Bn tn cn B' t' c' _ _ =>
  ∀ (p : ThickeningChoice 𝒜 r s V) b, p.IsAdmissible B → IsLargeShift M b p.shift → BoundedAlongConvergentFamily l M Bn tn cn B' c' b → p.IsBlockwiseSurjective (B'.metric M t') c' →
  (∀ (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (C : ℝ),
    (∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C) →
    Tendsto (fun n => (M (tn n)).l2NormSq ((M (tn n)).localDeformationOperator (cn n).potential (u n))) l (𝓝 0) →
    (∀ i, Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).fst)
        fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).fst) l (𝓝 0) ∧
      Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).snd)
        fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).snd) l (𝓝 0)) →
    Tendsto (fun n => (M (tn n)).l2NormSq (u n)) l (𝓝 0)) ∧
  ∀ᶠ n in (l : Filter ι), p.IsBlockwiseSurjective ((Bn n).metric M (tn n)) (cn n)
def BlockwiseSurjectiveEstimateOfWordsConverge : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 B M ι l Bn tn cn B' t' c' S g =>
  ∀ (p : ThickeningChoice 𝒜 r s V) b, p.IsAdmissible B → BoundedAlongConvergentFamily l M Bn tn cn B' c' b → p.IsBlockwiseSurjective (B'.metric M t') c' →
  (∀ i, (∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) b) ∧
    TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i)) ((B'.metric M t').wordValue p.shift c' (p.word i))) →
  ∀ (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (C : ℝ),
    (∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C) →
    Tendsto (fun n => (M (tn n)).l2NormSq ((M (tn n)).localDeformationOperator (cn n).potential (u n))) l (𝓝 0) →
    (∀ i, Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).fst)
        fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).fst) l (𝓝 0) ∧
      Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).snd)
        fun a x => (((Bn n).metric M (tn n)).wordValue p.shift (cn n) (p.word i) a x).snd) l (𝓝 0)) →
    Tendsto (fun n => (M (tn n)).l2NormSq (u n)) l (𝓝 0)
def InfinitesimalFreenessIsOpen : Prop := ForallTendstoModGauge fun _ _ _ _ _ _ _ _ _ _ P 𝒜 _ M ι l Bn tn cn B' t' c' _ _ => ∀ b,
  (∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b) →
  (∀ ξ ∈ B'.1.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction ((M t').frame a) (c'.potential a) (c'.matterField a) (ξ a) x = 0) → ξ = 0) →
  ∀ᶠ n in (l : Filter ι), ∀ ξ ∈ (Bn n).1.adjointCocycle.smoothSections,
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (ξ a) x = 0) → ξ = 0
def StabilizerNearOneEqExp : Prop := ForallRepresentation fun r s V _ _ P _ => ∃ ε > 0, ∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜)
  (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)), M.IsSmoothConfiguration c → B.IsGaugeTransformation g →
  𝒜.EqOnTargets c.potential (M.applyGauge g c).potential → 𝒜.EqOnTargets c.matterField (M.applyGauge g c).matterField → (∃ a, ∃ x ∈ 𝒜.chartTarget a, ‖g a x - 1‖ < ε) →
  ∃ ξ ∈ B.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a) x = 0 ∧
    g a x = NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ a x)))
def StabilizerLimitExists : Prop := ForallTendstoModGauge fun r s _ _ _ _ _ _ _ _ _ 𝒜 _ M ι l Bn tn cn B' t' c' S g =>
  ∀ h : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s), (∀ᶠ n in (l : Filter ι), (Bn n).1.IsGaugeTransformation (h n) ∧
    𝒜.EqOnTargets (cn n).potential (((Bn n).metric M (tn n)).applyGauge (h n) (cn n)).potential ∧
    𝒜.EqOnTargets (cn n).matterField (((Bn n).metric M (tn n)).applyGauge (h n) (cn n)).matterField) →
  ∃ h', B'.1.IsGaugeTransformation h' ∧ 𝒜.EqOnTargets c'.potential ((B'.metric M t').applyGauge h' c').potential ∧ 𝒜.EqOnTargets c'.matterField ((B'.metric M t').applyGauge h' c').matterField ∧
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, Tendsto (fun n => g n a x * h n a x * star (g n a x)) l (𝓝 (h' a x))
def StabilizerActsTriviallyIsOpen : Prop := ForallTendstoModGauge fun _ _ _ _ _ _ X _ _ _ _ 𝒜 _ M ι l Bn tn cn B' t' c' _ _ => ConnectedSpace X →
  ∀ b, (∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b) → (B'.metric M t').StabilizerActsTrivially c' →
  ∀ᶠ n in (l : Filter ι), ((Bn n).metric M (tn n)).StabilizerActsTrivially (cn n)

def cokernelSection (y : 𝒜.LocalFamily (EquationFibre r s V)) (h : 𝒜.LocalFamily V) : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => orthogonalSumMk (h a x) (orthogonalSumMk 0 (y a x).fst)
structure LinearizationBounds [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (b κ : ℝ) (B' : B.EquivalentOffFinite)
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) : Prop where
  time_mem_Icc : z.time ∈ Icc (-1 : ℝ) 2
  isConfiguration : (B'.metric M z.time).IsSmoothConfigurationSection z.configuration
  isNormBoundedBy_and_curvature_le : 𝒜.IsNormBoundedBy z.configuration.matterField b ∧ 𝒜.IsNormBoundedBy ((M z.time).localSelfDualCurvature z.configuration.potential) b ∧ (M z.time).l2NormSq ((M z.time).localCurvature z.configuration.potential) ≤ κ
  norm_parameters_le : ‖z.spinorParameter‖ ≤ 1 ∧ ‖z.curvatureParameter‖ ≤ 1 ∧ ‖τ‖ ≤ κ
  adjoint_chiralOperator_eq_wordCombination : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperatorAdjoint ((M z.time).frame a) (z.configuration.potential a) (P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) x =
    (p.wordCombination (B'.metric M z.time) z.configuration z.spinorParameter a x).fst
def ZeroOrderTermsL2Bound : Prop := ForallSmoothMetricPath fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ (p : ThickeningChoice 𝒜 r s V) b κ, p.IsAdmissible B → p.extension.IsAdmissible P →
  IsLargeShift M b p.shift → ∃ C, ∀ B' z τ, LinearizationBounds M p b κ B' z τ →
  (∀ γ, 𝒜.IsNormBoundedBy (p.wordCombination (B'.metric M z.time) z.configuration γ) (C * ‖γ‖)) ∧
  (M z.time).integralNormPowFour (fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) ≤ C ∧
  ‖p.extension.blockSqNorms (B'.metric M z.time) z.configuration‖ ≤ C ∧ ‖p.extension.weightOperator (p.extension.blockSqNorms (B'.metric M z.time) z.configuration)‖ ≤ C ∧
  ∀ u ∈ B'.1.configCocycle.smoothSections, (∀ γ, (M z.time).l2NormSq (p.wordCombinationDeriv (B'.metric M z.time) z.configuration γ u) ≤ C * ‖γ‖ ^ 2 * (M z.time).l2NormSq u) ∧
    ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ ^ 2 ≤ C * (M z.time).l2NormSq (fun a x => (u a x).snd) ∧
    ‖p.extension.weightDeriv (B'.metric M z.time) z.configuration u‖ ^ 2 ≤ C * (M z.time).l2NormSq fun a x => (u a x).snd
def CokernelEstimate : Prop := ForallSmoothMetricPath fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ (p : ThickeningChoice 𝒜 r s V) b κ, p.IsAdmissible B → p.extension.IsAdmissible P →
  IsLargeShift M b p.shift → ∃ C, ∀ B' z τ, LinearizationBounds M p b κ B' z τ → ∀ y h, z.IsOrthogonalToRange (B'.metric M z.time) τ y h →
    B'.1.positiveFieldCocycle.IsSmoothSection (cokernelSection y h) ∧
    𝒜.EqOnTargets (fun a x => (y a x).snd) (fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (h a)) ∧
    (M z.time).l2NormSq y + (M z.time).l2NormSq h + (M z.time).l2NormSq ((M z.time).localCovariantDeriv z.configuration.potential (cokernelSection y h)) ≤ C * (M z.time).l2NormSq (cokernelSection y h)
def LinearizationTestSectionsConverge : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 B M ι l Bn tn cn B' t' c' S g =>
  ∀ (p : ThickeningChoice 𝒜 r s V) b κ (γ γF : ι → StandardInnerSpace p.numWords) (τ : ι → GaugeFactor r s → ℝ) τ', p.IsAdmissible B → p.extension.IsAdmissible P → IsLargeShift M b p.shift →
  c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections → (∀ᶠ n in (l : Filter ι), LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n)) →
  Tendsto γ l (𝓝 0) → Tendsto γF l (𝓝 0) → Tendsto τ l (𝓝 τ') →
  Tendsto (fun n => (M (tn n)).l2NormSq fun a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a)) l (𝓝 0) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperator ((M t').frame a) (c'.potential a) (c'.matterField a) x = 0) →
  ∀ u' ∈ B'.1.configCocycle.smoothSections, ∀ ξ' : ThickenedTargetSpace 𝒜 V p.numWords, ξ'.1 ∈ B'.1.negativeActionCocycle.smoothSections → ∀ y' ∈ B'.1.equationCocycle.smoothSections, 𝒜.VanishesNear S y' →
  ∀ h' ∈ B'.1.positiveActionCocycle.smoothSections, 𝒜.VanishesNear S h' →
  𝒜.EqOnTargets (StabilizedConfiguration.linearizedFieldEquations (p := p) ⟨t', c', 0, 0⟩ (B'.metric M t') τ' u' ξ') y' →
  𝒜.EqOnTargets (StabilizedConfiguration.linearizedAdjointEquation (p := p) ⟨t', c', 0, 0⟩ (B'.metric M t') u' ξ') h' →
  ∀ yn hn, TendstoVanishingNearSections l S g P.equationFibreAction Bn yn y' → TendstoVanishingNearSections l S g P.positiveAction Bn hn h' → ∀ ε > 0,
    ∀ᶠ n in (l : Filter ι), ∃ u ∈ (Bn n).1.configCocycle.smoothSections, ∃ ξ : ThickenedTargetSpace 𝒜 V p.numWords, ξ.1 ∈ (Bn n).1.negativeActionCocycle.smoothSections ∧
      (M (tn n)).l2NormSq (StabilizedConfiguration.linearizedFieldEquations (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) (τ n) u ξ - yn n) ≤ ε ∧
      (M (tn n)).l2NormSq (StabilizedConfiguration.linearizedAdjointEquation (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) u ξ - hn n) ≤ ε
def LinearizedSurjectivityIsOpen : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 B M ι l Bn tn cn B' t' c' _ _ =>
  ∀ (p : ThickeningChoice 𝒜 r s V) b κ (γ γF : ι → StandardInnerSpace p.numWords) (τ : ι → GaugeFactor r s → ℝ) τ', p.IsAdmissible B → p.extension.IsAdmissible P → IsLargeShift M b p.shift →
  c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections → (∀ᶠ n in (l : Filter ι), LinearizationBounds M p b κ (Bn n) ⟨tn n, cn n, γ n, γF n⟩ (τ n)) →
  Tendsto γ l (𝓝 0) → Tendsto γF l (𝓝 0) → Tendsto τ l (𝓝 τ') →
  Tendsto (fun n => (M (tn n)).l2NormSq fun a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a)) l (𝓝 0) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperator ((M t').frame a) (c'.potential a) (c'.matterField a) x = 0) →
  StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := p) ⟨t', c', 0, 0⟩ (B'.metric M t') τ' →
  ∀ᶠ n in (l : Filter ι), StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := p) ⟨tn n, cn n, γ n, γF n⟩ ((Bn n).metric M (tn n)) (τ n)

def TrueSolutionsCorrespond : Prop := ForallDeformationPathFiniteDimensional fun r s V _ _ _ _ _ _ _ P 𝒜 B _ 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V), p.IsAdmissible B → p.extension.IsAdmissible P →
  ∀ B' : B.EquivalentOffFinite, (∀ t c, p.extension.IsSolution (B'.metric 𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c →
    StabilizedConfiguration.IsSolution (p := p) ⟨t, ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩, 0, 0⟩ (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧
    StabilizedConfiguration.normSq (p := p) ⟨t, ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩, 0, 0⟩ (B'.metric 𝒟.metric) = 0 ∧
    p.extension.blockSqNorms (B'.metric 𝒟.metric t) ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩ = p.extension.blockSqNorms (B'.metric 𝒟.metric t) c ∧
    ((B'.metric 𝒟.metric t).StabilizerActsTrivially ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩ → (B'.metric 𝒟.metric t).StabilizerActsTrivially c)) ∧
  ∀ z : StabilizedConfiguration 𝒜 r s V p.numWords, z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation →
    z.normSq (B'.metric 𝒟.metric) = (𝒟.metric z.time).l2NormSq (fun a => P.chiralOperator ((𝒟.metric z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) + ‖z.spinorParameter‖ ^ 2 + ‖z.curvatureParameter‖ ^ 2 ∧
    0 ≤ (𝒟.metric z.time).l2NormSq (fun a => P.chiralOperator ((𝒟.metric z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) ∧
    (z.normSq (B'.metric 𝒟.metric) ≤ 0 → z.spinorParameter = 0 ∧ z.curvatureParameter = 0 ∧ p.extension.IsSolution (B'.metric 𝒟.metric z.time) (𝒟.coupling z.time) (𝒟.perturbation z.time) z.configuration)
def ExistsFiniteSurjectiveWords : Prop := ForallDeformationPathFiniteDimensional fun r s V _ _ _ _ _ _ _ P 𝒜 B _ 𝒟 => ∀ (E : BlockWeightedExtension V) b m, E.IsAdmissible P → SolutionsAvoidDomainBoundary 𝒟 E →
  IsLargeShift 𝒟.metric b m → ∃ F : List (OperatorWord 𝒜 r s V), (∀ w ∈ F, w.IsAdmissible B) ∧ ∀ (B' : B.EquivalentOffFinite), ∀ t ∈ Icc (0 : ℝ) 1, ∀ c,
    E.IsSolution (B'.metric 𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c → c.matterField ∈ B'.1.positiveActionCocycle.smoothSections → TopologicalChargeGE 𝒟 B' t c.potential →
    (t, E.blockSqNorms (B'.metric 𝒟.metric t) c) ∈ E.domain → 𝒜.IsNormBoundedBy c.matterField b → 𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature c.potential) b →
    (thickeningOfWords E m F).IsBlockwiseSurjective (B'.metric 𝒟.metric t) c ∧ StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ (B'.metric 𝒟.metric t) (𝒟.coupling t)

end MonopoleEquations
