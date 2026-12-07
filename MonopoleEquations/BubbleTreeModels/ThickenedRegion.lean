import MonopoleEquations.BubbleTreeModels.BubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def ForallDeformationPathWithSetup (Q : ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (X : Type)
    [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜), GaugeEquivalentOffFinite B B → DeformationPath B → Prop) : Prop :=
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜)
    (hB : GaugeEquivalentOffFinite B B) (𝒟 : DeformationPath B), StandingHypotheses 𝒟 → Q r s V X P 𝒜 B hB 𝒟

def ThickeningChoice.finrankSpan (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (p.gaugeDifferentialKernel M c))

def StabilizedConfiguration.gaugeTransform {N : ℕ} {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (z : StabilizedConfiguration 𝒜 r s V N) : StabilizedConfiguration 𝒜 r s V N :=
  ⟨z.time, (M z.time).applyGauge h z.configuration, z.spinorParameter, z.curvatureParameter⟩

def ThickenedTargetSpace.gaugeTransform (P : QuaternionicRepresentation r s V) {N : ℕ} (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (ξ : ThickenedTargetSpace 𝒜 V N) : ThickenedTargetSpace 𝒜 V N :=
  (fun a x => P.groupAction (h a x) (ξ.1 a x), ξ.2)

def StabilizedConfiguration.EqOnTargets {N : ℕ} (z z' : StabilizedConfiguration 𝒜 r s V N) : Prop :=
  z.time = z'.time ∧ 𝒜.EqOnTargets z.configuration.potential z'.configuration.potential ∧ 𝒜.EqOnTargets z.configuration.matterField z'.configuration.matterField ∧ z.spinorParameter = z'.spinorParameter ∧ z.curvatureParameter = z'.curvatureParameter

def IsBundleIsomorphism (B₁ B₂ : LiftedPrincipalBundle P 𝒜) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : Prop :=
  (∀ a, IsSmoothUnitaryOn (h a) (𝒜.chartTarget a)) ∧ ∀ a b, ∀ x ∈ 𝒜.overlap a b,
    h a x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x * h b (𝒜.transition a b x)

structure MemThickenedRegion [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) (B' : B.EquivalentOffFinite)
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) : Prop where
  isSolution : z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation
  matterFieldNormLt : z.MatterFieldNormLt (b + 1)
  norm_selfDualFieldStrength_lt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖selfDualFieldStrength ((𝒟.metric z.time).frame a) (z.configuration.potential a) x‖ < b + 1
  normSq_lt : z.normSq (B'.metric 𝒟.metric) < ε ^ 2
  levelGe : TopologicalChargeGE 𝒟 B' z.time z.configuration.potential
  mem_domain : (z.time, p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) ∈ p.extension.domain

def IteratedFDerivTwoDistBoundedOnCompacts {A W : Type} [PseudoMetricSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W] (D : Set A)
    (U : Set RealFourSpace) (f : A → RealFourSpace → W) : Prop := ∀ L ⊆ U, IsCompact L → ∃ C, ∀ ζ ∈ D, ∀ ζ' ∈ D, ∀ x ∈ L,
  ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (f ζ) x - iteratedFDeriv ℝ j (f ζ') x‖ ≤ C * dist ζ ζ'

def HasRegionChartsWithDistBoundedJets [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) : Prop :=
  ∀ (B₀ : B.EquivalentOffFinite) (z₀ : StabilizedConfiguration 𝒜 r s V p.numWords), MemThickenedRegion 𝒟 p b ε B₀ z₀ → z₀.time ∈ Icc (0 : ℝ) 1 →
  p.extension.numConstraints ≤ p.numWords + p.finrankSpan (B₀.metric 𝒟.metric z₀.time) z₀.configuration ∧ ∃ (k' : ℕ) (D : Set (StandardInnerSpace (1 + p.numWords + p.finrankSpan (B₀.metric 𝒟.metric z₀.time) z₀.configuration - p.extension.numConstraints))) (z : _ → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : _ → Fin k' → ThickenedTargetSpace 𝒜 V p.numWords),
    (∀ ζ ∈ D, MemThickenedRegion 𝒟 p b ε B₀ (z ζ) ∧ p.IsOrthonormalSolutionBasis (B₀.metric 𝒟.metric (z ζ).time) (z ζ).configuration (χ ζ)) ∧
    (∃ C, LipschitzOnWith C (fun ζ => ((z ζ).time, (z ζ).spinorParameter, (z ζ).curvatureParameter, fun i => (χ ζ i).2)) D) ∧
    (∀ a, IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun ζ => (z ζ).configuration.potential a) ∧ IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun ζ => (z ζ).configuration.matterField a) ∧
      ∀ i, IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) fun ζ => (χ ζ i).1 a) ∧
    ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (zn : ι → StabilizedConfiguration 𝒜 r s V p.numWords),
      (∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε (Bn n) (zn n)) →
      TendstoModGaugeOffFinite l 𝒟.metric Bn (fun n => (zn n).time) (fun n => (zn n).configuration) B₀ z₀.time z₀.configuration ∅ (fun _ _ _ => 1) →
      Tendsto (fun n => ((zn n).spinorParameter, (zn n).curvatureParameter)) l (𝓝 (z₀.spinorParameter, z₀.curvatureParameter)) →
      ∀ᶠ n in (l : Filter ι), ∃ ζ ∈ D, ∃ h, IsBundleIsomorphism (Bn n).1 B₀.1 h ∧
        (z ζ).EqOnTargets ((zn n).gaugeTransform ((Bn n).metric 𝒟.metric) h)

structure IsFibredBundleSectionLift [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    (b ε : ℝ) {k : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection k Y) (z : K.chartIndexType → Y → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : K.chartIndexType → Y → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) : Prop where
  memThickenedRegion : ∀ i, ∀ y ∈ (K.chart i).source, MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (z i y) ∧ (z i y).time = K.time y ∧
    p.IsOrthonormalSolutionBasis (𝒟.metric (K.time y)) (z i y).configuration (χ i y) ∧ k + p.extension.numConstraints = p.numWords + p.finrankSpan (𝒟.metric (K.time y)) (z i y).configuration ∧
    ∀ j, K.localSection i y j = ThickeningChoice.spinorParameterInner (𝒟.metric (K.time y)) ((z i y).stabilizedSection 𝒟.metric) (χ i y j)
  gaugeEquivalent_on_overlap : ∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, ∃ h, B.IsGaugeTransformation h ∧
    (z i y).EqOnTargets ((z j y).gaugeTransform 𝒟.metric h) ∧ ∀ a,
      𝒜.EqOnTargets (χ i y a).1 (∑ c, (K.transition i j y).entry a c • ThickenedTargetSpace.gaugeTransform P h (χ j y c)).1 ∧
      (χ i y a).2 = (∑ c, (K.transition i j y).entry a c • χ j y c).2
  continuousWithinAt : ∀ i, ∀ y ∈ (K.chart i).source,
    TendstoModGaugeOffFinite (𝓝[(K.chart i).source] y) 𝒟.metric (fun _ => ⟨B, hB⟩) K.time (fun y' => (z i y').configuration) ⟨B, hB⟩ (K.time y) (z i y).configuration ∅
      (fun _ _ _ => 1) ∧ ∀ a, TendstoSectionsModGauge (𝓝[(K.chart i).source] y) ∅ (fun _ _ _ => (1 : GaugeAmbientAlgebra r s)) (fun _ w => w)
        (fun y' => (χ i y' a).1) (χ i y a).1 ∧ ContinuousWithinAt (fun y' => (χ i y' a).2) (K.chart i).source y
  exists_tendsto_of_normSq_lt : ∀ (l : Ultrafilter (K.chartIndexType × Y)) (c : ℝ), c < ε ^ 2 →
    (∀ᶠ q in (l : Filter (K.chartIndexType × Y)), q.2 ∈ (K.chart q.1).source ∧ K.time q.2 ∈ Icc (0 : ℝ) 1 ∧ ‖K.localSection q.1 q.2‖ ^ 2 ≤ c) →
    ∀ B' z' g m, IsSolutionFamilyLimit (l : Filter (K.chartIndexType × Y)) 𝒟 p (fun _ => ⟨B, hB⟩) (fun q => z q.1 q.2) B' z' ∅ g m →
    ∃ y, Tendsto Prod.snd (l : Filter (K.chartIndexType × Y)) (𝓝 y)

structure IsGoodThickening [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) : Prop where
  isAdmissible_and_pos : p.IsAdmissible B ∧ 0 < p.numWords ∧ 0 < ε ∧ ε ≤ 1
  extension_isAdmissible : p.extension.IsAdmissible P
  exists_closed_domain_unitInterval : ∃ Ω' ⊆ p.extension.domain, IsClosed Ω' ∧ ∀ B' z, MemThickenedRegion 𝒟 p b ε B' z → z.time ∈ Icc (0 : ℝ) 1 →
    (z.time, p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) ∈ Ω'
  bounds_of_memThickenedRegion : ∀ B' z, MemThickenedRegion 𝒟 p b ε B' z → z.time ∈ Icc (0 : ℝ) 1 → z.MatterFieldNormLt b ∧ (B'.metric 𝒟.metric z.time).StabilizerActsTrivially z.configuration ∧
    p.IsBlockwiseSurjective (B'.metric 𝒟.metric z.time) z.configuration ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖selfDualFieldStrength ((𝒟.metric z.time).frame a) (z.configuration.potential a) x‖ ≤ b
  exists_bound_words : ∃ κ : ℝ, ∀ B' z, MemThickenedRegion 𝒟 p b ε B' z → z.time ∈ Icc (0 : ℝ) 1 → ∀ i, ∀ w ∈ (p.word i).subwords, ∀ a,
    ∀ x ∈ 𝒜.chartTarget a, ‖(B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration w a x‖ ≤ κ
  exists_solutionFamilyLimit : ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords), IsBoundedSolutionFamilyOnUnitInterval l 𝒟 p b Bn z →
    ∃ B' z' S g m, IsSolutionFamilyLimit l 𝒟 p Bn z B' z' S g m
  hasRegionChartsWithDistBoundedJets : HasRegionChartsWithDistBoundedJets 𝒟 p b ε

def ExistsBubbleTreeLimit : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ _ 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ),
  IsGoodThickening 𝒟 p b ε → ∃ ε₀ > 0, ∀ (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (c : ℝ) (d : ℕ), c < ε ^ 2 →
    (∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (z n) ∧ (z n).time ∈ Icc (0 : ℝ) 1 ∧ (z n).normSq 𝒟.metric ≤ c ∧
      p.IsOrthonormalSolutionBasis (𝒟.metric (z n).time) (z n).configuration (χ n) ∧ p.finrankSpan (𝒟.metric (z n).time) (z n).configuration = d) →
    ∃ (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
      (lam : Fin T.numVertices → ι → ℝ), T.IsAdmissible 𝒟 ε₀ ∧ T.IsNormalized ∧ MemThickenedRegion 𝒟 p b ε T.bundle T.configuration ∧
      IsSolutionFamilyLimit l 𝒟 p (fun _ => ⟨B, hB⟩) z T.bundle T.configuration S g m ∧ (∀ x, x ∈ S ↔ ∃ v, T.basePoint v = x) ∧
      (T.numVertices ≠ 0 → TopologicalChargeGT 𝒟 T.bundle T.configuration.time T.configuration.configuration.potential) ∧
      p.finrankSpan (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration + ∑ v, (T.bubble v).codiffSelfDualKernelDim ≤ d ∧
      (∀ i, Tendsto (fun n => ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) ((z n).stabilizedSection 𝒟.metric) (χ n i)) l (𝓝 (T.stabilizedSectionCoords 𝒟.metric i))) ∧
      ∀ ch', T.IsChartAssignment ch' → ∃ zv gv, TendstoBubbleTree l hB 𝒟 p z χ (T.changeCharts ch') S g m zv lam gv

structure TwoChartConnection.BasedIsomorphism (v v' : TwoChartConnection r s) (h0 h1 : RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  isSmoothUnitaryOn_chartZero : IsSmoothUnitaryOn h0 univ
  isSmoothUnitaryOn_chartOne : IsSmoothUnitaryOn h1 univ
  chartOne_apply_zero : h1 0 = 1
  clutchingMap_eq : ∀ y, y ≠ 0 → h0 y * v.clutchingMap y = v'.clutchingMap y * h1 (quaternionNegInv y)
  potential_eq : v'.potential = gaugeTransform Frame.flat h0 v.potential
  potentialAtInfinity_eq : v'.potentialAtInfinity = gaugeTransform Frame.flat h1 v.potentialAtInfinity

def TwoChartConnection.IsCentred (v : TwoChartConnection r s) : Prop :=
  (∫ y, v.energyDensity y • y) = 0 ∧ (∫ y, v.energyDensity y * ‖y‖ ^ 2) = v.energy

def TwoChartConnection.HasAxisFieldComponent (v : TwoChartConnection r s) (ρ q : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) : Prop :=
  v.framedAntiSelfDualFieldStrength (EuclideanSpace.single 0 (ρ : ℝ)) a α = q

def TwoChartConnection.IsRotationRegularAt (v : TwoChartConnection r s) (ρ : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) : Prop := ∃ b : Fin 3,
  deriv (fun σ : ℝ => v.framedAntiSelfDualFieldStrength (leftRightMulCLM (NormedSpace.exp (σ • imaginaryUnits b)) 1 (EuclideanSpace.single 0 (ρ : ℝ))) a α) 0 ≠ 0

def TwoChartConnection.IsOrthonormalKernelBasis (v : TwoChartConnection r s) (P : QuaternionicRepresentation r s V) {m : ℕ} (o : Fin m → RealFourSpace → V) : Prop :=
  (∀ i, o i ∈ v.chiralAdjointL2Kernel P) ∧ (∀ i j, (∫ y, ⟪o i y, o j y⟫) = if i = j then 1 else 0) ∧
    ∀ ψ ∈ v.chiralAdjointL2Kernel P, ψ ∈ Submodule.span ℝ (range o)

def TwoChartConnection.HasBoundedDistortionLocalChart (v₀ : TwoChartConnection r s) (P : QuaternionicRepresentation r s V) (Q : TwoChartConnection r s → Prop) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (D : Set (StandardInnerSpace d)) (c : StandardInnerSpace d → TwoChartConnection r s) (o : StandardInnerSpace d → Fin m → RealFourSpace → V),
    Bornology.IsBounded D ∧ (∀ x ∈ D, (c x).IsSmoothAntiSelfDual ∧ (c x).clutchingMap = v₀.clutchingMap ∧ (c x).IsOrthonormalKernelBasis P (o x)) ∧
    IteratedFDerivTwoDistBoundedOnCompacts D univ (fun x => (c x).potential) ∧ IteratedFDerivTwoDistBoundedOnCompacts D univ (fun x => (c x).potentialAtInfinity) ∧
    (∀ i, IteratedFDerivTwoDistBoundedOnCompacts D univ (fun x => o x i)) ∧ (∃ C, LipschitzOnWith C (fun x => (c x).energy) D) ∧
    ∀ (ι : Type) (l : Ultrafilter ι) (v : ι → TwoChartConnection r s), (∀ᶠ n in (l : Filter ι), (v n).IsSmoothAntiSelfDual ∧ Q (v n)) →
      TendstoSmoothLocally l {0}ᶜ (fun n => (v n).clutchingMap) v₀.clutchingMap → TendstoSmoothLocally l univ (fun n => (v n).potential) v₀.potential →
      TendstoSmoothLocally l univ (fun n => (v n).potentialAtInfinity) v₀.potentialAtInfinity →
      ∀ᶠ n in (l : Filter ι), ∃ x ∈ D, ∃ h0 h1, (v n).BasedIsomorphism (c x) h0 h1

def CentredConnectionChartsExist : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ v₀ : TwoChartConnection r s, v₀.IsSmoothAntiSelfDual → 0 < v₀.energy → v₀.IsCentred →
  (∃ d, d + 5 ≤ v₀.codiffSelfDualKernelDim ∧ v₀.HasBoundedDistortionLocalChart P TwoChartConnection.IsCentred d) ∧
  ∀ (ρ q : ℚ) a α, 0 < ρ → v₀.HasAxisFieldComponent ρ q a α → v₀.IsRotationRegularAt ρ a α →
    ∃ d, d + 6 ≤ v₀.codiffSelfDualKernelDim ∧ v₀.HasBoundedDistortionLocalChart P (fun v => v.IsCentred ∧ v.HasAxisFieldComponent ρ q a α) d

def ZeroEnergyConnectionTrivial : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual → v.energy = 0 →
  (∃ h0 h1, v.BasedIsomorphism ⟨fun _ => 1, 0, 0⟩ h0 h1) ∧ v.chiralAdjointL2Kernel P = {0} ∧ v.codiffSelfDualL2Kernel = {0}

def SimilaritySymmetriesFinite : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → 0 < v.energy →
  {w : RealFourSpace × ℝ × ℍ | 0 < w.2.1 ∧ ‖w.2.2‖ = 1 ∧ ∃ h : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn h univ ∧
    (∀ y, v.potential y = gaugeTransform Frame.flat h
      (pullbackPotential v.potential (fun y => w.1 + w.2.1 • leftRightMulCLM w.2.2 1 y) fun _ => w.2.1 • leftRightMulCLM w.2.2 1) y) ∧
    ∀ θ, ‖θ‖ = 1 → v.transportFromInfinity 0 θ = h 0 * v.transportFromInfinity w.1 (leftRightMulCLM w.2.2 1 θ)}.Finite

def TwoChartConnectionProperties : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual →
  (∃ C, ∀ y, v.energyDensity y ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 4) ∧ Continuous v.energyDensity ∧
  FiniteDimensional ℝ (Submodule.span ℝ v.codiffSelfDualL2Kernel) ∧ (∃ (m : ℕ) (o : Fin m → RealFourSpace → V), v.IsOrthonormalKernelBasis P o) ∧
  (∀ ψ ∈ v.chiralAdjointL2Kernel P, ∃ C, ∀ y, ‖ψ y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 3) ∧
  ContinuousOn (fun w : RealFourSpace × RealFourSpace => v.transportFromInfinity w.1 w.2) (univ ×ˢ sphere 0 1) ∧
  (∀ Y θ, ‖θ‖ = 1 → v.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s) ∧ Tendsto (fun R : ℝ =>
    segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ)) atTop (𝓝 (v.transportFromInfinity Y θ))) ∧
  (∀ v' h0 h1, v.BasedIsomorphism v' h0 h1 → v'.IsSmoothAntiSelfDual → (∀ Y θ, ‖θ‖ = 1 → v'.transportFromInfinity Y θ = h0 Y * v.transportFromInfinity Y θ) ∧
    v'.energyDensity = v.energyDensity ∧ v'.codiffSelfDualKernelDim = v.codiffSelfDualKernelDim ∧ ∀ ψ, ψ ∈ v.chiralAdjointL2Kernel P ↔ (fun y => P.groupAction (h0 y) (ψ y)) ∈ v'.chiralAdjointL2Kernel P) ∧
  (0 < v.energy → ∃ (h : ℍ) (ρ q : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), ‖h‖ = 1 ∧ 0 < ρ ∧
    v.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 (EuclideanSpace.single 0 (ρ : ℝ))) a α = q ∧ ∃ b : Fin 3, deriv (fun σ : ℝ =>
      v.framedAntiSelfDualFieldStrength (leftRightMulCLM (h * NormedSpace.exp (σ • imaginaryUnits b)) 1 (EuclideanSpace.single 0 (ρ : ℝ))) a α) 0 ≠ 0)

def TransportFromInfinityLocallyBounded : Prop := ∀ (r s d : ℕ) (D : Set (StandardInnerSpace d)) (c : StandardInnerSpace d → TwoChartConnection r s) (g : RealFourSpace → GaugeAmbientAlgebra r s),
  Bornology.IsBounded D → (∀ x ∈ D, (c x).IsSmoothAntiSelfDual ∧ (c x).clutchingMap = g) → IteratedFDerivTwoDistBoundedOnCompacts D univ (fun x => (c x).potential) → IteratedFDerivTwoDistBoundedOnCompacts D univ (fun x => (c x).potentialAtInfinity) →
  ∀ R : ℝ, ∃ C, ∀ x ∈ D, ∀ x' ∈ D, ∀ Y ∈ closedBall (0 : RealFourSpace) R, ∀ θ ∈ sphere (0 : RealFourSpace) 1, ∀ θ' ∈ sphere (0 : RealFourSpace) 1,
    ‖(c x).transportFromInfinity Y θ - (c x').transportFromInfinity Y θ'‖ ≤ C * (dist x x' + dist θ θ')

def SegmentTransportProperties : Prop := ∀ (r s : ℕ) (U : Set RealFourSpace) (A : GaugePotential r s), IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ A U →
  (∀ x ∈ U, ∀ y ∈ U, segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s) ∧ segmentParallelTransport A y x = star (segmentParallelTransport A x y) ∧ segmentParallelTransport A x x = 1 ∧
    ∀ w ∈ segment ℝ x y, segmentParallelTransport A x y = segmentParallelTransport A w y * segmentParallelTransport A x w) ∧
  ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport A w.1 w.2) (U ×ˢ U) ∧
  (∀ x ∈ U, ∀ u : RealFourSpace, HasLineDerivAt ℝ (segmentParallelTransport A x) (-InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, u m • A x m)) x u) ∧
  ∀ (A' : GaugePotential r s) (x y : RealFourSpace), ContinuousOn A (segment ℝ x y) → ContinuousOn A' (segment ℝ x y) →
    (‖segmentParallelTransport A x y - segmentParallelTransport A' x y‖ ≤ 2 * ∫ σ in (0 : ℝ)..1,
      ‖y - x‖ * ‖A (x + σ • (y - x)) - A' (x + σ • (y - x))‖) ∧
    ∀ (O : Set RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s), IsOpen O → segment ℝ x y ⊆ O → IsSmoothUnitaryOn g O →
      segmentParallelTransport (gaugeTransform Frame.flat g A') x y = g y * segmentParallelTransport A' x y * star (g x)

end MonopoleEquations
