import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def similarityMap (w : RealFourSpace × ℝ × ℍ) (y : RealFourSpace) : RealFourSpace := w.1 + w.2.1 • leftRightMulCLM w.2.2 1 y
namespace BubbleTree
variable {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ}
structure IsIsomorphism (M : ℝ → CompatibleMetric B) (T T' : BubbleTree B N k) (β : Fin T.numVertices ≃ Fin T'.numVertices) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (w : Fin T.numVertices → RealFourSpace × ℝ × ℍ) (u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  isBundleIsomorphism : IsBundleIsomorphism T'.bundle.1 T.bundle.1 h
  configuration_eqOnTargets_gaugeTransform : T.configuration.EqOnTargets (T'.configuration.gaugeTransform (T'.bundle.metric M) h)
  parent_apply_eq_map : ∀ v, T'.parent (β v) = (T.parent v).map β
  basePoint_chartIndex_spinFrame_eq : ∀ v, T'.basePoint (β v) = T.basePoint v ∧ T'.chartIndex (β v) = T.chartIndex v ∧ (T'.spinFrame (β v)).2 = (T.spinFrame v).2
  scale_pos_norm_eq_one_unitary : ∀ v, 0 < (w v).2.1 ∧ ‖(w v).2.2‖ = 1 ∧ IsSmoothUnitaryOn (u v) univ
  attachingPoint_eq_similarity : ∀ c v, T.parent c = some v → T'.attachingPoint (β c) = similarityMap (w v) (T.attachingPoint c)
  potential_eq_gaugeTransform_flat : ∀ v y, (T.bubble v).potential y = gaugeTransform Frame.flat (u v)
    (pullbackPotential (T'.bubble (β v)).potential (similarityMap (w v)) fun _ => (w v).2.1 • leftRightMulCLM (w v).2.2 1) y
  transportFromInfinity_eq : ∀ v Y θ, ‖θ‖ = 1 → (T.bubble v).transportFromInfinity Y θ * star (T.gaugeIdentification v) *
      ((T.parent v).map fun q => u q (T.attachingPoint v)).getD (h (T.chartIndex v) (T.attachingPoint v)) =
    u v Y * (T'.bubble (β v)).transportFromInfinity (similarityMap (w v) Y) (leftRightMulCLM (w v).2.2 1 θ) * star (T'.gaugeIdentification (β v))
def FramesCorrespond (T T' : BubbleTree B N k) (β : Fin T.numVertices ≃ Fin T'.numVertices) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (w : Fin T.numVertices → RealFourSpace × ℝ × ℍ) (u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) : Prop :=
  ∀ i, 𝒜.EqOnTargets (T.baseComponent i).1 (ThickenedTargetSpace.gaugeTransform P h (T'.baseComponent i)).1 ∧ (T.baseComponent i).2 = (T'.baseComponent i).2 ∧
    ∀ v y, T.bubbleComponent i v y = (w v).2.1 ^ 2 • P.groupAction (u v y) (T'.bubbleComponent i (β v) (similarityMap (w v) y))
def changeFrame (T : BubbleTree B N k) (g : StandardInnerSpaceEnd k) : BubbleTree B N k :=
  { T with baseComponent := fun i => ∑ j, g.entry i j • T.baseComponent j, bubbleComponent := fun i v => ∑ j, g.entry i j • T.bubbleComponent j v }
def toShape (T : BubbleTree B N k) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ) : BubbleTreeShape 𝒜 := ⟨T.numVertices, T.parent, ch, R⟩
end BubbleTree

def ExistsInvariantMeasuresAndCutoffs : Prop := (∀ r s, Nonempty (InvariantProbabilityMeasures r s) ∧ CompactSpace (GaugeGroup r s) ∧
    SecondCountableTopology (GaugeGroup r s)) ∧
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X),
    Nonempty (ChartCutoffs 𝒜)
def TransportFromInfinityBasePointChange : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → ∀ Y Y₀ θ : RealFourSpace, ‖θ‖ = 1 → Tendsto (fun R : ℝ =>
  segmentParallelTransport v.potential (Y + R • θ) Y * segmentParallelTransport v.potential (Y₀ + R • θ) (Y + R • θ) * segmentParallelTransport v.potential Y₀ (Y₀ + R • θ)) atTop
    (𝓝 (v.transportFromInfinity Y θ * star (v.transportFromInfinity Y₀ θ)))
def ThickeningSpaceGaugeNaturality : Prop := ForallDeformationPathWithSetup fun r s V _ _ _ _ _ _ P 𝒜 B _ 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V), p.IsAdmissible B →
  ∀ (B₁ B₂ : B.EquivalentOffFinite) (z₁ z₂ : StabilizedConfiguration 𝒜 r s V p.numWords) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)), IsBundleIsomorphism B₁.1 B₂.1 h →
  (B₁.metric 𝒟.metric z₁.time).IsSmoothConfiguration z₁.configuration → z₁.configuration.matterField ∈ B₁.1.positiveActionCocycle.smoothSections → z₂.configuration.matterField ∈ B₂.1.positiveActionCocycle.smoothSections →
  z₂.EqOnTargets (z₁.gaugeTransform (B₁.metric 𝒟.metric) h) →
  (∀ ξ ∈ p.chiralAdjointSolutionSet (B₁.metric 𝒟.metric z₁.time) z₁.configuration, (𝒜.indicatorTarget (ThickenedTargetSpace.gaugeTransform P h ξ).1, ξ.2) ∈ p.chiralAdjointSolutionSet (B₂.metric 𝒟.metric z₂.time) z₂.configuration) ∧
  (∀ ξ ∈ p.chiralAdjointSolutionSet (B₂.metric 𝒟.metric z₂.time) z₂.configuration, ∃ ξ' ∈ p.chiralAdjointSolutionSet (B₁.metric 𝒟.metric z₁.time) z₁.configuration,
    ξ = (𝒜.indicatorTarget (ThickenedTargetSpace.gaugeTransform P h ξ').1, ξ'.2)) ∧
  (z₁.IsSolution (B₁.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation → z₁.stabilizedSection (B₁.metric 𝒟.metric) ∈ p.chiralAdjointSolutionSet (B₁.metric 𝒟.metric z₁.time) z₁.configuration ∧
    (z₁.normSq (B₁.metric 𝒟.metric) = 0 → p.extension.IsSolution (B₁.metric 𝒟.metric z₁.time) (𝒟.coupling z₁.time) (𝒟.perturbation z₁.time) z₁.configuration))
def TwoChartConnection.rotateAndReframe (v : TwoChartConnection r s) (h : ℍ) (c : GaugeAmbientAlgebra r s) : TwoChartConnection r s :=
  ⟨fun y => v.clutchingMap (leftRightMulCLM h 1 y) * star c, pullbackPotential v.potential (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1,
    gaugeTransform Frame.flat (fun _ => c) (pullbackPotential v.potentialAtInfinity (leftRightMulCLM 1 h) fun _ => leftRightMulCLM 1 h)⟩
def RotateAndReframeInvariance : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s) (h : ℍ) (c : GaugeAmbientAlgebra r s), v.IsSmoothAntiSelfDual → ‖h‖ = 1 → c ∈ unitary (GaugeAmbientAlgebra r s) →
  (v.rotateAndReframe h c).IsSmoothAntiSelfDual ∧ (∀ y, (v.rotateAndReframe h c).energyDensity y = v.energyDensity (leftRightMulCLM h 1 y)) ∧ (v.rotateAndReframe h c).energy = v.energy ∧
  (v.IsCentred → (v.rotateAndReframe h c).IsCentred) ∧ (v.rotateAndReframe h c).codiffSelfDualKernelDim = v.codiffSelfDualKernelDim ∧
  (∀ Y θ, ‖θ‖ = 1 → (v.rotateAndReframe h c).transportFromInfinity Y θ = v.transportFromInfinity (leftRightMulCLM h 1 Y) (leftRightMulCLM h 1 θ) * star c) ∧
  (∀ y, y ≠ 0 → (v.rotateAndReframe h 1).framedAntiSelfDualFieldStrength y = v.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 y)) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V), P.IsQuaternionicUnitary →
    ∀ ψ, ψ ∈ v.chiralAdjointL2Kernel P ↔ (fun y => ψ (leftRightMulCLM h 1 y)) ∈ (v.rotateAndReframe h c).chiralAdjointL2Kernel P
def MomentFunctionalIsoInvariance : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ (T T' : BubbleTree B p.numWords k) β h w u, T.IsAdmissible 𝒟 ε₀ → T'.IsAdmissible 𝒟 ε₀ →
  BubbleTree.IsIsomorphism 𝒟.metric T T' β h w u → BubbleTree.FramesCorrespond (P := P) T T' β h w u →
  T.stabilizedSectionCoords 𝒟.metric = T'.stabilizedSectionCoords 𝒟.metric ∧ ∀ α, T.momentFunctional 𝒟.metric C H ε₀ α = T'.momentFunctional 𝒟.metric C H ε₀ α
def MomentFunctionalEquivariance : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ → ∀ g ∈ unitary (StandardInnerSpaceEnd k),
  (T.changeFrame g).IsAdmissible 𝒟 ε₀ ∧ (T.changeFrame g).stabilizedSectionCoords 𝒟.metric = g (T.stabilizedSectionCoords 𝒟.metric) ∧
  (∀ α, (T.changeFrame g).momentFunctional 𝒟.metric C H ε₀ α = MomentSpaceUpToOrder.act g (T.momentFunctional 𝒟.metric C H ε₀ α)) ∧
  ∀ (χ0 : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (χv : Fin k → Fin T.numVertices → RealFourSpace → V),
    BubbleTree.IsAdmissible (p := p) { T with baseComponent := χ0, bubbleComponent := χv } 𝒟 ε₀ →
    ∃ g ∈ unitary (StandardInnerSpaceEnd k), T.changeFrame g = { T with baseComponent := χ0, bubbleComponent := χv }
def SampleEqualityFromAutomorphism : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ → ∀ ch R, T.IsChartAssignment ch → 1 ≤ R →
  ∀ (θ₀ θ : (T.toShape ch R).ParameterSpace r s) as, (∀ i, 0 < (θ₀.2 i).2.1) → (∀ i, 0 < (θ.2 i).2.1) →
  T.weightDensity 𝒟.metric C (T.toShape ch R) some θ₀ ε₀ ≠ 0 →
  θ ∈ closure {θ : (T.toShape ch R).ParameterSpace r s | (∀ i, 0 < (θ.2 i).2.1) ∧ T.weightDensity 𝒟.metric C (T.toShape ch R) as θ ε₀ ≠ 0} →
  (∀ c : FrameInvariantCoordinate (T.toShape ch R) r s V, c.IsAdmissible →
    T.evalCoordinate 𝒟.metric C (T.toShape ch R) as θ c = T.evalCoordinate 𝒟.metric C (T.toShape ch R) some θ₀ c) →
  ∃ β h w u, BubbleTree.IsIsomorphism 𝒟.metric (T.changeCharts ch) (T.changeCharts ch) β h w u ∧
    ∀ (χ0 : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (χv : Fin k → Fin T.numVertices → RealFourSpace → V),
      BubbleTree.FramesCorrespond (P := P) (BubbleTree.changeCharts (p := p) { T with baseComponent := χ0, bubbleComponent := χv } ch) (T.changeCharts ch) β h w u →
      ∀ j (c : LinearCoordinate (T.toShape ch R) V p.numWords), T.evalSampleFunctional 𝒟.metric C (T.toShape ch R) as θ j c =
        BubbleTree.evalSampleFunctional { T with baseComponent := χ0, bubbleComponent := χv } 𝒟.metric C (T.toShape ch R) some θ₀ j c
def AutomorphismActionFinite : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ →
  (T.bundle.metric 𝒟.metric T.configuration.time).StabilizerActsTrivially T.configuration.configuration →
  ∃ Γ : Finset (StandardInnerSpaceEnd k), (∀ g ∈ Γ, g ∈ unitary (StandardInnerSpaceEnd k)) ∧ ∀ β h w u, BubbleTree.IsIsomorphism 𝒟.metric T T β h w u →
    ∃ g ∈ Γ, BubbleTree.FramesCorrespond (P := P) (T.changeFrame g) T β h w u
def ChangeChartsAdmissible : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ → ∀ ch, T.IsChartAssignment ch →
  (T.changeCharts ch).IsAdmissible 𝒟 ε₀
def ExistsNonzeroWeightInjectiveSamples : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ → ∃ ch R, T.IsChartAssignment ch ∧ 1 ≤ R ∧
  ∃ θ₀ : (T.toShape ch R).ParameterSpace r s, (∀ i, 0 < (θ₀.2 i).2.1) ∧ T.weightDensity 𝒟.metric C (T.toShape ch R) some θ₀ ε₀ ≠ 0 ∧
    ∃ (L : ℕ) (col : Fin L → LinearCoordinate (T.toShape ch R) V p.numWords), (∀ l, (col l).IsAdmissible) ∧ ∀ c : Fin k → ℝ,
      (∀ l, ∑ j, c j * T.evalSampleFunctional 𝒟.metric C (T.toShape ch R) some θ₀ j (col l) = 0) → c = 0
def ExistsFreeMomentFunctional : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ →
  (T.bundle.metric 𝒟.metric T.configuration.time).StabilizerActsTrivially T.configuration.configuration →
  ∃ α : MomentFunctionalIndex 𝒜 r s V p.numWords, ∀ R : OrthogonalRep k (MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder), (∀ g, R.toFun g = MomentSpaceUpToOrder.act g) →
    R.HasDiscreteStabilizer (T.momentFunctional 𝒟.metric C H ε₀ α)

def SmoothConvergenceSecondCountable : Prop := ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (U : Set RealFourSpace), IsOpen U → ∃ τ : TopologicalSpace {f : RealFourSpace → W // ContDiffOn ℝ ∞ f U},
    @SecondCountableTopology _ τ ∧ ∀ (ι : Type) (l : Filter ι) (f : ι → {f : RealFourSpace → W // ContDiffOn ℝ ∞ f U})
      (g : {f : RealFourSpace → W // ContDiffOn ℝ ∞ f U}), Tendsto f l (@nhds _ τ g) → TendstoSmoothLocally l U (fun n => (f n).1) g.1
def CountableBaseChartCover : Prop := ForallDeformationPathWithSetup fun r s V _ _ _ _ _ _ _ 𝒜 B _ 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ),
  IsGoodThickening 𝒟 p b ε → ∀ d : ℕ, ∃ (I : Type) (_ : Countable I) (B₀ : I → B.EquivalentOffFinite) (k' : I → ℕ)
    (D : I → Set (StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints))) (z : I → StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints) → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : ∀ i, StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints) → Fin (k' i) → ThickenedTargetSpace 𝒜 V p.numWords),
    (∀ i, (∀ ζ ∈ D i, MemThickenedRegion 𝒟 p b ε (B₀ i) (z i ζ) ∧
        p.IsOrthonormalSolutionBasis ((B₀ i).metric 𝒟.metric (z i ζ).time) (z i ζ).configuration (χ i ζ)) ∧
      (∃ C, LipschitzOnWith C (fun ζ => ((z i ζ).time, (z i ζ).spinorParameter, (z i ζ).curvatureParameter, fun j => (χ i ζ j).2)) (D i)) ∧
      ∀ a, IteratedFDerivTwoDistBoundedOnCompacts (D i) (𝒜.chartTarget a) (fun ζ => (z i ζ).configuration.potential a) ∧ IteratedFDerivTwoDistBoundedOnCompacts (D i) (𝒜.chartTarget a) (fun ζ => (z i ζ).configuration.matterField a) ∧
        ∀ j, IteratedFDerivTwoDistBoundedOnCompacts (D i) (𝒜.chartTarget a) fun ζ => (χ i ζ j).1 a) ∧
    ∀ (B' : B.EquivalentOffFinite) (y : StabilizedConfiguration 𝒜 r s V p.numWords), MemThickenedRegion 𝒟 p b ε B' y → y.time ∈ Icc (0 : ℝ) 1 →
      p.finrankSpan (B'.metric 𝒟.metric y.time) y.configuration = d →
      p.extension.numConstraints ≤ p.numWords + d ∧ ∃ i, ∃ ζ ∈ D i, ∃ h, IsBundleIsomorphism B'.1 (B₀ i).1 h ∧ (z i ζ).EqOnTargets (y.gaugeTransform (B'.metric 𝒟.metric) h)
def BubbleCountableDistControlledCover (P : QuaternionicRepresentation r s V) (Q : TwoChartConnection r s → Prop) (d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Countable I) (m : I → ℕ) (g : I → RealFourSpace → GaugeAmbientAlgebra r s) (D : I → Set (StandardInnerSpace d))
    (c : I → StandardInnerSpace d → TwoChartConnection r s) (o : ∀ i, StandardInnerSpace d → Fin (m i) → RealFourSpace → V),
    (∀ i, (∀ x ∈ D i, (c i x).IsSmoothAntiSelfDual ∧ (c i x).clutchingMap = g i ∧ (c i x).IsOrthonormalKernelBasis P (o i x)) ∧
      IteratedFDerivTwoDistBoundedOnCompacts (D i) univ (fun x => (c i x).potential) ∧ IteratedFDerivTwoDistBoundedOnCompacts (D i) univ (fun x => (c i x).potentialAtInfinity) ∧
      (∀ j, IteratedFDerivTwoDistBoundedOnCompacts (D i) univ fun x => o i x j) ∧ ∃ C, LipschitzOnWith C (fun x => (c i x).energy) (D i)) ∧
    ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual → Q v → ∃ i, ∃ x ∈ D i, ∃ h0 h1, v.BasedIsomorphism (c i x) h0 h1
def ExistsBubbleCountableCovers : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ j : ℕ,
  BubbleCountableDistControlledCover P (fun v => 0 < v.energy ∧ v.IsCentred ∧ v.codiffSelfDualKernelDim = j + 5) j ∧
  BubbleCountableDistControlledCover P (fun v => 0 < v.energy ∧ v.IsCentred ∧ v.codiffSelfDualKernelDim = j + 6 ∧
    ∃ (ρ q : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), 0 < ρ ∧ v.HasAxisFieldComponent ρ q a α ∧ v.IsRotationRegularAt ρ a α) j
structure DistControlledTreeFamily {B : LiftedPrincipalBundle P 𝒜} {N k d : ℕ} (D : Set (StandardInnerSpace d)) (B₀ : B.EquivalentOffFinite) (n : ℕ) (par : Fin n → Option (Fin n))
    (ch : Fin n → Fin 𝒜.numCharts) (g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V N) (pt : StandardInnerSpace d → Fin n → X)
    (att : StandardInnerSpace d → Fin n → RealFourSpace) (vx : StandardInnerSpace d → Fin n → TwoChartConnection r s) (χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V N)
    (χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V) : Prop where
  exists_dist_le_mul_dist_finiteData : ∃ C, LipschitzOnWith C (fun x => ((z x).time, (z x).spinorParameter, (z x).curvatureParameter, fun j => (χ0 x j).2, att x,
    fun v => (vx x v).energy)) D
  base_iteratedFDerivTwoDistBounded : ∀ a, IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun x => (z x).configuration.potential a) ∧ IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun x => (z x).configuration.matterField a) ∧
    ∀ j, IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) fun x => (χ0 x j).1 a
  bubble_iteratedFDerivTwoDistBounded : ∀ v, (∀ x ∈ D, (vx x v).clutchingMap = g v) ∧ IteratedFDerivTwoDistBoundedOnCompacts D univ (fun x => (vx x v).potential) ∧
    IteratedFDerivTwoDistBoundedOnCompacts D univ (fun x => (vx x v).potentialAtInfinity) ∧ ∀ j, IteratedFDerivTwoDistBoundedOnCompacts D univ fun x => χv x j v
def MomentFunctionalLocallyDistControlled : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ →
  ∀ (d : ℕ) (D : Set (StandardInnerSpace d)) (B₀ : B.EquivalentOffFinite) (n : ℕ) par ch g z pt att vx χ0 χv,
  DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv →
  let T : StandardInnerSpace d → BubbleTree B p.numWords k := fun x =>
    ⟨B₀, z x, n, par, pt x, ch, fun _ => (1, 1), att x, vx x, fun _ => 1, χ0 x, χv x⟩
  (∀ x ∈ D, (T x).IsAdmissible 𝒟 ε₀) → ∀ x ∈ D,
    (∃ L, ∃ U ∈ 𝓝[D] x, LipschitzOnWith L (fun y => (T y).stabilizedSectionCoords 𝒟.metric) U) ∧
    ∀ α, ∃ L, ∃ U ∈ 𝓝[D] x, LipschitzOnWith L (fun y => (T y).momentFunctional 𝒟.metric C H ε₀ α) U
structure IsLimitTree [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε ε₀ : ℝ) {k : ℕ}
    (T : BubbleTree B p.numWords k) : Prop where
  isAdmissible : T.IsAdmissible 𝒟 ε₀
  time_mem_Icc : T.configuration.time ∈ Icc (0 : ℝ) 1
  isNormal : T.IsNormalized
  memThickenedRegion : MemThickenedRegion 𝒟 p b ε T.bundle T.configuration
  numVertices_ne_zero : T.numVertices ≠ 0
  level_gt : TopologicalChargeGT 𝒟 T.bundle T.configuration.time T.configuration.configuration.potential
  dim_sum_le : p.numWords + p.finrankSpan (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration + ∑ v, (T.bubble v).codiffSelfDualKernelDim ≤ k + p.extension.numConstraints
def CountableDistControlledTreeCover : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s), 0 < ε₀ → ∀ b ε, IsGoodThickening 𝒟 p b ε →
  ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (A : ∀ i, Set (StandardInnerSpace (d i))) (T : ∀ i, StandardInnerSpace (d i) → BubbleTree B p.numWords k),
    (∀ i, d i < k ∧ ∀ x ∈ A i, (∃ L, ∃ U ∈ 𝓝[A i] x, LipschitzOnWith L (fun y => (T i y).stabilizedSectionCoords 𝒟.metric) U) ∧
      ∀ α, ∃ L, ∃ U ∈ 𝓝[A i] x, LipschitzOnWith L (fun y => (T i y).momentFunctional 𝒟.metric C H ε₀ α) U) ∧
    ∀ T' : BubbleTree B p.numWords k, IsLimitTree 𝒟 p b ε ε₀ T' → ∃ i, ∃ x ∈ A i, ∃ g ∈ unitary (StandardInnerSpaceEnd k),
      T'.stabilizedSectionCoords 𝒟.metric = g ((T i x).stabilizedSectionCoords 𝒟.metric) ∧
      ∀ α, T'.momentFunctional 𝒟.metric C H ε₀ α = MomentSpaceUpToOrder.act g ((T i x).momentFunctional 𝒟.metric C H ε₀ α)
def ExistsMomentEndData : Prop := ForallDeformationPathWithSetup fun r s V _ _ _ _ _ _ _ 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ),
  IsGoodThickening 𝒟 p b ε → NoSolutionOfHigherCharge 𝒟 p.extension 0 → NoSolutionOfHigherCharge 𝒟 p.extension 1 → ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
    (K : FibredBundleSection k Y) z χ, IsFibredBundleSectionLift hB 𝒟 p b ε K z χ →
  ∃ (L J : MomentFunctionalIndex 𝒜 r s V p.numWords → ℕ) (R : ∀ α, OrthogonalRep k (MomentSpaceUpToOrder k (L α) (J α)))
    (ι : ∀ α, K.chartIndexType → Y → MomentSpaceUpToOrder k (L α) (J α)) (ε' : ℝ) (Λ : Set (ℝ × StandardInnerSpace k × ∀ α, MomentSpaceUpToOrder k (L α) (J α))),
    EndConditions K (MomentFunctionalIndex 𝒜 r s V p.numWords) (fun α => MomentSpaceUpToOrder k (L α) (J α)) R ι ε' Λ

end MonopoleEquations
