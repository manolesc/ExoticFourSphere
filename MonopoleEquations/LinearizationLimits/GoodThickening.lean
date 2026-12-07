import MonopoleEquations.LinearizationLimits.LinearizedOperators
import MonopoleEquations.BubblingCompactness.BubbleLimitStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def ForallDeformationPathFiniteDimensional (Q : ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜), GaugeEquivalentOffFinite B B → DeformationPath B → Prop) : Prop :=
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜)
    (hB : GaugeEquivalentOffFinite B B) (𝒟 : DeformationPath B), StandingHypotheses 𝒟 → Q r s V X P 𝒜 B hB 𝒟

def HasRootChartsOfGoodRegion : Prop := ForallDeformationPathFiniteDimensional fun _ _ _ _ _ _ _ _ _ _ P _ B _ 𝒟 => ∀ p b ε δ, p.IsAdmissible B → p.extension.IsAdmissible P →
  0 < ε → 0 < δ → NondegenerateOnRegion 𝒟 p b ε δ → HasRegionChartsWithDistBoundedJets 𝒟 p b ε

def ExistsLimitOfBoundedThickenedFamily : Prop := ForallDeformationPathFiniteDimensional fun _ _ _ _ _ _ _ _ _ _ P _ B _ 𝒟 => ∀ p κ, p.IsAdmissible B → p.extension.IsAdmissible P →
  ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) z, BoundedSolutionFamily (l : Filter ι) 𝒟 p κ Bn z →
  ∃ B' t' c' S g m, TendstoModGaugeOffFinite l 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' t' c' S g ∧
    EnergyConcentration l 𝒟.metric (fun n => (z n).time) (fun n => (z n).configuration) t' c' S m ∧ TopologicalChargeGE 𝒟 B' t' c'.potential

def SolutionsBoundedAndFree [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (E : BlockWeightedExtension V) (b : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, E.IsSolution (𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c → (t, E.blockSqNorms (𝒟.metric t) c) ∈ E.domain →
    𝒜.IsNormBoundedBy c.matterField b ∧ 𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature c.potential) b ∧ (𝒟.metric t).StabilizerActsTrivially c

structure IsGoodThickeningOnRegion [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε δ : ℝ) : Prop where
  isAdmissible_and_bounds : p.IsAdmissible B ∧ 0 < p.numWords ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1
  extension_isAdmissible_onRegion : p.extension.IsAdmissible P
  good_region : NondegenerateOnRegion 𝒟 p b ε δ
  exists_closed_domain_thickenedInterval : ∃ Ω' ⊆ p.extension.domain, IsClosed Ω' ∧ ∀ B' z, MemThickenedRegion 𝒟 p b ε B' z → z.time ∈ Icc (-δ) (1 + δ) →
    (z.time, p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) ∈ Ω'
  exists_wordValue_bound : ∃ κ : ℝ, ∀ B' z, MemThickenedRegion 𝒟 p b ε B' z → z.time ∈ Icc (-1 : ℝ) 2 → ∀ i, ∀ w ∈ (p.word i).subwords,
    𝒜.IsNormBoundedBy ((B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration w) κ
  exists_limit : ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords), IsBoundedSolutionFamilyOnUnitInterval l 𝒟 p b Bn z →
    ∃ B' z' S g m, IsSolutionFamilyLimit l 𝒟 p Bn z B' z' S g m
  solutions_bounded_and_free : SolutionsBoundedAndFree 𝒟 p.extension b

def ExistsGoodThickening : Prop := ForallDeformationPathFiniteDimensional fun _ _ V _ _ _ _ _ _ _ P _ _ _ 𝒟 => ∀ E : BlockWeightedExtension V, E.IsAdmissible P → SolutionsAvoidDomainBoundary 𝒟 E →
  ∃ p b ε δ, p.extension = E ∧ IsGoodThickeningOnRegion 𝒟 p b ε δ

end MonopoleEquations
