import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.BubbleTreeModels.DegreeAtEndpoints
import MonopoleEquations.APrioriEstimates.ExoticSmoothStructureComparisonPath
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

def JointRepresentationAlgebraThreeBlock : Prop := ∃ ι₁ ρ₁ ι₂ ρ₂ ι' ρ', IsJointRepresentation bifundamentalTwoDoubletRep twoScalarBlockProjections bifundamentalDoubletFirstRep ![0, 1] ι₁ ρ₁ bifundamentalDoubletSecondRep ![0, 2] ι₂ ρ₂ ∧
  IsSplitWithCircleFactor bifundamentalTwoDoubletRep bifundamentalDoubletFirstRep ![0, 1] ι₁ ρ₁ jointSecondDoubletRep ι' ρ' 2 ∧ ι' ∘L ρ' = twoScalarBlockProjections 2 ∧ ρ₁ ∘L twoScalarBlockProjections 1 ∘L ι₁ = QuaternionInnerProductSpace.projInr ∧
  (∀ v, QuaternionInnerProductSpace.projInr (ρ₁ v) = ρ₁ (twoScalarBlockProjections 1 v) ∧ QuaternionInnerProductSpace.projInl (ρ₁ v) = ρ₁ (twoScalarBlockProjections 0 v)) ∧
  (∀ v i m, bifundamentalTwoDoubletRep.momentMap (twoScalarBlockProjections 1 v) i (.inl (1, m)) = 0 ∧ bifundamentalTwoDoubletRep.momentMap (twoScalarBlockProjections 2 v) i (.inl (0, m)) = 0) ∧
  (∀ v i m, bifundamentalDoubletFirstRep.momentMap (QuaternionInnerProductSpace.projInr v) i (.inl (1, m)) = 0) ∧
  bifundamentalTwoDoubletRep.IsUnitChargeBlock 0 (twoScalarBlockProjections 0) ∧ bifundamentalTwoDoubletRep.IsUnitChargeBlock 1 (twoScalarBlockProjections 1) ∧ bifundamentalTwoDoubletRep.IsUnitChargeBlock 2 (twoScalarBlockProjections 2) ∧
  bifundamentalTwoDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1], 1)) ∧ jointSecondDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1], 1))

def JointRepresentationAlgebraTwoBlock : Prop := ∃ ι₁ ρ₁ ι₂ ρ₂ ι' ρ', IsJointRepresentation bifundamentalTrifundamentalDoubletRep connectionBlockProjections bifundamentalTrifundamentalRep ![0] ι₁ ρ₁ doubletTrifundamentalRep ![1] ι₂ ρ₂ ∧
  IsSplitWithCircleFactor bifundamentalTrifundamentalDoubletRep bifundamentalTrifundamentalRep ![0] ι₁ ρ₁ jointTrifundamentalDoubletRep ι' ρ' 1 ∧ ι' ∘L ρ' = connectionBlockProjections 2 ∧ ρ₁ ∘L connectionBlockProjections 1 ∘L ι₁ = QuaternionInnerProductSpace.projInl ∧
  (∀ v, QuaternionInnerProductSpace.projInl (ρ₁ v) = ρ₁ (connectionBlockProjections 1 v) ∧ QuaternionInnerProductSpace.projInr (ρ₁ v) = ρ₁ (connectionBlockProjections 0 v)) ∧
  (∀ v i m, bifundamentalTrifundamentalDoubletRep.momentMap (connectionBlockProjections 1 v) i (.inl (2, m)) = 0 ∧ bifundamentalTrifundamentalDoubletRep.momentMap (connectionBlockProjections 2 v) i (.inl (2, m)) = 0) ∧
  (∀ v i m, bifundamentalTrifundamentalRep.momentMap (QuaternionInnerProductSpace.projInl v) i (.inl (2, m)) = 0) ∧
  bifundamentalTrifundamentalDoubletRep.IsUnitChargeBlock 0 (connectionBlockProjections 1) ∧ bifundamentalTrifundamentalDoubletRep.IsUnitChargeBlock 1 (connectionBlockProjections 2) ∧
  bifundamentalTrifundamentalDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1, -1], 1)) ∧ jointTrifundamentalDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1, -1], 1))

def BifundamentalRepsPreserveSpinorOrientation : Prop := bifundamentalTwoDoubletRep.PreservesSpinorOrientation ∧ bifundamentalTrifundamentalDoubletRep.PreservesSpinorOrientation

def InterpolationExtensionCompatible : Prop := ∀ (r s s₁ s₂ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (V₂ : Type) [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂],
  ∀ (P : QuaternionicRepresentation r s V) π (P₁ : QuaternionicRepresentation r s₁ V₁) σ₁ ι₁ ρ₁
  (P₂ : QuaternionicRepresentation r s₂ V₂) σ₂ ι₂ ρ₂, IsJointRepresentation P π P₁ σ₁ ι₁ ρ₁ P₂ σ₂ ι₂ ρ₂ → ∀ (f : InterpolationProfile) Ω, IsOpen Ω → (f.toBlockWeightedExtension π Ω).IsAdmissible P

def InterpolationSolutionsRescaleAndRestrict : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (π : Fin 3 → V →L[ℝ] V) (f : InterpolationProfile) Ω (B : LiftedPrincipalBundle P 𝒜)
  (M : CompatibleMetric B) τ c, P.IsQuaternionicUnitary → P.IrreducibleDecomposition 3 π → (f.toBlockWeightedExtension π Ω).IsSolution M τ 0 c → ∀ n : Fin 3 → ℝ, n = (f.toBlockWeightedExtension π Ω).blockSqNorms M c →
  ∀ w : Fin 3 → ℝ, w = (f.toBlockWeightedExtension π Ω).blockWeight n → ∀ Φ : 𝒜.LocalFamily V, (Φ = fun a x => (f.toBlockWeightedExtension π Ω).sqrtWeightOperator n (c.matterField a x)) →
  f.unitLevelPoint ≤ n 1 ∧ f.unitLevelPoint ≤ n 2 ∧ (n 1 ≤ f.transitionPoint → w 1 = 0) ∧ (n 2 ≤ f.transitionPoint → w 2 = 0) ∧
  (f.transitionPoint ≤ n 1 → n 2 = f.unitLevelPoint ∧ w 1 = f.increasingCutoff (n 1)) ∧ (f.transitionPoint ≤ n 2 → n 1 = f.unitLevelPoint) ∧
  (∀ β, 0 < n β → ∃ a, ∃ x ∈ 𝒜.chartTarget a, π β (c.matterField a x) ≠ 0) ∧
  (∀ β a x, π β (Φ a x) = √(w β) • π β (c.matterField a x)) ∧
  (∀ β, M.frameGeometry.integral (fun a x => ‖π β (Φ a x)‖ ^ 2) = w β * n β) ∧ M.IsSolution τ 0 ⟨c.potential, Φ⟩ ∧
  ∀ (s' : ℕ), ∀ (V' : Type) [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'],
    ∀ (P' : QuaternionicRepresentation r s' V') σ ι ρ (B' : LiftedPrincipalBundle P' 𝒜) (M' : CompatibleMetric B') (i j : Fin 3), P'.IsQuaternionicUnitary →
    IsSubrepresentation P' P σ ι ρ → IsRestriction σ B B' → 𝒜.EqOnTargets M'.frame M.frame → (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) → ι ∘L ρ = π 0 + π i →
    w j = 0 → M'.IsSolution (τ ∘ GaugeFactor.inclusion σ) 0 (Configuration.restrict σ ρ ⟨c.potential, Φ⟩) ∧
      ∀ φ, M'.topologicalCharge φ (Configuration.restrict σ ρ ⟨c.potential, Φ⟩).potential = M.topologicalCharge (GaugeFactor.inclusion σ φ) c.potential

def DeformationIndexAdditive : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) σ ι ρ
  (Q : QuaternionicRepresentation r s W) ι' ρ' b₀, IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀ → ∀ (B : LiftedPrincipalBundle P 𝒜) (B₁ : LiftedPrincipalBundle P₁ 𝒜) (BQ : LiftedPrincipalBundle Q 𝒜)
  (M : CompatibleMetric B) (M₁ : CompatibleMetric B₁) (MQ : CompatibleMetric BQ), IsRestriction σ B B₁ → BQ.liftedTransition = B.liftedTransition → M₁.frame = M.frame → MQ.frame = M.frame →
  B.deformationPair.index M.frameGeometry = B₁.deformationPair.index M₁.frameGeometry + M.trivialCodiffSelfDualIndex + BQ.spinorPair.index MQ.frameGeometry ∧ M₁.trivialCodiffSelfDualIndex = M.trivialCodiffSelfDualIndex ∧ MQ.trivialCodiffSelfDualIndex = M.trivialCodiffSelfDualIndex

def DoubletSpinorIndexFormula : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  (∀ (B : LiftedPrincipalBundle jointSecondDoubletRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 1 → B.CircleFactorsTrivial → B.spinorPair.index M.frameGeometry = -2 * M.trivialCodiffSelfDualIndex) ∧
  ∀ (B : LiftedPrincipalBundle jointTrifundamentalDoubletRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.CircleFactorsTrivial → B.spinorPair.index M.frameGeometry = -2 * M.trivialCodiffSelfDualIndex

def QuaternionicLineFirstCohomologyVanishes : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), P.IsQuaternionicUnitary →
  Nonempty (InversionChartPair X) → M.NoHarmonicOneForms

def BlockNormBoundedBelow : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (J : Set ℝ)
  (ℛ : OrientedCompletedRealization 𝒟 J) N O t (π : V →L[ℝ] V) n, P.IsQuaternionicUnitary → t ∈ J → IsEquivariantPointwisePerturbation B N → 𝒟.IsAdmissibleDomain O → 𝒜.EqOnTargets (N t) 0 →
  𝒜.EqOnTargets (𝒟.perturbation t) 0 → (∀ u, (t, u) ∈ O) → P.IsEquivariantProjection π →
  (∀ c, (𝒟.metric t).IsSolution (𝒟.coupling t) 0 c → (𝒟.metric t).HasTrivialStabilizer c ∧ ∃ a, ∃ x ∈ 𝒜.chartTarget a, π (c.matterField a x) ≠ 0) → ℛ.HasPerturbedDegree N O t n →
  ∃ c₁ > 0, ∀ c, (𝒟.metric t).IsSolution (𝒟.coupling t) 0 c → c₁ < (𝒟.metric t).frameGeometry.integral fun a x => ‖π (c.matterField a x)‖ ^ 2

def MetricNotionsCongrOfFrameEqOn : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M M' : CompatibleMetric B), P.IsQuaternionicUnitary →
  𝒜.EqOnTargets M.frame M'.frame → (∀ A, M.IsConnection A → M'.IsConnection A ∧ ∀ f, M'.topologicalCharge f A = M.topologicalCharge f A) ∧
  (∀ τ η c, M.IsSolution τ η c → M'.IsSolution τ η c) ∧ (∀ c, M.IsSmoothConfiguration c → M.HasTrivialStabilizer c → M'.HasTrivialStabilizer c) ∧
  (∀ f : 𝒜.LocalFamily ℝ, M'.frameGeometry.integral f = M.frameGeometry.integral f) ∧ (∀ τ η η' c, 𝒜.EqOnTargets η η' → M.IsSolution τ η c → M.IsSolution τ η' c) ∧
  B.deformationPair.index M'.frameGeometry = B.deformationPair.index M.frameGeometry ∧ GaugeEquivalentOffFinite B B

def interpolationDomain (f : InterpolationProfile) : Set (ℝ × (Fin 3 → ℝ)) := {z | z.1 < 3 / 5 ∨ f.transitionPoint < z.2 1}

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}

structure IsInterpolationPath {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (M₁ : ℝ → CompatibleMetric B₁) (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ) {B : LiftedPrincipalBundle bifundamentalTwoDoubletRep 𝒜} (𝒟 : DeformationPath B) :
    Prop where
  perturbation_eq_zero : 𝒟.perturbation = 0
  coupling_pos : ∀ t f, 0 < 𝒟.coupling t f
  scalarCurvature_pos_at_zero : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < ((𝒟.metric 0).frame a).scalarCurvature x
  eq_comparisonPath_of_mem_Icc : ∀ t ∈ Icc (3 / 5 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, (𝒟.metric t).frame = (M₁ s).frame ∧ 𝒟.coupling t ∘ GaugeFactor.inclusion ![0, 1] = c₁ s ∧
    𝒟.coupling t ∘ GaugeFactor.inclusion ![0, 2] = c₂ s ∧ (t = 3 / 5 → s = 0) ∧ (t = 1 → s = 1)
end

def ExistsBifundamentalTwoDoubletBundle : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  Nonempty (InversionChartPair X) → ∀ (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) M₁ M₂ c₁ c₂, IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂ →
  ∃ (B : LiftedPrincipalBundle bifundamentalTwoDoubletRep 𝒜) (BQ : LiftedPrincipalBundle jointSecondDoubletRep 𝒜), IsRestriction ![0, 1] B B₁ ∧ IsRestriction ![0, 2] B B₂ ∧ BQ.liftedTransition = B.liftedTransition ∧
  B.IsPositiveSpinFactor 0 ∧ B.IsPositiveSpinFactor 1 ∧ B.CircleFactorsTrivial ∧ B₁.IsPositiveSpinFactor 0 ∧ B₁.IsPositiveSpinFactor 1 ∧ B₁.CircleFactorsTrivial ∧ ∀ M : CompatibleMetric B, ∃ MQ : CompatibleMetric BQ, MQ.frame = M.frame

def ExistsInterpolationPath : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  Nonempty (InversionChartPair X) → ∀ (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) M₁ M₂ c₁ c₂, IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂ →
  ∀ B : LiftedPrincipalBundle bifundamentalTwoDoubletRep 𝒜, IsRestriction ![0, 1] B B₁ → ∀ A₁, (M₁ 1).IsConnection A₁ →
  ∃ 𝒟 : DeformationPath B, IsInterpolationPath M₁ c₁ c₂ 𝒟 ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, GaugePotential.restrict ![0, 1] (𝒟.referencePotential 1 a) x = A₁ a x ∧
    ∀ m, selfDualFieldStrength ((𝒟.metric 1).frame a) (𝒟.referencePotential 1 a) x m (.inr 2) = 0

def InterpolationPathAvoidsDomainBoundary : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  Nonempty (InversionChartPair X) → ∀ (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) M₁ M₂ c₁ c₂, IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂ →
  ∀ B : LiftedPrincipalBundle bifundamentalTwoDoubletRep 𝒜, IsRestriction ![0, 1] B B₁ → IsRestriction ![0, 2] B B₂ → B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 →
  ∀ (𝒟 : DeformationPath B) (f : InterpolationProfile), IsInterpolationPath M₁ c₁ c₂ 𝒟 → SolutionsAvoidDomainBoundary 𝒟 (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f))

def InterpolationPathEndsEmpty : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  Nonempty (InversionChartPair X) → ∀ (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) M₁ M₂ c₁ c₂, IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂ →
  ∀ B : LiftedPrincipalBundle bifundamentalTwoDoubletRep 𝒜, IsRestriction ![0, 1] B B₁ → B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 →
  ∀ (𝒟 : DeformationPath B) (f : InterpolationProfile), IsInterpolationPath M₁ c₁ c₂ 𝒟 → NoSolutionOfHigherCharge 𝒟 (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)) 0 ∧
    NoSolutionOfHigherCharge 𝒟 (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)) 1 ∧ ∀ c, ¬ (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).IsSolution (𝒟.metric 0) (𝒟.coupling 0) (𝒟.perturbation 0) c

def FirstDoubletEndSolutionsIrreducible : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  Nonempty (InversionChartPair X) → ∀ (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) M₁ M₂ c₁ c₂, IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂ →
  ∀ c, (M₁ 1).IsSolution (c₁ 1) 0 c → (M₁ 1).HasTrivialStabilizer c ∧ ∃ a, ∃ x ∈ 𝒜.chartTarget a, QuaternionInnerProductSpace.projInr (c.matterField a x) ≠ 0

end MonopoleEquations
