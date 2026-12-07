import MonopoleEquations.ExoticFourSphere.ExoticFourSphereDefs
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.BubbleTreeModels.StandingHypotheses
import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ContinuousMap
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def HasEquationDegree (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N₀ : 𝒜.LocalFamily (V → EquationFibre r s V)) (O₀ : Set (Configuration 𝒜 r s V))
    (n : ℤ) : Prop :=
  ∃ (𝒟 : DeformationPath B) (J : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))
    (O : Set (ℝ × B.configCocycle.smoothSections)) (t : ℝ), t ∈ J ∧ IsEquivariantPointwisePerturbation B N ∧ 𝒟.IsAdmissibleDomain O ∧ 𝒜.EqOnTargets (𝒟.metric t).frame M.frame ∧
    𝒟.coupling t = c ∧ 𝒜.EqOnTargets (𝒟.perturbation t) 0 ∧ 𝒜.EqOnTargets (N t) N₀ ∧ (∀ u, (t, u) ∈ O ↔ ∃ c' ∈ O₀,
      𝒜.EqOnTargets c'.potential (𝒟.configuration t u.1).potential ∧ 𝒜.EqOnTargets c'.matterField (𝒟.configuration t u.1).matterField) ∧
    ℛ.HasPerturbedDegree N O t n

def CompatibleMetric.ChargesGe [MeasurableSpace X] (M : CompatibleMetric B) (B' : B.EquivalentOffFinite) (A' : Fin 𝒜.numCharts → GaugePotential r s) : Prop :=
  ∀ A, M.IsConnection A → ∀ f, M.topologicalCharge f A ≤ (M.ofSameSpinTransitions B'.2.1).topologicalCharge f A'

def CompatibleMetric.ChargeExceedsByOne [MeasurableSpace X] (M : CompatibleMetric B) (B' : B.EquivalentOffFinite) (A' : Fin 𝒜.numCharts → GaugePotential r s) : Prop :=
  M.ChargesGe B' A' ∧ ∃ f, ∀ A, M.IsConnection A → M.topologicalCharge f A + 1 ≤ (M.ofSameSpinTransitions B'.2.1).topologicalCharge f A'
end

def EquationDegreeUniqueUpToSign : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), P.IsQuaternionicUnitary →
  ∀ (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B) c N₀ O₀ (m n : ℤ),
    HasEquationDegree M c N₀ O₀ m → HasEquationDegree M c N₀ O₀ n → m = n ∨ m = -n

abbrev UnitFourSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}

structure IsComparisonPath (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M₁ : ℝ → CompatibleMetric B₁) (M₂ : ℝ → CompatibleMetric B₂)
    (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ) : Prop where
  atlas_isStar : 𝒜.HasConvexCharts
  bundle_isDiagonal : B₁.HasDiagonalTransitions
  cocycleDefect_mem_signs : B₁.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}
  liftedTransition_eq : B₂.liftedTransition = B₁.liftedTransition
  metric_smoothPath : CompatibleMetric.IsSmoothFamily M₁
  frame_eq : ∀ s, (M₂ s).frame = (M₁ s).frame
  contDiff_firstCoupling : ContDiff ℝ ∞ c₁
  contDiff_secondCoupling : ContDiff ℝ ∞ c₂
  coupling_pos : ∀ s f, 0 < c₁ s f ∧ 0 < c₂ s f
  secondCoupling_eq_of_ne : ∀ s f, f ≠ .inr 1 → c₂ s f = c₁ s f
  exists_projInr_ne_zero_of_isSolution : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (B' : B₁.EquivalentOffFinite) c, ((M₁ s).ofSameSpinTransitions B'.2.1).IsSolution (c₁ s) 0 c →
    (M₁ s).ChargesGe B' c.potential → ∃ a, ∃ x ∈ 𝒜.chartTarget a, QuaternionInnerProductSpace.projInr (c.matterField a x) ≠ 0
  not_chargesGe_of_isSolution_start : ∀ (B' : B₂.EquivalentOffFinite) c, ((M₂ 0).ofSameSpinTransitions B'.2.1).IsSolution (c₂ 0) 0 c → ¬ (M₂ 0).ChargesGe B' c.potential
  not_chargeExceedsByOne_of_isSolution_end : ∀ (B' : B₁.EquivalentOffFinite) c, ((M₁ 1).ofSameSpinTransitions B'.2.1).IsSolution (c₁ 1) 0 c → ¬ (M₁ 1).ChargeExceedsByOne B' c.potential
end

def SphereEquationDegreeEqZero : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X], Nonempty (X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ UnitFourSphere) →
  ∀ (𝒜 : FiniteAtlas X) (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) M₁ M₂ c₁ c₂, IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂ →
    ∀ n, HasEquationDegree (M₁ 1) (c₁ 1) 0 univ n → n = 0

def ExistsComparisonPathNonzeroDegree (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] : Prop :=
  Nonempty (X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ UnitFourSphere) → ∃ (𝒜 : FiniteAtlas X) (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M₁ : ℝ → CompatibleMetric B₁)
    (M₂ : ℝ → CompatibleMetric B₂) (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ), IsComparisonPath B₁ B₂ M₁ M₂ c₁ c₂ ∧
    ∃ n, n ≠ 0 ∧ HasEquationDegree (M₁ 1) (c₁ 1) 0 univ n

def ExistsSmoothStructureOnSphereWithCount : Prop := ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
  (_ : CompactSpace X) (_ : ChartedSpace RealFourSpace X) (_ : IsManifold (𝓡 4) ∞ X) (_ : MeasurableSpace X)
  (_ : BorelSpace X), Nonempty (X ≃ₕ UnitFourSphere) ∧ ExistsComparisonPathNonzeroDegree X

theorem exoticSmoothStructure_of (h₁ : SphereEquationDegreeEqZero) (h₂ : ExistsSmoothStructureOnSphereWithCount) : ExistsExoticFourSphere := by
  obtain ⟨X, _, _, _, _, _, _, _, _, hh, hc⟩ := h₂
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hh, ⟨fun φ => ?_⟩⟩
  obtain ⟨𝒜, B₁, B₂, M₁, M₂, c₁, c₂, hs, n, hn, hd⟩ := hc ⟨φ⟩
  exact hn (h₁ X ⟨φ⟩ 𝒜 B₁ B₂ M₁ M₂ c₁ c₂ hs n hd)

end MonopoleEquations
