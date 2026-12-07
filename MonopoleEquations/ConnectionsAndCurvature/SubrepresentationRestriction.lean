import MonopoleEquations.ConnectionsAndCurvature.MomentMapNonvanishingHypotheses
import MonopoleEquations.BubbleTreeModels.StandingHypotheses
import MonopoleEquations.GaugeRepresentations.IrreducibleSummands
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
def GaugeAmbientAlgebra.restrict (σ : Fin s' → Fin s) (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s' := (g.1, g.2 ∘ σ)
def SpinGaugeMonoid.restrict (σ : Fin s' → Fin s) (k : SpinGaugeMonoid r s) : SpinGaugeMonoid r s' := (k.1, k.2.1, GaugeAmbientAlgebra.restrict σ k.2.2)
def InfinitesimalGaugeAlgebra.restrict (σ : Fin s' → Fin s) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s' :=
  piLpCLM fun α : GaugeAlgebraBasisIndex r s' => piLpProj ℝ (Sum.map id σ α : GaugeAlgebraBasisIndex r s)
def GaugeFactor.inclusion (σ : Fin s' → Fin s) : GaugeFactor r s' → GaugeFactor r s := Sum.map id σ
def GaugePotential.restrict (σ : Fin s' → Fin s) (A : GaugePotential r s) : GaugePotential r s' := fun x => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (A x)
structure IsSubrepresentation (P' : QuaternionicRepresentation r s' V') (P : QuaternionicRepresentation r s V) (σ : Fin s' → Fin s) (ι : V' →L[ℝ] V)
    (ρ : V →L[ℝ] V') : Prop where
  injective_factorIndex : Function.Injective σ
  inner_incl_eq_inner_proj : ∀ v w, ⟪ι v, w⟫ = ⟪v, ρ w⟫
  proj_incl : ∀ v, ρ (ι v) = v
  quaternionMul_incl : ∀ a v, P.quaternionMul a (ι v) = ι (P'.quaternionMul a v)
  groupAction_incl : ∀ g v, P.groupAction g (ι v) = ι (P'.groupAction (GaugeAmbientAlgebra.restrict σ g) v)
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {P' : QuaternionicRepresentation r s' V'}
def IsRestriction (σ : Fin s' → Fin s) (B : LiftedPrincipalBundle P 𝒜) (B' : LiftedPrincipalBundle P' 𝒜) : Prop :=
  ∀ a b x, B'.liftedTransition a b x = SpinGaugeMonoid.restrict σ (B.liftedTransition a b x)
def Configuration.restrict (σ : Fin s' → Fin s) (ρ : V →L[ℝ] V') (c : Configuration 𝒜 r s V) : Configuration 𝒜 r s' V' :=
  ⟨fun a => GaugePotential.restrict σ (c.potential a), fun a x => ρ (c.matterField a x)⟩
end

def BundlesRestrictAndExtend : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V},
  ∀ {s' : ℕ} {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {P' : QuaternionicRepresentation r s' V'} {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}, P.IsQuaternionicUnitary → P'.IsQuaternionicUnitary → IsSubrepresentation P' P σ ι ρ →
  ((∀ B : LiftedPrincipalBundle P 𝒜, ∃ B' : LiftedPrincipalBundle P' 𝒜, IsRestriction σ B B') ∧
  (∀ B' : LiftedPrincipalBundle P' 𝒜, B'.HasCocycleDefectIn {1} → ∃ B : LiftedPrincipalBundle P 𝒜, IsRestriction σ B B' ∧ B.HasCocycleDefectIn {1} ∧
    ∀ a b x c, c ∉ Set.range σ → (B.liftedTransition a b x).2.2.2 c = 1) ∧
  ∀ (B : LiftedPrincipalBundle P 𝒜) (B' : LiftedPrincipalBundle P' 𝒜), IsRestriction σ B B' →
    (∀ M : CompatibleMetric B, ∃ M' : CompatibleMetric B', M'.frame = M.frame) ∧ (∀ M' : CompatibleMetric B', ∃ M : CompatibleMetric B, M'.frame = M.frame) ∧
    (B.HasCocycleDefectIn {1} → B'.HasCocycleDefectIn {1}) ∧
    (∀ (B₁ : LiftedPrincipalBundle P 𝒜) (B₁' : LiftedPrincipalBundle P' 𝒜), IsRestriction σ B₁ B₁' → GaugeEquivalentOffFinite B B₁ → GaugeEquivalentOffFinite B' B₁') ∧
    ∀ B₁' : LiftedPrincipalBundle P' 𝒜, GaugeEquivalentOffFinite B' B₁' → ∃ B₁ : LiftedPrincipalBundle P 𝒜, IsRestriction σ B₁ B₁' ∧ GaugeEquivalentOffFinite B B₁ ∧
      ∀ a b x c, c ∉ Set.range σ → (B₁.liftedTransition a b x).2.2.2 c = (B.liftedTransition a b x).2.2.2 c)

def SolutionsRestrictToSubrepresentation : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V},
  ∀ {s' : ℕ} {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {P' : QuaternionicRepresentation r s' V'} {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}, P.IsQuaternionicUnitary → P'.IsQuaternionicUnitary → IsSubrepresentation P' P σ ι ρ →
  ∀ {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P' 𝒜} (M : CompatibleMetric B) (M' : CompatibleMetric B'),
  IsRestriction σ B B' → M'.frame = M.frame →
  (∀ A, M.IsConnection A → M'.IsConnection (fun a => GaugePotential.restrict σ (A a)) ∧
    ∀ f, M'.topologicalCharge f (fun a => GaugePotential.restrict σ (A a)) = M.topologicalCharge (GaugeFactor.inclusion σ f) A) ∧
  (∀ A', M'.IsConnection A' → ∃ A, M.IsConnection A ∧ ∀ a, GaugePotential.restrict σ (A a) = A' a) ∧
  (∀ Φ', B'.positiveActionCocycle.IsSmoothSection Φ' → B.positiveActionCocycle.IsSmoothSection fun a x => ι (Φ' a x)) ∧
  (∀ c, M.IsSmoothConfiguration c → M'.IsSmoothConfiguration (c.restrict σ ρ)) ∧
  (∀ g, B.IsGaugeTransformation g → B'.IsGaugeTransformation fun a x => GaugeAmbientAlgebra.restrict σ (g a x)) ∧
  (∀ g', B'.IsGaugeTransformation g' → ∃ g, B.IsGaugeTransformation g ∧ (∀ a x, GaugeAmbientAlgebra.restrict σ (g a x) = g' a x) ∧
    ∀ a x c, c ∉ Set.range σ → (g a x).2 c = 1) ∧
  ∀ t η c, M.IsSmoothConfiguration c → (∀ a, ∀ x ∈ 𝒜.chartTarget a, ι (ρ (c.matterField a x)) = c.matterField a x) → (M.IsSolution t η c ↔
    M'.IsSolution (t ∘ GaugeFactor.inclusion σ) (fun a x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (η a x)) (c.restrict σ ρ) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m b, b ∉ Set.range σ →
        selfDualFieldStrength (M.frame a) (c.potential a) x m (.inr b) = η a x m (.inr b))

def FlatPhaseFactorsOnSphere : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (S : Set (Fin s)),
  P.IsQuaternionicUnitary → Nonempty (InversionChartPair X) → M.IsConnection A →
  (∃ A₁, M.IsConnection A₁ ∧ (∀ a x i α, (∀ b ∈ S, α ≠ .inr b) → A₁ a x i α = A a x i α) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, ∀ b ∈ S, fieldStrength (M.frame a) (A₁ a) x i j (.inr b) = 0) ∧
  (∀ b, (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, selfDualFieldStrength (M.frame a) (A a) x m (.inr b) = 0) →
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, fieldStrength (M.frame a) (A a) x i j (.inr b) = 0) ∧
  ∀ A₁, M.IsConnection A₁ → (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i α, (∀ b ∈ S, α ≠ .inr b) → A₁ a x i α = A a x i α) →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, ∀ b ∈ S,
      selfDualFieldStrength (M.frame a) (A₁ a) x m (.inr b) = selfDualFieldStrength (M.frame a) (A a) x m (.inr b)) →
    ∃ g, B.IsGaugeTransformation g ∧ (∀ a x, (g a x).1 = 1 ∧ ∀ b, b ∉ S → (g a x).2 b = 1) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, A₁ a x = gaugeTransform (M.frame a) (g a) (A a) x

def ExistsDeformationPath : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (N : ℝ → CompatibleMetric B) (c : ℝ → GaugeFactor r s → ℝ), P.IsQuaternionicUnitary →
  CompatibleMetric.IsSmoothFamily N → ContDiff ℝ ∞ c →
  (∀ A₀, (N 0).IsConnection A₀ → ∃ 𝒟 : DeformationPath B, 𝒟.metric = N ∧ 𝒟.coupling = c ∧ 𝒟.perturbation = 0 ∧ 𝒜.EqOnTargets (𝒟.referencePotential 0) A₀ ∧
    ∀ t f, (N t).topologicalCharge f (𝒟.referencePotential t) = (N 0).topologicalCharge f A₀) ∧
  (∃ 𝒟 : DeformationPath B, 𝒟.metric = N ∧ 𝒟.coupling = c ∧ 𝒟.perturbation = 0) ∧
  (∀ t t' A A', (N t).IsConnection A → (N t').IsConnection A' → ∀ f, (N t).topologicalCharge f A = (N t').topologicalCharge f A') ∧
  ∀ (B' : LiftedPrincipalBundle P 𝒜) (h : HasSameSpinTransitions B B'), CompatibleMetric.IsSmoothFamily (fun t => (N t).ofSameSpinTransitions h) ∧
    ∀ 𝒟 : DeformationPath B, ∃ 𝒟' : DeformationPath B', (∀ t, 𝒟'.metric t = (𝒟.metric t).ofSameSpinTransitions h) ∧ 𝒟'.coupling = 𝒟.coupling ∧ 𝒟'.perturbation = 𝒟.perturbation

def ExamplesSatisfyAlgebraicHypotheses : Prop :=
  bifundamentalRep.IrreducibleDecomposition 1 ![1] ∧ trifundamentalRep.IrreducibleDecomposition 1 ![1] ∧ bifundamentalDoubletFirstRep.IrreducibleDecomposition 2 ![QuaternionInnerProductSpace.projInl, QuaternionInnerProductSpace.projInr] ∧
  bifundamentalDoubletSecondRep.IrreducibleDecomposition 2 ![QuaternionInnerProductSpace.projInl, QuaternionInnerProductSpace.projInr] ∧ bifundamentalTrifundamentalRep.IrreducibleDecomposition 2 ![QuaternionInnerProductSpace.projInl, QuaternionInnerProductSpace.projInr] ∧
  {g ∈ unitary (GaugeAmbientAlgebra 2 1) | bifundamentalRep.groupAction g = 1}.Finite ∧ {g ∈ unitary (GaugeAmbientAlgebra 2 2) | bifundamentalDoubletFirstRep.groupAction g = 1}.Finite ∧
  {g ∈ unitary (GaugeAmbientAlgebra 2 2) | bifundamentalDoubletSecondRep.groupAction g = 1}.Finite ∧ {g ∈ unitary (GaugeAmbientAlgebra 3 1) | bifundamentalTrifundamentalRep.groupAction g = 1}.Finite ∧
  {g ∈ unitary (GaugeAmbientAlgebra 3 0) | trifundamentalRep.groupAction g = 1}.Finite ∧
  (∃ ι ρ, IsSubrepresentation bifundamentalRep bifundamentalDoubletFirstRep ![0] ι ρ ∧ IsSubrepresentation bifundamentalRep bifundamentalDoubletSecondRep ![0] ι ρ ∧ (∀ v, ι v = QuaternionInnerProductSpace.inl v) ∧
    ∀ v, ι (ρ v) = QuaternionInnerProductSpace.projInl v) ∧
  ∃ ι ρ, IsSubrepresentation trifundamentalRep bifundamentalTrifundamentalRep ![] ι ρ ∧ (∀ v, ι v = QuaternionInnerProductSpace.inr v) ∧ ∀ v, ι (ρ v) = QuaternionInnerProductSpace.projInr v

def SolutionsGenericOnSphere : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {n : ℕ} {π : Fin n → V →L[ℝ] V} {t η}
    {c : Configuration 𝒜 r s V}, P.IsQuaternionicUnitary → Nonempty (InversionChartPair X) → P.IrreducibleDecomposition n π →
    {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1}.Finite → M.IsSolution t η c →
    (∀ a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (η a x) = η a x) →
    (∀ f : Fin r, 0 < M.topologicalCharge (.inl f) c.potential) → (∀ β, ∃ a, ∃ x ∈ 𝒜.chartTarget a, π β (c.matterField a x) ≠ 0) → M.IsGeneric π c

end MonopoleEquations
