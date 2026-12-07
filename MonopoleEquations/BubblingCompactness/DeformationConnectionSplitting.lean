import MonopoleEquations.BubblingCompactness.FieldSpinorCompactnessStatements
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def WeightPreservedByEquivariantMul : Prop := ∀ (ι W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (F : FramedScaleFamily ι) (Γ : ι → Connection W) (Γ' : ι → Connection W')
  (L : ι → RealFourSpace → W →L[ℝ] W') (N : Submodule ℝ (W →L[ℝ] W')), (∀ n d x t, F.jetBound n d x t → 1 ≤ t) →
  UniformlyBoundedFrames ⊤ F.domain F.frame → (∀ k, UniformContDiffBound ⊤ F.domain k L) → (∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n)) →
  (∀ n x, L n x ∈ N) → (∀ T ∈ N, ∀ n x i v, Γ' n x i (T v) = T (Γ n x i v)) →
  ∀ u w d, F.HasWeight Γ u w d → F.HasWeight Γ' (fun n x => L n x (u n x)) w d

def ExistsDiagonalRepresentation : Prop := ∀ (r s n : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W),
  IsSmoothOrthogonalAction act ρ → IsSkewAdjointRepresentation ρ → ∃ (actN : GaugeAmbientAlgebra r s → PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W)
    (ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W),
    IsSmoothOrthogonalAction actN ρN ∧ IsSkewAdjointRepresentation ρN ∧ (∀ g v b, actN g v b = act g (v b)) ∧ (∀ ξ v b, ρN ξ v b = ρ ξ (v b)) ∧
    ∀ (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (ψ : RealFourSpace → PiLp 2 fun _ : Fin n => W), e.IsSmoothOn U →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ ψ U → ∀ x ∈ U,
      (∀ I b, iteratedCovariantDerivAlong e (associatedConnection ρN A) I ψ x b = iteratedCovariantDerivAlong e (associatedConnection ρ A) I (fun y => ψ y b) x) ∧
      ∀ k, iteratedCovariantDerivNormSq e (associatedConnection ρN A) k ψ x = ∑ b, iteratedCovariantDerivNormSq e (associatedConnection ρ A) k (fun y => ψ y b) x

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure DeformationConnectionSplitting (P : QuaternionicRepresentation r s V) (Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    (Lm : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V) (Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    (Sp : Fin 4 × Fin 4 → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) (negSpinOp : Fin 4 × Fin 4 → DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V) :
    Prop where
  domainRepresentation_eq : ∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ
  target_eq_infinitesimalActionTarget : ∀ ξ, Lm ξ = P.infinitesimalActionTarget ξ
  domainAction_eq : ∀ g u, Gp g u = P.positiveGaugeAction g u
  isSkewAdjointRepresentation_domain : IsSkewAdjointRepresentation Lp
  target_isSkewAdjointRepresentation : IsSkewAdjointRepresentation Lm
  isSmoothOrthogonalAction_domain : IsSmoothOrthogonalAction Gp Lp
  symbol_equivariant : ∀ ξ j, (∀ v, Lm ξ (P.deformationSymbol j v) = P.deformationSymbol j (Lp ξ v)) ∧ ∀ v, Lp ξ (P.adjointDeformationSymbol j v) = P.adjointDeformationSymbol j (Lm ξ v)
  gaugeAction_comm_spin : ∀ ξ c, (∀ v, Lp ξ (Sp c v) = Sp c (Lp ξ v)) ∧ ∀ v, Lm ξ (negSpinOp c v) = negSpinOp c (Lm ξ v)
  domainConnection_eq : ∀ (e : Frame) A x i, P.domainFiberConnection e A x i = associatedConnection Lp A x i + ∑ c, e.connectionCoeff i c.1 c.2 x • Sp c
  targetConnection_eq : ∀ (e : Frame) A x i, P.targetFiberConnection e A x i = associatedConnection Lm A x i + ∑ c, e.connectionCoeff i c.1 c.2 x • negSpinOp c
  symbolMul_anticomm : ∀ i j v, P.adjointDeformationSymbol i (P.deformationSymbol j v) + P.adjointDeformationSymbol j (P.deformationSymbol i v) = if i = j then (2 : ℝ) • v else 0

def ExistsSpinGaugeSplitting : Prop := ForallRepresentation fun _ _ _ _ _ P _ => ∃ Lp Lm Gp Sp negSpinOp, DeformationConnectionSplitting P Lp Lm Gp Sp negSpinOp

def SumCovariantDerivSqWeightOfOperatorSquareWeight : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ Lp Lm Gp Sp negSpinOp, DeformationConnectionSplitting P Lp Lm Gp Sp negSpinOp →
  ∀ (ι : Type) (F : FramedScaleFamily ι) (A : ι → GaugePotential r s), (∀ n d x t, F.jetBound n d x t → 1 ≤ t) → UniformlyBoundedFrames ⊤ F.domain F.frame →
  (∀ n, ContDiffOn ℝ ∞ (A n) (F.domain n)) →
  (∀ i j, F.HasWeight (fun n => adjointConnection (A n)) (fun n x => fieldStrength (F.frame n) (A n) x i j) 2 2) →
  ∀ u : ι → RealFourSpace → DeformationDomainFiber r s V, F.HasWeight (fun n => associatedConnection Lp (A n)) u 1 1 →
  F.HasWeight (fun n => associatedConnection Lp (A n)) (fun n => P.adjointChiralCodiffOperator (F.frame n) (A n) (P.unperturbedDeformationOperator (F.frame n) (A n) (u n))) 3 2 →
  F.HasWeight (fun n => associatedConnection Lp (A n)) (fun n => sumCovariantDerivSq (F.frame n) (associatedConnection Lp (A n)) (u n)) 3 2

def HasWeightWordSource : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B _ => ∀ Lp Lm Gp Sp negSpinOp, DeformationConnectionSplitting P Lp Lm Gp Sp negSpinOp →
  ∀ (ι : Type) (F : FramedScaleFamily ι) (A : ι → GaugePotential r s) (a : Fin 𝒜.numCharts) (K : Set RealFourSpace)
    (v : ι → OperatorWord 𝒜 r s V → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (w : OperatorWord 𝒜 r s V), (∀ n d x t, F.jetBound n d x t → 1 ≤ t) →
  UniformlyBoundedFrames ⊤ F.domain F.frame → (∀ n, ContDiffOn ℝ ∞ (A n) (F.domain n)) → IsCompact K → K ⊆ 𝒜.chartTarget a →
  (∀ n, F.domain n ⊆ K) → w.IsAdmissible B → (∀ w' ∈ w.subwords, F.HasWeight (fun n => associatedConnection Lp (A n)) (fun n => v n w' a) 1 1) →
  F.HasWeight (fun n => associatedConnection Lp (A n)) (fun n => w.sourceTerm P (v n) a) 2 1

def ForallDeformationPath (Q : ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜), DeformationPath B → Prop) : Prop :=
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜)
    (𝒟 : DeformationPath B), P.IsQuaternionicUnitary → Q r s V X P 𝒜 B 𝒟

def BoundedStabilizedSolution {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (κ : ℝ) (B' : B.EquivalentOffFinite)
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) : Prop :=
  z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ z.time ∈ Icc (-1 : ℝ) 2 ∧ 𝒜.IsNormBoundedBy z.configuration.matterField κ ∧ ‖z.spinorParameter‖ ≤ 1 ∧ ‖z.curvatureParameter‖ ≤ 1 ∧
    TopologicalChargeGE 𝒟 B' z.time z.configuration.potential ∧ 𝒜.IsNormBoundedBy ((𝒟.metric z.time).localSelfDualCurvature z.configuration.potential) κ ∧
    ∀ i, ∀ w ∈ (p.word i).subwords, 𝒜.IsNormBoundedBy ((B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration w) κ

def LocalEnergyBoundsAlongPath : Prop := ForallDeformationPath fun _ _ _ _ _ _ _ _ _ _ 𝒜 B 𝒟 => ∀ κ : ℝ, ∀ a, ∀ x ∈ 𝒜.chartTarget a,
  ∃ R > 0, R ≤ 1 ∧ closedBall x R ⊆ 𝒜.chartTarget a ∧ ∃ (K : ℕ → ℝ) (E : ℝ), ∀ t ∈ Icc (-1 : ℝ) 2,
    (∀ k, FrameBoundedOn ((𝒟.metric t).frame a) (ball x R) k (K k) ∧
      ∀ j ≤ k, ∀ y ∈ ball x R, ‖iteratedFDeriv ℝ j (𝒟.perturbation t a) y‖ ≤ K k) ∧ (∀ f, |𝒟.coupling t f| ≤ K 0) ∧
    ∀ (B' : B.EquivalentOffFinite) A, (B'.metric 𝒟.metric t).IsConnection A → 𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature A) κ → TopologicalChargeGE 𝒟 B' t A →
      IntegrableOn (fun y => ∑ i, ∑ j, ‖fieldStrength ((𝒟.metric t).frame a) (A a) y i j‖ ^ 2) (ball x R) ∧
      (∫ y in ball x R, ∑ i, ∑ j, ‖fieldStrength ((𝒟.metric t).frame a) (A a) y i j‖ ^ 2) ≤ E

def CompatibleMetric.wordValues {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
    {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (m : ℝ) (c : Configuration 𝒜 r s V) {n : ℕ} (wd : Fin n → OperatorWord 𝒜 r s V)
    (a : Fin 𝒜.numCharts) (y : RealFourSpace) : PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V :=
  WithLp.toLp 2 fun b => M.wordValue m c (wd b) a y

def LocalDifferentialInequalitySystem : Prop := ForallDeformationPath fun r s V _ _ _ _ _ _ P 𝒜 B 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (κ : ℝ),
  p.IsAdmissible B → p.extension.IsAdmissible P → ∀ Lp Lm Gp Sp negSpinOp, DeformationConnectionSplitting P Lp Lm Gp Sp negSpinOp → ∀ (n : ℕ) (wd : Fin n → OperatorWord 𝒜 r s V)
    (ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V),
  IsSkewAdjointRepresentation ρN → (∀ ξ v b, ρN ξ v b = Lp ξ (v b)) →
  (∀ w, w ∈ range wd ↔ w = .field ∨ ∃ i, w ∈ (p.word i).subwords) →
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ R > 0, R ≤ 1 ∧ closedBall x R ⊆ 𝒜.chartTarget a ∧ ∃ (C : ℕ → ℝ → ℝ) (K : ℕ → ℝ) (κ' : ℝ),
    1 ≤ κ' ∧ ∀ B' z, BoundedStabilizedSolution 𝒟 p κ B' z →
    let e := (𝒟.metric z.time).frame a
    let ψ := (B'.metric 𝒟.metric z.time).wordValues p.shift z.configuration wd a
    (∀ k, FrameBoundedOn e (ball x R) k (K k)) ∧ ContDiffOn ℝ ∞ ψ (ball x R) ∧
    (∀ N, JetDensityInequalities C N e (ball x R) κ' (fieldSpinorJetNormSq ρN e (z.configuration.potential a) ψ)) ∧
    IntegrableOn (fun y => ∑ i, ∑ j, ‖fieldStrength e (z.configuration.potential a) y i j‖ ^ 2) (ball x R) ∧
    (∫ y in ball x R, ∑ i, ∑ j, ‖fieldStrength e (z.configuration.potential a) y i j‖ ^ 2) ≤ κ' ∧
    ∀ y ∈ ball x R, ‖ψ y‖ ≤ κ' ∧ κ ≤ κ' ∧ ‖sumCovariantDerivSq e (associatedConnection ρN (z.configuration.potential a)) ψ y‖ ≤
      κ' * (1 + √(fieldSpinorJetNormSq ρN e (z.configuration.potential a) ψ 0 y) * √(√(fieldSpinorJetNormSq ρN e (z.configuration.potential a) ψ 0 y)))

def ExistsLimitOfBoundedStabilizedSolutions : Prop := ForallDeformationPath fun r s V _ _ X _ _ _ P 𝒜 B 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (κ : ℝ),
  𝒜.HasConvexCharts → p.IsAdmissible B → p.extension.IsAdmissible P → ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords),
  (∀ᶠ n in (l : Filter ι), BoundedStabilizedSolution 𝒟 p κ (Bn n) (z n)) →
  ∃ (B' : B.EquivalentOffFinite) (t' : ℝ) (c' : Configuration 𝒜 r s V) (S : Finset X) (g : _) (m : _),
    TendstoModGaugeOffFinite l 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' t' c' S g ∧
    EnergyConcentration l 𝒟.metric (fun n => (z n).time) (fun n => (z n).configuration) t' c' S m ∧ TopologicalChargeGE 𝒟 B' t' c'.potential ∧
    t' ∈ Icc (-1 : ℝ) 2 ∧ (∀ q f, f.isRight → m q f = 0) ∧
    (∀ f, (∀ᶠ n in (l : Filter ι), ∀ A', (𝒟.metric t').IsConnection A' →
        ((Bn n).metric 𝒟.metric (z n).time).topologicalCharge f (z n).configuration.potential = (𝒟.metric t').topologicalCharge f A') →
      (B'.metric 𝒟.metric t').topologicalCharge f c'.potential = (𝒟.metric t').topologicalCharge f (𝒟.referencePotential t') + ∑ q ∈ S, (m q f : ℝ)) ∧
    ∀ i, ∀ w ∈ (p.word i).subwords, ∃ v ∈ B'.1.positiveFieldCocycle.smoothSections,
      TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => ((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration w) v

end MonopoleEquations
