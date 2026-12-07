import MonopoleEquations.LinearizationLimits.LinearizedOperators
import MonopoleEquations.BubblingCompactness.BubbleLimitStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure JetDensityControl (C : ℕ → ℝ → ℝ) (K : ℕ → ℝ) (e : Frame) (A : GaugePotential r s) (U : Set RealFourSpace) (j : ℕ → RealFourSpace → ℝ) :
    Prop where
  jetDensityInequalities : ∀ N, JetDensityInequalities C N e U (K N) j
  frameBoundedOn : ∀ k, FrameBoundedOn e U k (K k)
  contDiffOn : ContDiffOn ℝ ∞ A U
  norm_selfDualCurvature_le : ∀ x ∈ U, ‖selfDualFieldStrength e A x‖ ≤ K 0
  integrableOn_and_integral_le : IntegrableOn (j 0) U ∧ (∫ x in U, j 0 x) ≤ K 0
  iteratedDerivNormSq_fieldStrength_le : ∀ k, ∀ x ∈ U, ∑ a, ∑ b, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y a b) x ≤ j k x
  integral_ball_sub_normSq_le : ∀ y ρ, 0 < ρ → ball y (2 * ρ) ⊆ U → (∫ x in ball y ρ, (j 0 x - ‖fieldStrength e A x‖ ^ 2)) ≤ K 0 * ρ

structure DomainSectionControl (P : QuaternionicRepresentation r s V) (K : ℕ → ℝ) (e : Frame) (A : GaugePotential r s) (U : Set RealFourSpace) (j : ℕ → RealFourSpace → ℝ)
    (w : RealFourSpace → DeformationDomainFiber r s V) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w U
  norm_le : ∀ x ∈ U, ‖w x‖ ≤ K 0
  iteratedDerivNormSq_succ_le : ∀ k, ∀ x ∈ U, iteratedCovariantDerivNormSq e (P.domainFiberConnection e A) (k + 1) w x ≤ K k * (1 + ∑ i ∈ Finset.range (k + 1), j i x)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def HasLocalUniformControl [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    (Rg : (B' : B.EquivalentOffFinite) → StabilizedConfiguration 𝒜 r s V p.numWords → Prop) : Prop :=
  (∀ B' z, Rg B' z → ∀ i, (B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration (p.word i) ∈ B'.1.positiveFieldCocycle.smoothSections) ∧
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ R > 0, R ≤ 1 ∧ ball x R ⊆ 𝒜.chartTarget a ∧ ∃ C K, ∀ B' z, Rg B' z →
    ∃ j, JetDensityControl C K ((𝒟.metric z.time).frame a) (z.configuration.potential a) (ball x R) j ∧ ∀ i,
      DomainSectionControl P K ((𝒟.metric z.time).frame a) (z.configuration.potential a) (ball x R) j ((B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration (p.word i) a)

def IsBoundedSolution [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (κ : ℝ) (B' : B.EquivalentOffFinite)
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) : Prop :=
  z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ z.time ∈ Icc (-1 : ℝ) 2 ∧ 𝒜.IsNormBoundedBy z.configuration.matterField κ ∧ ‖z.spinorParameter‖ ≤ 1 ∧ ‖z.curvatureParameter‖ ≤ 1 ∧
    TopologicalChargeGE 𝒟 B' z.time z.configuration.potential ∧ 𝒜.IsNormBoundedBy ((𝒟.metric z.time).localSelfDualCurvature z.configuration.potential) κ ∧
    ∀ i, ∀ w ∈ (p.word i).subwords, 𝒜.IsNormBoundedBy ((B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration w) κ
end

def StabilizedSolutionsControlled : Prop := ForallDeformationPathWithSetup fun _ _ _ _ _ _ _ _ _ P _ B _ 𝒟 => ∀ p κ, p.IsAdmissible B → p.extension.IsAdmissible P →
  HasLocalUniformControl 𝒟 p (IsBoundedSolution 𝒟 p κ)

def UniformSurjectivity : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ _ 𝒜 B _ 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) κ, p.IsAdmissible B →
  ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) z B' z' (S : Finset X) g m,
  BoundedSolutionFamily (l : Filter ι) 𝒟 p κ Bn z → IsSolutionFamilyLimit l 𝒟 p Bn z B' z' S g m → p.IsBlockwiseSurjective (B'.metric 𝒟.metric z'.time) z'.configuration →
  ∀ u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V), (∀ᶠ n in (l : Filter ι), u n ∈ (Bn n).1.positiveFieldCocycle.smoothSections ∧
      ((Bn n).metric 𝒟.metric (z n).time).l2NormSq (u n) ≤ 1) →
    Tendsto (fun n => ((Bn n).metric 𝒟.metric (z n).time).l2NormSq (((Bn n).metric 𝒟.metric (z n).time).localDeformationOperator (z n).configuration.potential (u n))) l (𝓝 0) →
    (∀ i, Tendsto (fun n => ((Bn n).metric 𝒟.metric (z n).time).l2Inner (fun a x => (u n a x).fst)
        fun a x => (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a x).fst) l (𝓝 0) ∧
      Tendsto (fun n => ((Bn n).metric 𝒟.metric (z n).time).l2Inner (fun a x => (u n a x).snd)
        fun a x => (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a x).snd) l (𝓝 0)) →
    Tendsto (fun n => ((Bn n).metric 𝒟.metric (z n).time).l2NormSq (u n)) l (𝓝 0)

namespace QuaternionicRepresentation
variable (P : QuaternionicRepresentation r s V)
def domainFiberAction (k : SpinGaugeMonoid r s) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd (P.positiveAction k ∘L orthogonalSumFst _ _)
  (orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L orthogonalSumSnd _ _) ∘L orthogonalSumSnd _ _)
def targetFiberAction (k : SpinGaugeMonoid r s) : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V := orthogonalSumProd (P.negativeAction k ∘L orthogonalSumFst _ _)
  (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L orthogonalSumSnd _ _)
end QuaternionicRepresentation

def DeformationOperatorIsCovariantFirstOrder : Prop := ForallRepresentation fun r s V _ _ P _ => IsAnticommutingSymbol P.deformationSymbol ∧ IsAnticommutingSymbol P.adjointDeformationSymbol ∧ IsAnticommutingSymbol P.adjointSymbol ∧
  ∀ (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s),
    (e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → HasParallelAnticommutingSymbol e U (P.domainFiberConnection e A) (P.targetFiberConnection e A) P.deformationSymbol P.adjointDeformationSymbol ∧
      (P.domainFiberConnection e A).IsMetricOn U ∧ (P.targetFiberConnection e A).IsMetricOn U) ∧
    (∀ (u : RealFourSpace → DeformationDomainFiber r s V) x, DifferentiableAt ℝ u x →
      P.unperturbedDeformationOperator e A u x = covariantFirstOrderOperator e (P.domainFiberConnection e A) P.deformationSymbol u x) ∧
    ∀ (χ : RealFourSpace → DeformationTargetFiber r s V) x, DifferentiableAt ℝ χ x →
      P.adjointChiralCodiffOperator e A χ x = -covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol χ x

def FiberActionProperties : Prop := ForallRepresentation fun r s V _ _ P _ => P.domainFiberAction 1 = 1 ∧ P.targetFiberAction 1 = 1 ∧
  ContDiff ℝ ∞ P.domainFiberAction ∧ ContDiff ℝ ∞ P.targetFiberAction ∧ ContDiff ℝ ∞ (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → _) ∧
  (∀ g u, P.positiveGaugeAction g u = P.domainFiberAction (1, 1, g) u) ∧ (∀ g χ, P.negativeGaugeAction g χ = P.targetFiberAction (1, 1, g) χ) ∧
  (∀ k k', P.domainFiberAction (k * k') = P.domainFiberAction k * P.domainFiberAction k' ∧ P.targetFiberAction (k * k') = P.targetFiberAction k * P.targetFiberAction k') ∧
  ∀ k ∈ unitary (SpinGaugeMonoid r s), (∀ u v, ⟪P.domainFiberAction k u, P.domainFiberAction k v⟫ = ⟪u, v⟫) ∧
    (∀ u v, ⟪P.targetFiberAction k u, P.targetFiberAction k v⟫ = ⟪u, v⟫) ∧
    (∀ u v, ⟪(P.domainFiberAction k u).fst, (P.domainFiberAction k v).fst⟫ = ⟪u.fst, v.fst⟫) ∧
    ∀ u v, ⟪(P.domainFiberAction k u).snd, (P.domainFiberAction k v).snd⟫ = ⟪u.snd, v.snd⟫

def DeformationOperatorCovariant : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (e e' : Frame) (U U' : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace)
  (k : RealFourSpace → SpinGaugeMonoid r s) (A A' : GaugePotential r s), IsTransition e U e' U' ψ k → ContDiffOn ℝ ∞ A' U' →
  (∀ x ∈ U, A x = transitionPotential e ψ k A' x) →
  IsParallel e U ((P.domainFiberConnection e' A').pullback ψ (SpinGaugeMonoid.frameChange k)) (P.domainFiberConnection e A) (fun x => P.domainFiberAction (k x)) ∧
  IsParallel e U ((P.targetFiberConnection e' A').pullback ψ (SpinGaugeMonoid.frameChange k)) (P.targetFiberConnection e A) (fun x => P.targetFiberAction (k x)) ∧
  (∀ u' : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ u' U' → ∀ x ∈ U,
    P.unperturbedDeformationOperator e A (fun y => P.domainFiberAction (k y) (u' (ψ y))) x = P.targetFiberAction (k x) (P.unperturbedDeformationOperator e' A' u' (ψ x)) ∧
    ‖covariantDeriv e (P.domainFiberConnection e A) (fun y => P.domainFiberAction (k y) (u' (ψ y))) x‖ =
      ‖covariantDeriv e' (P.domainFiberConnection e' A') u' (ψ x)‖) ∧
  ∀ χ' : RealFourSpace → DeformationTargetFiber r s V, ContDiffOn ℝ ∞ χ' U' → ∀ x ∈ U,
    P.adjointChiralCodiffOperator e A (fun y => P.targetFiberAction (k y) (χ' (ψ y))) x = P.domainFiberAction (k x) (P.adjointChiralCodiffOperator e' A' χ' (ψ x))

def ConnectionContinuousDependence : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (U : Set RealFourSpace)
  (e : ι → Frame) (e' : Frame) (A : ι → GaugePotential r s) (A' : GaugePotential r s), e'.IsSmoothOn U →
  TendstoSmoothLocally (l : Filter ι) U e e' → TendstoSmoothLocally (l : Filter ι) U A A' →
  TendstoSmoothLocally (l : Filter ι) U (fun n => P.negativeSpinorConnection (e n) (A n)) (P.negativeSpinorConnection e' A') ∧
  TendstoSmoothLocally (l : Filter ι) U (fun n => P.domainFiberConnection (e n) (A n)) (P.domainFiberConnection e' A') ∧
  TendstoSmoothLocally (l : Filter ι) U (fun n => P.targetFiberConnection (e n) (A n)) (P.targetFiberConnection e' A') ∧
  TendstoSmoothLocally (l : Filter ι) U (fun n => fieldStrength (e n) (A n)) (fieldStrength e' A') ∧
  TendstoSmoothLocally (l : Filter ι) U (fun n => coordinatePotential (e n) (A n)) (coordinatePotential e' A') ∧
  (∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x ρ) e)

def LinearSolutionJetDensityInequalities : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (γ : Fin 4 → W →L[ℝ] W') (K : ℕ → ℝ), IsAnticommutingSymbol γ →
  ∃ (C : ℕ → ℝ → ℝ) (κ : ℕ → ℝ), ∀ (e : Frame) (U O : Set RealFourSpace) (b : RealFourSpace → W →L[ℝ] W') (h : RealFourSpace → W')
    (u : RealFourSpace → W), e.IsSmoothOn O → IsOpen U → U ⊆ O → ContDiffOn ℝ ∞ b O → ContDiffOn ℝ ∞ h O →
    ContDiffOn ℝ ∞ u U → (∀ k, FrameBoundedOn e U k (K k) ∧ ∀ x ∈ U,
      ‖iteratedFDeriv ℝ k b x‖ ≤ K k ∧ ‖iteratedFDeriv ℝ k h x‖ ≤ K k) →
    (∀ x ∈ U, firstOrderOperatorWithPotential e γ b u x = h x) →
    (∀ N, JetDensityInequalities C N e U (κ N) fun k => iteratedCovariantDerivNormSq e (0 : Connection W) k u) ∧ ∀ x ∈ U,
      ‖sumCovariantDerivSq e (0 : Connection W) u x‖ ≤ κ 0 * (1 + ‖u x‖ + √(iteratedCovariantDerivNormSq e (0 : Connection W) 1 u x))

def FirstOrderSquareIntegrableRemovablePoint : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (γ : Fin 4 → W →L[ℝ] W') (e : Frame) (z : RealFourSpace) (R : ℝ)
  (b : RealFourSpace → W →L[ℝ] W') (h : RealFourSpace → W') (u : RealFourSpace → W), IsAnticommutingSymbol γ → e.IsSmoothOn (ball z R) →
  ContDiffOn ℝ ∞ b (ball z R) → ContDiffOn ℝ ∞ h (ball z R) → ContDiffOn ℝ ∞ u (ball z R \ {z}) →
  (∀ x ∈ ball z R \ {z}, firstOrderOperatorWithPotential e γ b u x = h x) → IntegrableOn (fun y => ‖u y‖ ^ 2) (ball z R) →
  ∃ u', ContDiffOn ℝ ∞ u' (ball z R) ∧ EqOn u' u (ball z R \ {z})

def LocalLimitOffFinite : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (γ : Fin 4 → W →L[ℝ] W') (ι : Type) (l : Ultrafilter ι)
  (U S : Set RealFourSpace) (e : ι → Frame) (e' : Frame) (b : ι → RealFourSpace → W →L[ℝ] W') (b' : RealFourSpace → W →L[ℝ] W')
  (h' : RealFourSpace → W') (u : ι → RealFourSpace → W) (μ : RealFourSpace → ℝ) (E : ℝ), IsAnticommutingSymbol γ → S.Finite → e'.IsSmoothOn U →
  TendstoSmoothLocally (l : Filter ι) (U \ S) e e' → TendstoSmoothLocally (l : Filter ι) (U \ S) b b' → ContDiffOn ℝ ∞ b' U →
  TendstoSmoothLocally (l : Filter ι) (U \ S) (fun n => firstOrderOperatorWithPotential (e n) γ (b n) (u n)) h' → ContDiffOn ℝ ∞ h' U →
  (∀ x ∈ U \ S, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (u n) (ball x ρ)) →
  ContinuousOn μ U → (∀ x ∈ U, 0 < μ x) →
  (∀ Q ⊆ U \ S, IsCompact Q → ∀ η > 0, ∀ᶠ n in (l : Filter ι), (∫ y in Q, ‖u n y‖ ^ 2 * μ y) ≤ E + η) →
  ∃ u', ContDiffOn ℝ ∞ u' U ∧ TendstoSmoothLocally (l : Filter ι) (U \ S) u u' ∧ (∀ x ∈ U, firstOrderOperatorWithPotential e' γ b' u' x = h' x) ∧
    IntegrableOn (fun y => ‖u' y‖ ^ 2 * μ y) U ∧ (∫ y in U, ‖u' y‖ ^ 2 * μ y) ≤ E ⊔ 0

def TendstoSmoothLocallyClosureProperties : Prop := ∀ (ι E W W' W'' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] [NormedAddCommGroup W'']
  [NormedSpace ℝ W''] [FiniteDimensional ℝ W''] (l : Ultrafilter ι) (U : Set E),
  (∀ (f g : ι → E → W) f' g', TendstoSmoothLocally (l : Filter ι) U f f' → EqOn g' f' U →
    (∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (g n) (f n) (ball x ρ)) → TendstoSmoothLocally (l : Filter ι) U g g') ∧
  (∀ f' : E → W, IsOpen U → ContDiffOn ℝ ∞ f' U → TendstoSmoothLocally (l : Filter ι) U (fun _ => f') f') ∧
  (∀ (c : ι → W) c', IsOpen U → Tendsto c l (𝓝 c') → TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) fun _ => c') ∧
  (∀ (f : ι → E → W) f' (g : ι → E → W') g', TendstoSmoothLocally (l : Filter ι) U f f' → TendstoSmoothLocally (l : Filter ι) U g g' →
    TendstoSmoothLocally (l : Filter ι) U (fun n x => (f n x, g n x)) (fun x => (f' x, g' x)) ∧
    ∀ β : W →L[ℝ] W' →L[ℝ] W'',
      TendstoSmoothLocally (l : Filter ι) U (fun n x => β (f n x) (g n x)) fun x => β (f' x) (g' x)) ∧
  (∀ (f g : ι → E → W) f' g', TendstoSmoothLocally (l : Filter ι) U f f' → TendstoSmoothLocally (l : Filter ι) U g g' →
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x + g n x) fun x => f' x + g' x) ∧
  (∀ (f : ι → E → W) f' (O : Set W) (φ : ι → W → W') φ', TendstoSmoothLocally (l : Filter ι) U f f' →
    TendstoSmoothLocally (l : Filter ι) O φ φ' → MapsTo f' U O →
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ n (f n x)) fun x => φ' (f' x)) ∧
  (∀ (f : ι → E → W) f', (∀ x ∈ U, ∃ O, x ∈ O ∧ TendstoSmoothLocally (l : Filter ι) O f f') → IsOpen U →
    TendstoSmoothLocally (l : Filter ι) U f f') ∧
  (∀ (κ : Type) [Fintype κ] (f : ι → E → κ → W) f', IsOpen U →
    (TendstoSmoothLocally (l : Filter ι) U f f' ↔ ∀ a, TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x a) fun x => f' x a)) ∧
  (∀ (f : ι → E → W) (c : ι → ℝ), IsOpen U → LocallyUniformContDiffBounded (l : Filter ι) U f → Tendsto c l (𝓝 0) →
    TendstoSmoothLocally (l : Filter ι) U (fun n x => c n • f n x) fun _ => 0) ∧
  ∀ (f : ι → E → W) f' (y : ι → E) y', TendstoSmoothLocally (l : Filter ι) U f f' → y' ∈ U → Tendsto y l (𝓝 y') →
    Tendsto (fun n => f n (y n)) l (𝓝 (f' y'))

end MonopoleEquations
