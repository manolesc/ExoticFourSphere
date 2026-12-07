import MonopoleEquations.LinearizationLimits.LinearizedOperators
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def DeformationOperatorLocalCalculus : Prop := ForallRepresentation fun r s V _ _ P _ =>
  (∀ e A (u : RealFourSpace → DeformationDomainFiber r s V) x, DifferentiableAt ℝ u x → P.unperturbedDeformationOperator e A u x = covariantFirstOrderOperator e (P.domainFiberConnection e A) P.deformationSymbol u x) ∧
  (∀ e A (u : RealFourSpace → DeformationTargetFiber r s V) x, DifferentiableAt ℝ u x → P.adjointChiralCodiffOperator e A u x = -covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol u x) ∧
  (∀ e U A, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → HasParallelAnticommutingSymbol e U (P.domainFiberConnection e A) (P.targetFiberConnection e A) P.deformationSymbol P.adjointDeformationSymbol ∧
    (P.domainFiberConnection e A).IsMetricOn U ∧ (P.targetFiberConnection e A).IsMetricOn U) ∧
  (∀ e (A α : GaugePotential r s) x, (∀ i, P.domainFiberConnection e (A + α) x i = P.domainFiberConnection e A x i + P.infinitesimalActionDomain (α x i) ∧
      P.targetFiberConnection e (A + α) x i = P.targetFiberConnection e A x i + P.infinitesimalActionTarget (α x i)) ∧
    (∀ u, P.unperturbedDeformationOperator e (A + α) u x = P.unperturbedDeformationOperator e A u x + P.deformationOperatorPerturbation (α x) (u x)) ∧
    ∀ u, P.adjointChiralCodiffOperator e (A + α) u x = P.adjointChiralCodiffOperator e A u x + P.adjointOperatorPerturbation (α x) (u x)) ∧
  (∃ (Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) (Lm : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V)
    (Cp : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V) (Cm : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V),
    (∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ ∧ Lm ξ = P.infinitesimalActionTarget ξ) ∧ ∀ α, Cp α = P.deformationOperatorPerturbation α ∧ Cm α = P.adjointOperatorPerturbation α) ∧
  (∀ α u χ, ⟪P.deformationOperatorPerturbation α u, χ⟫ = ⟪u, P.adjointOperatorPerturbation α χ⟫) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra r s), (∀ u, ‖P.positiveGaugeAction g u‖ = ‖u‖) ∧ (∀ χ, ‖P.negativeGaugeAction g χ‖ = ‖χ‖) ∧ ∀ h ∈ unitary (GaugeAmbientAlgebra r s),
    (∀ u, P.positiveGaugeAction (g * h) u = P.positiveGaugeAction g (P.positiveGaugeAction h u)) ∧ ∀ χ, P.negativeGaugeAction (g * h) χ = P.negativeGaugeAction g (P.negativeGaugeAction h χ)) ∧
  (∃ (Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) (Gm : GaugeAmbientAlgebra r s → DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V), ContDiff ℝ ∞ Gp ∧
    ContDiff ℝ ∞ Gm ∧ Gp 1 = 1 ∧ Gm 1 = 1 ∧ (∀ g u, Gp g u = P.positiveGaugeAction g u) ∧ ∀ g u, Gm g u = P.negativeGaugeAction g u) ∧
  (∀ e U A g, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → IsSmoothUnitaryOn g U → ∀ x ∈ U,
    (∀ u : RealFourSpace → DeformationDomainFiber r s V, DifferentiableAt ℝ u x →
      P.unperturbedDeformationOperator e (gaugeTransform e g A) (fun y => P.positiveGaugeAction (g y) (u y)) x = P.negativeGaugeAction (g x) (P.unperturbedDeformationOperator e A u x) ∧
      ∀ i, covariantDerivAlong e (P.domainFiberConnection e (gaugeTransform e g A)) i (fun y => P.positiveGaugeAction (g y) (u y)) x =
        P.positiveGaugeAction (g x) (covariantDerivAlong e (P.domainFiberConnection e A) i u x)) ∧
    ∀ u : RealFourSpace → DeformationTargetFiber r s V, DifferentiableAt ℝ u x →
      P.adjointChiralCodiffOperator e (gaugeTransform e g A) (fun y => P.negativeGaugeAction (g y) (u y)) x = P.positiveGaugeAction (g x) (P.adjointChiralCodiffOperator e A u x))
def CompositeOperatorCurvatureBound : Prop := ForallRepresentation fun r s V _ _ P _ => ∃ C : ℝ, 0 < C ∧ ∀ e U A, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
  ∀ x ∈ U, (∀ u : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ u U →
    ‖P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x + divCovariantDeriv e (P.domainFiberConnection e A) u x‖ ≤ C * (‖selfDualFieldStrength e A x‖ + ‖e.curvatureAsTensor x‖) * ‖u x‖) ∧
  ∀ i j, ‖curvature e (P.domainFiberConnection e A) x i j‖ ≤ C * (‖fieldStrength e A x‖ + ‖e.curvatureAsTensor x‖)
def CurvatureVolumeBounded : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ _ _ _ _ _ 𝒜 _ M => ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (-1 : ℝ) 2,
  𝒜.IsNormBoundedBy (fun a => ((M t).frame a).curvatureAsTensor) C ∧ (M t).frameGeometry.integral (fun _ _ => 1) ≤ C ∧
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, |((M t).frame a).scalarCurvature x| ≤ C ∧ ∀ j k, |((M t).frame a).contractedCurvature x j k| ≤ C) ∧
  ∀ t' ∈ Icc (-1 : ℝ) 2, ∀ f, 𝒜.IsContinuous f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) →
    (M t).frameGeometry.integral f ≤ C * (M t').frameGeometry.integral f
def DeformationOperatorGlobalProperties : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B M => B.positiveFieldCocycle.IsOrthogonalCocycle ∧ B.negativeFieldCocycle.IsOrthogonalCocycle ∧ B.cotangentAdjointCocycle.IsOrthogonalCocycle ∧
  (∀ (α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))), B.cotangentAdjointCocycle.IsSmoothSection α →
    (∀ u, B.positiveFieldCocycle.IsSmoothSection u → B.negativeFieldCocycle.IsSmoothSection fun a x => P.deformationOperatorPerturbation (α a x) (u a x)) ∧
    ∀ u, B.negativeFieldCocycle.IsSmoothSection u → B.positiveFieldCocycle.IsSmoothSection fun a x => P.adjointOperatorPerturbation (α a x) (u a x)) ∧
  (∀ u : 𝒜.LocalFamily (DeformationDomainFiber r s V), B.positiveFieldCocycle.IsSmoothSection u ↔ B.positiveActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧
    B.adjointCocycle.IsSmoothSection (fun a x => (u a x).snd.fst) ∧ (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x => (u a x).snd.snd) ∧
  (∀ u : 𝒜.LocalFamily (DeformationTargetFiber r s V), B.negativeFieldCocycle.IsSmoothSection u ↔ B.negativeActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧
    B.cotangentAdjointCocycle.IsSmoothSection fun a x => (u a x).snd) ∧
  (∀ u : 𝒜.LocalFamily (ConfigurationFibre r s V), B.configCocycle.IsSmoothSection u ↔ B.cotangentAdjointCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧
    B.positiveActionCocycle.IsSmoothSection fun a x => (u a x).snd) ∧
  (∀ u : 𝒜.LocalFamily (EquationFibre r s V), B.equationCocycle.IsSmoothSection u ↔ (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (fun a x => (u a x).fst) ∧
    B.negativeActionCocycle.IsSmoothSection fun a x => (u a x).snd) ∧
  ∀ A, M.IsConnection A → B.positiveFieldCocycle.IsMetricConnection M.frameGeometry (fun a => P.domainFiberConnection (M.frame a) (A a)) ∧
    B.negativeFieldCocycle.IsMetricConnection M.frameGeometry (fun a => P.targetFiberConnection (M.frame a) (A a)) ∧
    (∀ u, B.positiveFieldCocycle.IsSmoothSection u → B.negativeFieldCocycle.IsSmoothSection (M.localDeformationOperator A u)) ∧ (∀ u, B.negativeFieldCocycle.IsSmoothSection u → B.positiveFieldCocycle.IsSmoothSection (M.localDeformationAdjoint A u)) ∧
    ∀ u χ, B.positiveFieldCocycle.IsSmoothSection u → B.negativeFieldCocycle.IsSmoothSection χ → M.l2Inner (M.localDeformationOperator A u) χ = M.l2Inner u (M.localDeformationAdjoint A χ)
def ExistsResolventOnSections : Prop := ForallMetric fun _ _ _ _ _ _ _ _ _ _ _ _ B M => ∀ m A, 0 < m → M.IsConnection A →
  ∃ Dp Dm T, M.RealizesOperatorsAndResolvent m A Dp Dm T ∧ IsAnticommutingSymbolOp M.frameGeometry Dp ∧ IsAnticommutingSymbolOp M.frameGeometry Dm ∧
    ∀ (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (σ' : InnerProductScale B.negativeFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral M.frameGeometry σ → ZerothInnerEqIntegral M.frameGeometry σ' →
      σ.IsAdmissible ∧ σ'.IsAdmissible ∧ InnerProductScale.IsElliptic σ σ' Dp Dm ∧ (∀ k, σ.IsBoundedLinear σ k (k + 2) T) ∧ InnerProductScale.IsOrderZeroWithAdjoint σ σ T T ∧
      InnerProductScale.IsOrderZeroWithAdjoint σ' σ (T ∘ₗ Dm) (Dp ∘ₗ T) ∧
      ∀ f, m * σ.levelNorm 0 (T f) ≤ σ.levelNorm 0 f ∧ m * σ'.levelNorm 0 (Dp (T f)) ^ 2 ≤ σ.levelNorm 0 f ^ 2
def ShiftedInverseCharacterization : Prop := ForallMetric fun _ _ _ _ _ _ _ _ _ _ _ 𝒜 B M => ∀ m A, 0 < m → M.IsConnection A →
  (∀ f u, M.IsShiftedCompositeOperatorSolution m A f u → u = M.shiftedCompositeOperatorInverse m A f ∧ B.positiveFieldCocycle.IsSmoothSection f) ∧
  ∀ f, B.positiveFieldCocycle.IsSmoothSection f → M.IsShiftedCompositeOperatorSolution m A f (M.shiftedCompositeOperatorInverse m A f) ∧
    (∀ A' f', 𝒜.EqOnTargets A' A → 𝒜.EqOnTargets f' f → M.shiftedCompositeOperatorInverse m A' f' = M.shiftedCompositeOperatorInverse m A f) ∧
    (∀ f' (c : ℝ), B.positiveFieldCocycle.IsSmoothSection f' → M.shiftedCompositeOperatorInverse m A (f + c • f') = M.shiftedCompositeOperatorInverse m A f + c • M.shiftedCompositeOperatorInverse m A f' ∧
      M.l2Inner (M.shiftedCompositeOperatorInverse m A f) f' = M.l2Inner f (M.shiftedCompositeOperatorInverse m A f')) ∧
    m ^ 2 * M.l2NormSq (M.shiftedCompositeOperatorInverse m A f) ≤ M.l2NormSq f ∧ m * M.l2NormSq (M.localDeformationOperator A (M.shiftedCompositeOperatorInverse m A f)) ≤ M.l2NormSq f ∧
    (∀ χ, B.negativeFieldCocycle.IsSmoothSection χ → m * M.l2NormSq (M.shiftedCompositeOperatorInverse m A (M.localDeformationAdjoint A χ)) ≤ M.l2NormSq χ) ∧
    ((∀ a, ∀ x ∈ 𝒜.chartTarget a, (f a x).fst = 0) → ∀ a x, (M.shiftedCompositeOperatorInverse m A f a x).fst = 0) ∧
    ((∀ a, ∀ x ∈ 𝒜.chartTarget a, (f a x).snd = 0) → ∀ a x, (M.shiftedCompositeOperatorInverse m A f a x).snd = 0)
def SourcesAreSmoothSections : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B _ =>
  (∀ o : LinearBundleMap 𝒜 r s V, o.IsAdmissible B → (∀ B', HasSameSpinTransitions B B' → o.IsAdmissible B') ∧
    (∀ u, B.positiveFieldCocycle.IsSmoothSection u → B.positiveFieldCocycle.IsSmoothSection fun a x => o.apply P a x (u a x)) ∧
    (∃ (L : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) (C : ℝ), 𝒜.IsSmooth L ∧ (∀ a x u, L a x u = o.apply P a x u) ∧ 𝒜.IsNormBoundedBy L C) ∧
    ∀ a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ u, o.apply P a x (P.positiveGaugeAction g u) = P.positiveGaugeAction g (o.apply P a x u)) ∧
  (∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → (∀ B', HasSameSpinTransitions B B' → w.IsAdmissible B') ∧ ∀ w' ∈ w.subwords, w'.IsAdmissible B ∧ ∀ w'' ∈ w'.subwords, w'' ∈ w.subwords) ∧
  (∀ w : OperatorWord 𝒜 r s V, w ∈ w.subwords) ∧
  (∀ u v, B.positiveFieldCocycle.IsSmoothSection u → B.positiveFieldCocycle.IsSmoothSection v →
    B.positiveFieldCocycle.IsSmoothSection (fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (u a x).fst (v a x).fst))) ∧
    B.positiveFieldCocycle.IsSmoothSection fun a x => orthogonalSumMk (P.infinitesimalAction (u a x).snd.fst (v a x).fst) 0) ∧
  (∀ b, B.positiveFieldCocycle.IsSmoothSection fun _ _ => orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0)) ∧
  (∃ (Q₁ Q₂ : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V), (∀ u v, Q₁ u v = orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 u.fst v.fst)) ∧
    Q₂ u v = orthogonalSumMk (P.infinitesimalAction u.snd.fst v.fst) 0) ∧ ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ u v,
      Q₁ (P.positiveGaugeAction g u) (P.positiveGaugeAction g v) = P.positiveGaugeAction g (Q₁ u v) ∧ Q₂ (P.positiveGaugeAction g u) (P.positiveGaugeAction g v) = P.positiveGaugeAction g (Q₂ u v)) ∧
  ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ b, P.positiveGaugeAction g (orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0)) = orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0)
def WordValuesAreSections : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ m c, 0 < m → M.IsSmoothConfigurationSection c →
  (∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → M.wordValue m c w ∈ B.positiveFieldCocycle.smoothSections ∧ B.positiveFieldCocycle.IsSmoothSection (w.sourceTerm P (M.wordValue m c)) ∧
    (w ≠ .field → M.wordValue m c w = M.shiftedCompositeOperatorInverse m c.potential (w.sourceTerm P (M.wordValue m c)) ∧
      M.IsShiftedCompositeOperatorSolution m c.potential (w.sourceTerm P (M.wordValue m c)) (M.wordValue m c w)) ∧
    ∀ c', M.IsSmoothConfigurationSection c' → 𝒜.EqOnTargets c'.potential c.potential → 𝒜.EqOnTargets c'.matterField c.matterField → M.wordValue m c' w = M.wordValue m c w) ∧
  ∀ p : ThickeningChoice 𝒜 r s V, p.shift = m → p.IsAdmissible B → ∀ γ, p.wordCombination M c γ ∈ B.positiveFieldCocycle.smoothSections
def WordValuesNaturalUnderIsomorphism : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ (B' : LiftedPrincipalBundle P 𝒜) (h : HasSameSpinTransitions B B') g,
  IsBundleIsomorphism B B' g → (∀ c, M.IsSmoothConfiguration c → (M.ofSameSpinTransitions h).IsSmoothConfiguration (M.applyGauge g c)) ∧
  (∀ u, B.positiveFieldCocycle.IsSmoothSection u → B'.positiveFieldCocycle.IsSmoothSection fun a x => P.positiveGaugeAction (g a x) (u a x)) ∧
  (∀ u, B.negativeFieldCocycle.IsSmoothSection u → B'.negativeFieldCocycle.IsSmoothSection fun a x => P.negativeGaugeAction (g a x) (u a x)) ∧
  ∀ m c c', 0 < m → M.IsSmoothConfigurationSection c → (M.ofSameSpinTransitions h).IsSmoothConfigurationSection c' → 𝒜.EqOnTargets c'.potential (M.applyGauge g c).potential →
    𝒜.EqOnTargets c'.matterField (M.applyGauge g c).matterField → ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B →
    𝒜.EqOnTargets ((M.ofSameSpinTransitions h).wordValue m c' w) fun a x => P.positiveGaugeAction (g a x) (M.wordValue m c w a x)
def IsLargeShift {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (b m : ℝ) : Prop := 1 ≤ m ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) A,
  (B'.metric M t).IsConnection A → 𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature A) b → ∀ f C, B'.1.positiveFieldCocycle.IsSmoothSection f → 𝒜.IsNormBoundedBy f C →
    𝒜.IsNormBoundedBy ((B'.metric M t).shiftedCompositeOperatorInverse m A f) C
def ExistsLargeShift : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ _ _ _ _ _ _ _ M => ∀ b, ∃ m, IsLargeShift M b m
def WordValuesUniformlyBounded : Prop := ForallSmoothMetricPath fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ b m, IsLargeShift M b m → ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B →
  ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) c, (B'.metric M t).IsSmoothConfigurationSection c → 𝒜.IsNormBoundedBy c.matterField b → 𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b →
    ∀ w' ∈ w.subwords, 𝒜.IsNormBoundedBy ((B'.metric M t).wordValue m c w') C ∧ 𝒜.IsNormBoundedBy (w'.sourceTerm P ((B'.metric M t).wordValue m c)) C
def CovariantDerivL2Estimate : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ _ _ _ _ _ 𝒜 B M => ∀ b, ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) A,
  (B'.metric M t).IsConnection A → 𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature A) b → ∀ u, B'.1.positiveFieldCocycle.IsSmoothSection u →
    (M t).l2NormSq ((M t).localCovariantDeriv A u) ≤ (M t).l2NormSq ((M t).localDeformationOperator A u) + C * (M t).l2NormSq u
def UniformL4Bound : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ X _ _ _ _ 𝒜 _ M => ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2,
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) Γ,
  κ.IsOrthogonalCocycle → κ.IsMetricConnection (M t).frameGeometry Γ → ∀ u, κ.IsSmoothSection u →
    (M t).integralNormPowFour u ≤ C * ((M t).l2NormSq u + (M t).l2NormSq fun a => covariantDeriv ((M t).frame a) (Γ a) (u a)) ^ 2
def SmallMassNearFiniteSets : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ X _ _ _ _ 𝒜 _ M => ∀ (S : Finset X), ∀ ε > 0, ∃ φ : X → ℝ,
  Continuous φ ∧ (∀ q, 0 ≤ φ q ∧ φ q ≤ 1) ∧ (∀ᶠ q in 𝓝ˢ (↑S : Set X), φ q = 1) ∧ ∀ t ∈ Icc (-1 : ℝ) 2,
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) Γ,
  κ.IsOrthogonalCocycle → κ.IsMetricConnection (M t).frameGeometry Γ → ∀ u, κ.IsSmoothSection u →
    (M t).frameGeometry.integral (fun a x => 𝒜.localize φ a x * ‖u a x‖ ^ 2) ≤
      ε * ((M t).l2NormSq u + (M t).l2NormSq fun a => covariantDeriv ((M t).frame a) (Γ a) (u a))
def L4GradientBoundOfBoundedSection : Prop := ∀ κ₀ : ℝ, ∃ C : ℝ, ForallMetric fun _ _ _ _ _ _ _ _ _ _ _ 𝒜 _ M =>
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) Γ
    (ρ : 𝒜.LocalFamily ℝ), κ.IsOrthogonalCocycle → κ.IsMetricConnection M.frameGeometry Γ → 𝒜.IsContinuous ρ → M.l2NormSq ρ ≤ κ₀ →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, ‖curvature (M.frame a) (Γ a) x i j‖ ≤ ρ a x ∧ |(M.frame a).contractedCurvature x i j| ≤ ρ a x) →
    ∀ u, κ.IsSmoothSection u → 𝒜.IsNormBoundedBy u κ₀ → M.l2NormSq (fun a => divCovariantDeriv (M.frame a) (Γ a) (u a)) ≤ κ₀ →
    M.integralNormPowFour (fun a => covariantDeriv (M.frame a) (Γ a) (u a)) ≤ C
def L4CovariantDerivBound : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ _ _ _ _ _ 𝒜 B M => ∀ κ, ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) A,
  (B'.metric M t).IsConnection A → (M t).l2NormSq ((M t).localCurvature A) ≤ κ → ∀ u, B'.1.positiveFieldCocycle.IsSmoothSection u → 𝒜.IsNormBoundedBy u κ →
    (M t).l2NormSq ((M t).localDeformationAdjoint A ((M t).localDeformationOperator A u)) ≤ κ →
    (M t).integralNormPowFour ((M t).localCovariantDeriv A u) ≤ C ∧ (M t).integralNormPowFour ((M t).localDeformationOperator A u) ≤ C
def WordValueDerivIsOrderZero : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ _ 𝒜 B M => ∀ m c, 0 < m → M.IsSmoothConfigurationSection c →
  ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∃ (K : B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) (Ks : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections),
    (∀ u, (K u).1 = M.wordValueDeriv m c u.1 w) ∧ ∀ (σ : InnerProductScale B.configCocycle.smoothSections) (σ' : InnerProductScale B.positiveFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
      ZerothInnerEqIntegral M.frameGeometry σ → ZerothInnerEqIntegral M.frameGeometry σ' → InnerProductScale.IsOrderZeroWithAdjoint σ σ' K Ks
def BundleMapOrderZeroWithAdjoint : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜)
  (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W'),
  κ.IsOrthogonalCocycle → κ'.IsOrthogonalCocycle → ∀ L : 𝒜.LocalFamily (W →L[ℝ] W'), 𝒜.IsSmooth L →
  (∀ u, κ.IsSmoothSection u → κ'.IsSmoothSection fun a x => L a x (u a x)) →
  ∃ (K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections),
    (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = L a x (u.1 a x)) ∧
    (∀ v a, ∀ x ∈ 𝒜.chartTarget a, ∀ w, ⟪(Ks v).1 a x, w⟫ = ⟪v.1 a x, L a x w⟫) ∧
    ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral G σ → ZerothInnerEqIntegral G σ' → InnerProductScale.IsOrderZeroWithAdjoint σ σ' K Ks
def WordValueDerivUniformL2Bound : Prop := ForallSmoothMetricPath fun r s V _ _ _ _ _ _ _ _ 𝒜 B M => ∀ b m κ, IsLargeShift M b m → ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B →
  ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) c, (B'.metric M t).IsSmoothConfigurationSection c → 𝒜.IsNormBoundedBy c.matterField b → 𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b →
    (M t).l2NormSq ((M t).localCurvature c.potential) ≤ κ → ∀ u ∈ B'.1.configCocycle.smoothSections,
    (M t).l2NormSq ((B'.metric M t).wordValueDeriv m c u w) ≤ C * (M t).l2NormSq u

end MonopoleEquations
