import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def roundConformalFactor (y : RealFourSpace) : ℝ := (1 + ‖y‖ ^ 2) / 2
def rightMulConjBasis (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : Fin 4) : CotangentTensor W →L[ℝ] CotangentTensor W :=
  piLpCLM fun m => ∑ n, leftRightMulMatrix 1 (quaternionBasis c) m n • piLpProj W n
def quaternionRightMulConj (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : ℍ →L[ℝ] CotangentTensor W →L[ℝ] CotangentTensor W :=
  ∑ c, ContinuousLinearMap.smulRight (innerSL ℝ (quaternionBasis c) : ℍ →L[ℝ] ℝ) (rightMulConjBasis W c)
def cotangentAdjointRepresentation (r s : ℕ) : QuaternionicRepresentation r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  ⟨quaternionRightMulConj (InfinitesimalGaugeAlgebra r s), fun g => pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (InfinitesimalGaugeAlgebra.adjointAction g)⟩
def gaugeAlgebraTmulOne (ξ : InfinitesimalGaugeAlgebra r s) : CotangentTensor (InfinitesimalGaugeAlgebra r s) := WithLp.toLp 2 ![ξ, 0, 0, 0]
def CotangentAdjointRepresentationProperties : Prop := ∀ r s : ℕ, (cotangentAdjointRepresentation r s).IsQuaternionicUnitary ∧
  (∀ p a m, (cotangentAdjointRepresentation r s).quaternionMul p a m = ∑ n, leftRightMulMatrix 1 p m n • a n) ∧ (∀ g a m, (cotangentAdjointRepresentation r s).groupAction g a m = InfinitesimalGaugeAlgebra.adjointAction g (a m)) ∧
  (∀ ξ a m, (cotangentAdjointRepresentation r s).infinitesimalAction ξ a m = InfinitesimalGaugeAlgebra.bracket ξ (a m)) ∧
  (∀ (A a : GaugePotential r s) y, (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y 0 = (codiffSelfDualOperator Frame.flat (adjointConnection A) a y).fst ∧
    ∀ c : Fin 3, (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y c.succ = -(codiffSelfDualOperator Frame.flat (adjointConnection A) a y).snd c) ∧
  ∀ v : TwoChartConnection r s, v.codiffSelfDualL2Kernel = v.chiralAdjointL2Kernel (cotangentAdjointRepresentation r s)

def clutchingTransition (g : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace) : SpinGaugeMonoid r s := (‖y‖⁻¹ • toQuaternion y, ‖y‖⁻¹ • star (toQuaternion y), g y)
structure IsWeightedSection {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (n : ℕ) (ρ : RealFourSpace → W →L[ℝ] W)
    (u u1 : RealFourSpace → W) : Prop where
  contDiff : ContDiff ℝ ∞ u
  contDiff_atInfinity : ContDiff ℝ ∞ u1
  eq_norm_inv_pow_smul : ∀ y, y ≠ 0 → u y = ‖y‖⁻¹ ^ n • ρ y (u1 (quaternionNegInv y))
namespace TwoChartConnection
variable (v : TwoChartConnection r s) (P : QuaternionicRepresentation r s V)
def IsNegativeSpinorSection (n : ℕ) (u : RealFourSpace → V) : Prop := ∃ u1, IsWeightedSection n (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) u u1
def IsPositiveSpinorSection (n : ℕ) (u : RealFourSpace → V) : Prop := ∃ u1, IsWeightedSection n (fun y => P.positiveAction (clutchingTransition v.clutchingMap y)) u u1
def IsAdjointSection (n : ℕ) (ξ ξ1 : RealFourSpace → InfinitesimalGaugeAlgebra r s) : Prop := IsWeightedSection n (fun y => InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y)) ξ ξ1
def IsAdjointOneForm (a a1 : GaugePotential r s) : Prop := IsWeightedSection 0 (fun y => pullbackTensorMap (fderiv ℝ quaternionNegInv y) (InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y))) a a1
def chiralAdjointKernel : Set (RealFourSpace → V) := {ψ | v.IsNegativeSpinorSection P 3 ψ ∧ ∀ y, P.chiralOperatorAdjoint Frame.flat v.potential ψ y = 0}
end TwoChartConnection

def WeightedSectionCalculus : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (ρ ρ' : RealFourSpace → W →L[ℝ] W) (n : ℕ), ContDiffOn ℝ ∞ ρ' {0}ᶜ →
  (∀ y, y ≠ 0 → (∀ w, ‖ρ y w‖ = ‖w‖) ∧ ∀ w, ρ y (ρ' y w) = w) →
  (∀ u u1, IsWeightedSection n ρ u u1 → (∃ C, ∀ y, ‖u y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ n) ∧
    IsWeightedSection (n + 2) ρ (fun y => (roundConformalFactor y)⁻¹ • u y) (fun w => (roundConformalFactor w)⁻¹ • u1 w) ∧
    IsWeightedSection n ρ (fun y => ((roundConformalFactor y)⁻¹) • u y) (fun w => (‖w‖ ^ 2 * (roundConformalFactor w)⁻¹) • u1 w) ∧
    IsWeightedSection 0 ρ (fun y => roundConformalFactor y ^ (n / 2 : ℝ) • u y) (fun w => roundConformalFactor w ^ (n / 2 : ℝ) • u1 w) ∧
    ∀ (c : ℝ) u' u1', IsWeightedSection n ρ u' u1' → IsWeightedSection n ρ (u + c • u') (u1 + c • u1')) ∧
  (∀ u u1, IsWeightedSection 0 ρ u u1 →
    IsWeightedSection n ρ (fun y => roundConformalFactor y ^ (-(n / 2) : ℝ) • u y) (fun w => roundConformalFactor w ^ (-(n / 2) : ℝ) • u1 w)) ∧
  (∀ u, ContDiff ℝ ∞ u → HasCompactSupport u → ∃ u1, IsWeightedSection n ρ u u1 ∧ ∀ᶠ w in 𝓝 0, u1 w = 0) ∧
  (∀ u1, ContDiff ℝ ∞ u1 → HasCompactSupport u1 → ContDiffOn ℝ ∞ ρ {0}ᶜ → ∃ u, IsWeightedSection n ρ u u1) ∧
  ∀ (u f : RealFourSpace → W) (ε : ℝ), 0 < ε → ContDiff ℝ ∞ u → ContDiffOn ℝ ∞ f (ball 0 ε) →
    (∀ y, y ≠ 0 → ‖y‖⁻¹ < ε → u y = ‖y‖⁻¹ ^ n • ρ y (f (quaternionNegInv y))) → ∃ u1, IsWeightedSection n ρ u u1 ∧ EqOn u1 f (ball 0 ε)
def ChiralOperatorConformalCovariance : Prop := ForallRepresentation fun r s _ _ _ P _ => ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual →
  (ContDiffOn ℝ ∞ (clutchingTransition v.clutchingMap) {0}ᶜ ∧ ∀ y, y ≠ 0 → clutchingTransition v.clutchingMap y ∈ unitary (SpinGaugeMonoid r s)) ∧
  (∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y) ∧
  (∀ ψ ψ1, IsWeightedSection 3 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) ψ ψ1 → IsWeightedSection 5 (fun y => P.positiveAction (clutchingTransition v.clutchingMap y))
    (P.chiralOperatorAdjoint Frame.flat v.potential ψ) (P.chiralOperatorAdjoint Frame.flat v.potentialAtInfinity ψ1)) ∧
  (∀ χ χ1, IsWeightedSection 3 (fun y => P.positiveAction (clutchingTransition v.clutchingMap y)) χ χ1 → IsWeightedSection 5 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y))
    (P.chiralOperator Frame.flat v.potential χ) (P.chiralOperator Frame.flat v.potentialAtInfinity χ1)) ∧
  (∀ χ, v.IsPositiveSpinorSection P 3 χ → (∀ y, P.chiralOperator Frame.flat v.potential χ y = 0) → χ = 0) ∧
  (∀ ξ ξ1, v.IsAdjointSection 0 ξ ξ1 → v.IsAdjointOneForm (covariantDeriv Frame.flat (adjointConnection v.potential) ξ) (covariantDeriv Frame.flat (adjointConnection v.potentialAtInfinity) ξ1)) ∧
  ∀ a a1, v.IsAdjointOneForm a a1 → (∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a y).snd = 0) →
    ∀ w, (codiffSelfDualOperator Frame.flat (adjointConnection v.potentialAtInfinity) a1 w).snd = 0

def ChiralOperatorSolvableOrthogonalToKernel : Prop := ForallRepresentation fun r s _ _ _ P _ => ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual →
  FiniteDimensional ℝ (Submodule.span ℝ (v.chiralAdjointKernel P)) ∧
  ∀ f, v.IsNegativeSpinorSection P 5 f → (∀ κ ∈ v.chiralAdjointKernel P, (∫ y, ⟪f y, κ y⟫) = 0) →
    ∃ χ, v.IsPositiveSpinorSection P 3 χ ∧ ∀ y, P.chiralOperator Frame.flat v.potential χ y = f y
def DivCovariantDerivSurjectiveOnSphere : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → ∀ f f1, v.IsAdjointSection 6 f f1 →
  ∃ η η1, v.IsAdjointSection 2 η η1 ∧ ∀ y, divCovariantDeriv Frame.flat (adjointConnection v.potential) η y = f y
def ChiralAdjointL2KernelEqKernel : Prop := ForallRepresentation fun r s _ _ _ P _ => ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual → v.chiralAdjointL2Kernel P = v.chiralAdjointKernel P

def ExistsGaugeRemovingRadialComponent : Prop := ∀ (r s : ℕ) (A a : GaugePotential r s), ContDiff ℝ ∞ A → ContDiff ℝ ∞ a →
  ∃ ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ ξ 0 = 0 ∧
    ∀ w ∈ ball (0 : RealFourSpace) 1, contract w (a w - covariantDeriv Frame.flat (adjointConnection A) ξ w) = 0
def RadialFormFactorization : Prop := ∀ (r s : ℕ) (A b : GaugePotential r s), ContDiff ℝ ∞ A → ContDiff ℝ ∞ b →
  (∀ w ∈ ball (0 : RealFourSpace) 1, contract w (b w) = 0 ∧ (codiffSelfDualOperator Frame.flat (adjointConnection A) b w).snd = 0) →
  ∃ G : GaugePotential r s, ContDiffOn ℝ ∞ G (ball 0 1) ∧
    ∀ w ∈ ball (0 : RealFourSpace) 1, ∀ m, b w m = ∑ n, leftRightMulMatrix (toQuaternion w) 1 m n • G w n
def SmoothDivisionByCoordinate : Prop := ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (χ f : RealFourSpace → W), ContDiff ℝ ∞ χ → ContinuousOn f {0}ᶜ → (∀ w, w ≠ 0 → χ w = w 0 • f w) →
  ∃ f', ContDiff ℝ ∞ f' ∧ EqOn f' f {0}ᶜ
def SelfDualClosedFormDecomposition : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → ∀ a a1, v.IsAdjointOneForm a a1 →
  (∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a y).snd = 0) →
  ∃ ξ ξ1, v.IsAdjointSection 0 ξ ξ1 ∧ ξ1 0 = 0 ∧ a - covariantDeriv Frame.flat (adjointConnection v.potential) ξ ∈ v.codiffSelfDualL2Kernel

structure TwoChartConnection.IsSmoothCurve (v : TwoChartConnection r s) (w : ℝ → TwoChartConnection r s) : Prop where
  apply_zero : w 0 = v
  isSmoothAntiSelfDual_and_clutchingMap_eq : ∀ t, (w t).IsSmoothAntiSelfDual ∧ (w t).clutchingMap = v.clutchingMap
  contDiff_potential : ContDiff ℝ ∞ fun z : ℝ × RealFourSpace => (w z.1).potential z.2
  contDiff_potentialAtInfinity : ContDiff ℝ ∞ fun z : ℝ × RealFourSpace => (w z.1).potentialAtInfinity z.2
def SimilarityPullbackCurves : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → ∃ ε > 0, ∀ (c : ℝ → RealFourSpace) (q : ℝ → ℍ), ContDiff ℝ ∞ c →
  ContDiff ℝ ∞ q → c 0 = 0 → q 0 = 1 → (∀ t, ‖c t‖ < ε ∧ ‖q t - 1‖ < ε) →
  ∃ (w : ℝ → TwoChartConnection r s) (u : ℝ → RealFourSpace → GaugeAmbientAlgebra r s), v.IsSmoothCurve w ∧ ∀ t, IsSmoothUnitaryOn (u t) univ ∧
    (w t).potential = gaugeTransform Frame.flat (u t) (pullbackSimilarity v.potential (c t) (q t)) ∧
    ∀ Y θ, θ ≠ 0 → (w t).transportFromInfinity Y θ = u t Y * v.transportFromInfinity (quaternionAffineMap (c t) (q t) Y) (leftRightMulCLM (q t) 1 θ)
def TwoChartConnection.centreAndScale (v : TwoChartConnection r s) : RealFourSpace × ℝ := (∫ y, v.energyDensity y • y, (∫ y, v.energyDensity y * ‖y‖ ^ 2) - v.energy)
def TwoChartConnection.CurveDerivativesSpan (v : TwoChartConnection r s) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (N : TwoChartConnection r s → Z) : Prop :=
  Submodule.span ℝ {z | ∃ w, v.IsSmoothCurve w ∧ HasDerivAt (fun t => N (w t)) z 0} = ⊤
def CentreFieldStrengthCurvesSpan : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → 0 < v.energy → v.IsCentred → v.CurveDerivativesSpan TwoChartConnection.centreAndScale ∧
  ∀ (ρ : ℚ) a α, 0 < ρ → v.IsRotationRegularAt ρ a α →
    v.CurveDerivativesSpan fun v' => (v'.centreAndScale, v'.framedAntiSelfDualFieldStrength (EuclideanSpace.single 0 (ρ : ℝ)) a α)
def ExistsIsoOntoLimitBundle : Prop := ∀ (r s : ℕ) (v₀ : TwoChartConnection r s), v₀.IsSmoothAntiSelfDual → ∀ (ι : Type) (l : Filter ι) (v : ι → TwoChartConnection r s),
  (∀ᶠ n in l, (v n).IsSmoothAntiSelfDual) → TendstoSmoothLocally l {0}ᶜ (fun n => (v n).clutchingMap) v₀.clutchingMap → TendstoSmoothLocally l univ (fun n => (v n).potential) v₀.potential →
  TendstoSmoothLocally l univ (fun n => (v n).potentialAtInfinity) v₀.potentialAtInfinity →
  ∃ v' : ι → TwoChartConnection r s, (∀ᶠ n in l, (v' n).IsSmoothAntiSelfDual ∧ (v' n).clutchingMap = v₀.clutchingMap ∧ ∃ h0 h1, (v n).BasedIsomorphism (v' n) h0 h1) ∧
    TendstoSmoothLocally l univ (fun n => (v' n).potential) v₀.potential ∧ TendstoSmoothLocally l univ (fun n => (v' n).potentialAtInfinity) v₀.potentialAtInfinity

end MonopoleEquations
