import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations

open Classical in
def pointEvaluation {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) (m : ℕ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) : σ.CompletedLevel m →L[ℝ] W :=
  if h : ∃ T : σ.CompletedLevel m →L[ℝ] W, ∀ u, T (σ.toCompletedLevel m u) = u.1 a x then h.choose else 0

def StrongRegularityOfMollifiers : Prop := ∀ (S S' : Type) [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (J Js : ℕ → S →ₗ[ℝ] S) (J' Js' : ℕ → S' →ₗ[ℝ] S'),
  σ.HasInjectiveInclusion → σ'.HasInjectiveInclusion → (∀ k, σ.IsBoundedLinear σ' (k + 1) k P) →
  (∀ k, ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u)) → InnerProductScale.IsAdaptedMollifier σ σ' P J Js J' Js' →
  ∀ k (x : σ.CompletedLevel (k + 1)) (y : σ'.CompletedLevel (k + 1)), σ.continuousExtension σ' (k + 1) k P x = σ'.inclusion (k + 1) k y →
    ∃ z : σ.CompletedLevel (k + 2), σ.inclusion (k + 2) (k + 1) z = x

def PointEvaluationProperties : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W),
  TransitionCocycle.IsOrthogonalCocycle κ → ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → ∀ m, 4 ≤ m →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, pointEvaluation σ m a x (σ.toCompletedLevel m u) = u.1 a x) ∧
  (∀ a K, IsCompact K → K ⊆ 𝒜.chartTarget a → ∃ C, ∀ x ∈ K, ‖pointEvaluation σ m a x‖ ≤ C) ∧
  (∃ C, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖pointEvaluation σ m a x‖ ≤ C) ∧
  (∀ y : σ.CompletedLevel m, (∀ a, ∀ x ∈ 𝒜.chartTarget a, pointEvaluation σ m a x y = 0) → y = 0) ∧
  ∀ (y : σ.CompletedLevel m) a, ContinuousOn (fun x => pointEvaluation σ m a x y) (𝒜.chartTarget a)

def LocalOperatorsExist : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W),
  TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ' : TransitionCocycle 𝒜 W'),
  TransitionCocycle.IsOrthogonalCocycle κ' →
  (∀ u v : κ.smoothSections, 𝒜.EqOnTargets u.1 v.1 → u = v) ∧
  (∀ f, κ.IsSmoothSection f → ∃ u : κ.smoothSections, 𝒜.EqOnTargets u.1 f) ∧
  (∀ f : 𝒜.LocalFamily W → 𝒜.LocalFamily W', (∀ u : κ.smoothSections, κ'.IsSmoothSection (f u.1)) →
    (∀ u v : κ.smoothSections, 𝒜.EqOnTargets (f (u + v).1) (f u.1 + f v.1)) →
    (∀ (c : ℝ) (u : κ.smoothSections), 𝒜.EqOnTargets (f (c • u).1) (c • f u.1)) →
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u, 𝒜.EqOnTargets (T u).1 (f u.1)) ∧
  (∀ L : W →L[ℝ] W', κ.IsConstantBundleMap κ' L → ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = L (u.1 a x)) ∧
  ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
    (κ'' : TransitionCocycle 𝒜 W''), TransitionCocycle.IsOrthogonalCocycle κ'' → ∀ β : W →L[ℝ] W' →L[ℝ] W'',
    (∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, β (κ a b x v) (κ' a b x w) = κ'' a b x (β v w)) →
    ∃ Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, IsPointwiseBilinearRepresentedBy Q fun _ _ => β

def FibreAlgebraOperationsContinuousLinear : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P →
  (∃ L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V, ∀ w w', L w w' = w.mul w') ∧
  (∃ L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V, ∀ w, L w = w.star) ∧
  (∃ L : FibreAlgebra r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V, ∀ w u, L w u = w.actOnConfig u) ∧
  (∃ L : FibreAlgebra r s V →L[ℝ] EquationFibre r s V →L[ℝ] EquationFibre r s V, ∀ w u, L w u = w.actOnEquation u) ∧
  (∃ L : FibreAlgebra r s V →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s, ∀ w, L w = w.adjointPart) ∧
  (∃ L : FibreAlgebra r s V →L[ℝ] V →L[ℝ] V, ∀ w, L w = w.positivePart) ∧ (∃ L : FibreAlgebra r s V →L[ℝ] V →L[ℝ] V, ∀ w, L w = w.negativePart) ∧
  (∃ L : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s, ∀ w, L w = w.gaugePart) ∧
  (∃ L : GaugeAmbientAlgebra r s × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) × (V →L[ℝ] V) × (V →L[ℝ] V) →L[ℝ] FibreAlgebra r s V,
    ∀ z, L z = FibreAlgebra.mk z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
  (∃ L : CotangentTensor (FibreAlgebra r s V) →L[ℝ] FibreAlgebra r s V →L[ℝ] ConfigurationFibre r s V, ∀ τ w, L τ w = FibreAlgebra.negDerivMulStar τ w) ∧
  (∃ L : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V, ∀ ξ, L ξ = P.infinitesimalToFibreAlgebra ξ) ∧
  (∃ L : (GaugeFactor r s → ℝ) → ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] EquationFibre r s V, ContDiff ℝ ∞ L ∧
    ∀ c u v, L c u v = P.equationQuadraticPart c u v) ∧
  (∃ L : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] InfinitesimalGaugeAlgebra r s, ∀ u v, L u v = P.gaugeFixingQuadraticPart u v) ∧ ContDiff ℝ ∞ P.gaugeToFibreAlgebra ∧
  (∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m) ∧
  (∀ w : FibreAlgebra r s V, FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w) ∧
  (∀ w : FibreAlgebra r s V, w.star.gaugePart = star w.gaugePart ∧ (∀ ξ ζ, ⟪w.star.adjointPart ξ, ζ⟫ = ⟪ξ, w.adjointPart ζ⟫) ∧
    (∀ v v', ⟪w.star.positivePart v, v'⟫ = ⟪v, w.positivePart v'⟫) ∧ ∀ v v', ⟪w.star.negativePart v, v'⟫ = ⟪v, w.negativePart v'⟫)

def FibreAlgebraGaugeGroupProperties : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V, (∀ w w', L w w' = w.mul w') →
  P.gaugeToFibreAlgebra 1 = FibreAlgebra.mk 1 1 1 1 ∧ (∀ g h, P.gaugeToFibreAlgebra (g * h) = (P.gaugeToFibreAlgebra g).mul (P.gaugeToFibreAlgebra h)) ∧
  (∀ g, P.gaugeToFibreAlgebra (star g) = (P.gaugeToFibreAlgebra g).star) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra r s), (P.gaugeToFibreAlgebra g).mul (P.gaugeToFibreAlgebra g).star = FibreAlgebra.mk 1 1 1 1 ∧
    (P.gaugeToFibreAlgebra g).star.mul (P.gaugeToFibreAlgebra g) = FibreAlgebra.mk 1 1 1 1) ∧
  IsCompact (P.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s))) ∧
  (∀ ξ, NormedSpace.exp (L (P.infinitesimalToFibreAlgebra ξ)) (FibreAlgebra.mk 1 1 1 1) = P.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))) ∧
  (∃ ε > 0, ∀ η : FibreAlgebra r s V, ‖η‖ < ε → ∀ g ∈ unitary (GaugeAmbientAlgebra r s),
    NormedSpace.exp (L η) (FibreAlgebra.mk 1 1 1 1) = P.gaugeToFibreAlgebra g → η = P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra η.gaugePart)) ∧
  ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, (P.gaugeToFibreAlgebra g).mul (P.infinitesimalToFibreAlgebra ξ) = (P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ)).mul (P.gaugeToFibreAlgebra g) ∧
    ∀ h : GaugeAmbientAlgebra r s, (fderiv ℝ P.gaugeToFibreAlgebra g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g)) = (P.infinitesimalToFibreAlgebra ξ).mul (P.gaugeToFibreAlgebra g)

def BundleCocyclesOrthogonal : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ B : LiftedPrincipalBundle P 𝒜, B.configCocycle.IsOrthogonalCocycle ∧ B.equationCocycle.IsOrthogonalCocycle ∧ B.adjointCocycle.IsOrthogonalCocycle ∧ B.fibreAlgebraCocycle.IsOrthogonalCocycle ∧
  (B.cotangentTensorCocycle B.fibreAlgebraCocycle).IsOrthogonalCocycle ∧ ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ w, B.fibreAlgebraCocycle a b x w =
    ((FibreAlgebra.mk (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (B.adjointCocycle a b x) (B.positiveActionCocycle a b x) (B.negativeActionCocycle a b x)).mul w).mul
      (FibreAlgebra.mk (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (B.adjointCocycle a b x) (B.positiveActionCocycle a b x) (B.negativeActionCocycle a b x)).star

def GeometricSystemExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B), ∃ 𝒮 : B.ScaledSystem, 𝒟.IsGeometric 𝒮

def GeometricSystemCorrespondence : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 → ∀ t,
  (∀ u : B.configCocycle.smoothSections, (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1)) ∧
  (∀ c, (𝒟.metric t).IsSmoothConfiguration c → ∃ u : B.configCocycle.smoothSections, 𝒜.EqOnTargets (𝒟.configuration t u.1).potential c.potential ∧ 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField c.matterField) ∧
  (∀ g, B.IsGaugeTransformation g → ∃ w ∈ 𝒮.gaugeGroup, ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)) ∧
  (∀ g w, B.IsGaugeTransformation g → (∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)) → ∀ u,
    𝒜.EqOnTargets (𝒟.configuration t (𝒮.gaugeAction t w u).1).potential ((𝒟.metric t).applyGauge g (𝒟.configuration t u.1)).potential ∧
    𝒜.EqOnTargets (𝒟.configuration t (𝒮.gaugeAction t w u).1).matterField ((𝒟.metric t).applyGauge g (𝒟.configuration t u.1)).matterField) ∧
  (∀ u u' : B.configCocycle.smoothSections, (∃ w ∈ 𝒮.gaugeGroup, 𝒮.gaugeAction t w u = u') ↔ (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t u.1) (𝒟.configuration t u'.1)) ∧
  (∀ u, 𝒮.equation t u = 0 ↔ (𝒟.metric t).IsSolution (𝒟.coupling t) (𝒟.perturbation t) (𝒟.configuration t u.1)) ∧
  ∀ u a, ∀ x ∈ 𝒜.chartTarget a,
    (𝒮.equation t u).1 a x = WithLp.toLp 2
      (P.curvatureResidual (𝒟.coupling t) ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x - 𝒟.perturbation t a x,
        P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x) ∧
    (∀ v, P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (v.1 a) x =
      WithLp.toLp 2 (WithLp.toLp 2 ((𝒮.sliceOperator t u v).1 a x, ((𝒮.linearizedEquation t u v).1 a x).fst), ((𝒮.linearizedEquation t u v).1 a x).snd)) ∧
    ∀ ξ, (𝒮.infinitesimalAction t u ξ).1 a x = P.infinitesimalGaugeAction ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (ξ.1 a) x

end MonopoleEquations
