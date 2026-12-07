import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

def BilinearMapsBounded : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.configScale 𝒮.configRep ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.equationScale 𝒮.equationScale 𝒮.equationRep ∧
  𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeRep ∧ 𝒮.formScale.IsTameBilinear 𝒮.algebraScale 𝒮.configScale 𝒮.derivCoupling ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.formScale 𝒮.gaugeMulConfig ∧ 𝒮.configScale.IsTameBilinear 𝒮.algebraScale 𝒮.formScale 𝒮.configMulGauge ∧
  (∀ t, 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.equationScale (𝒮.quadraticTerm t)) ∧
  (∀ m j, 7 ≤ m → j ≤ m → ContDiff ℝ ∞ fun t => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale m j j (𝒮.quadraticTerm t)) ∧
  𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.infinitesimalScale 𝒮.sliceCorrection ∧ (∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.star) ∧ (∀ k, 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.infinitesimalEmbedding) ∧
  ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.infinitesimalGaugeProjection

def OperatorsSmoothAlongPath : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  𝒮.algebraScale.IsSmoothFirstOrderPath 𝒮.formScale 𝒮.covDeriv ∧ 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.equationScale 𝒮.linearTerm ∧ 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.infinitesimalScale 𝒮.sliceBaseOperator ∧
  (∀ k, ContDiff ℝ ∞ fun t => 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm t)) ∧
  ∀ t, IsAnticommutingSymbolOp (𝒟.metric t).frameGeometry (𝒮.covDeriv t) ∧ IsFirstOrderDiffOp (𝒮.linearTerm t) ∧ IsFirstOrderDiffOp (𝒮.sliceBaseOperator t)

def GaugeGroupAxioms : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  (∀ ξ, 𝒮.infinitesimalGaugeProjection (𝒮.infinitesimalEmbedding ξ) = ξ) ∧ (∀ g h k, 𝒮.mul (𝒮.mul g h) k = 𝒮.mul g (𝒮.mul h k)) ∧
  (∀ g, 𝒮.mul 𝒮.one g = g ∧ 𝒮.mul g 𝒮.one = g) ∧
  ((∀ u, 𝒮.configRep 𝒮.one u = u) ∧ (∀ y, 𝒮.equationRep 𝒮.one y = y) ∧ ∀ ξ, 𝒮.infinitesimalGaugeRep 𝒮.one ξ = ξ) ∧
  (∀ g h, (∀ u, 𝒮.configRep (𝒮.mul g h) u = 𝒮.configRep g (𝒮.configRep h u)) ∧
    (∀ y, 𝒮.equationRep (𝒮.mul g h) y = 𝒮.equationRep g (𝒮.equationRep h y)) ∧ ∀ ξ, 𝒮.infinitesimalGaugeRep (𝒮.mul g h) ξ = 𝒮.infinitesimalGaugeRep g (𝒮.infinitesimalGaugeRep h ξ)) ∧
  (∀ t, 𝒮.covDeriv t 𝒮.one = 0) ∧ 𝒮.one ∈ 𝒮.gaugeGroup ∧ (∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, 𝒮.mul g h ∈ 𝒮.gaugeGroup) ∧
  (∀ g ∈ 𝒮.gaugeGroup, 𝒮.star g ∈ 𝒮.gaugeGroup ∧ 𝒮.mul g (𝒮.star g) = 𝒮.one ∧ 𝒮.mul (𝒮.star g) g = 𝒮.one) ∧
  ∃ C, ∀ g ∈ 𝒮.gaugeGroup, 𝒮.algebraScale.levelNorm 0 g ≤ C

def ManifoldGaugeEquivariance : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.gaugeAction t (𝒮.mul g h) u = 𝒮.gaugeAction t g (𝒮.gaugeAction t h u)) ∧
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.equation t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (𝒮.equation t u)) ∧
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u v, 𝒮.sliceOperator t (𝒮.gaugeAction t g u) (𝒮.configRep g v) = 𝒮.infinitesimalGaugeRep g (𝒮.sliceOperator t u v)) ∧
  ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ξ, 𝒮.infinitesimalAction t (𝒮.gaugeAction t g u) (𝒮.infinitesimalGaugeRep g ξ) = 𝒮.configRep g (𝒮.infinitesimalAction t u ξ)

def CovDerivGaugeEstimate : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.covDeriv t g = 𝒮.gaugeMulConfig g u - 𝒮.configMulGauge (𝒮.gaugeAction t g u) g) ∧
  (∀ t k, ∃ C, ∀ g, 𝒮.algebraScale.levelNorm (k + 1) g ≤ C * (𝒮.formScale.levelNorm k (𝒮.covDeriv t g) + 𝒮.algebraScale.levelNorm k g)) ∧
  ∀ t k (x : 𝒮.algebraScale.CompletedLevel (k + 1)) (y : 𝒮.formScale.CompletedLevel (k + 1)),
    𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 1) k (𝒮.covDeriv t) x = 𝒮.formScale.inclusion (k + 1) k y →
    ∃ z : 𝒮.algebraScale.CompletedLevel (k + 2), 𝒮.algebraScale.inclusion (k + 2) (k + 1) z = x

def GaugeExponentialChart : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  ∀ m, 9 ≤ m →
  (∀ g, 𝒮.algebraScale.toCompletedLevel m g ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) → g ∈ 𝒮.gaugeGroup) ∧
  (∀ ξ, 𝒮.expLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.infinitesimalEmbedding ξ)) ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) ∧
  ∃ ε > 0, ∀ η : 𝒮.algebraScale.CompletedLevel m, ‖η‖ < ε → 𝒮.expLevel m η ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup →
    η ∈ range (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding)

def DeformationOperatorSplitting : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  ∀ t (u : B.configCocycle.smoothSections),
  ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).IsOrthogonalCocycle ∧
  ∃ (T : B.configCocycle.smoothSections →ₗ[ℝ] ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections)
    (Ts : ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (pL : ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections)
    (pY : ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (iL : B.adjointCocycle.smoothSections →ₗ[ℝ] ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections)
    (iY : B.equationCocycle.smoothSections →ₗ[ℝ] ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections),
    IsAnticommutingSymbolOp (𝒟.metric t).frameGeometry T ∧ IsAnticommutingSymbolOp (𝒟.metric t).frameGeometry Ts ∧
    (∀ v w, (𝒟.metric t).frameGeometry.integral (fun a x => ⟪(T v).1 a x, w.1 a x⟫) =
      (𝒟.metric t).frameGeometry.integral fun a x => ⟪v.1 a x, (Ts w).1 a x⟫) ∧
    (∀ v a, ∀ x ∈ 𝒜.chartTarget a, (T v).1 a x =
      P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (v.1 a) x) ∧
    pL ∘ₗ T = 𝒮.sliceOperator t u ∧ pY ∘ₗ T = 𝒮.linearizedEquation t u ∧ Ts ∘ₗ iL = -𝒮.infinitesimalAction t u ∧
    IsZerothOrderDiffOp pL ∧ IsZerothOrderDiffOp pY ∧ IsZerothOrderDiffOp iL ∧ IsZerothOrderDiffOp iY ∧ IsZerothOrderDiffOp (𝒮.linearizedEquation t u ∘ₗ 𝒮.infinitesimalAction t u) ∧
    (∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst ∧
      (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd)) ∧
    (∀ w, iL (pL w) + iY (pY w) = w) ∧ (∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0) ∧
    ∀ y, pY (iY y) = y ∧ pL (iY y) = 0

def DeformationFiniteIndexRegular : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  (∀ t k, IsFiniteIndex ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t)))) ∧
  ∀ t k (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : 𝒮.equationScale.CompletedLevel (k + 1)) (z : 𝒮.infinitesimalScale.CompletedLevel (k + 1)),
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x = 𝒮.equationScale.inclusion (k + 1) k y →
    𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t) x = 𝒮.infinitesimalScale.inclusion (k + 1) k z →
    ∃ w : 𝒮.configScale.CompletedLevel (k + 2), 𝒮.configScale.inclusion (k + 2) (k + 1) w = x

def SliceActionHypoelliptic : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 →
  ∀ t u,
  InnerProductScale.HasEllipticRegularity 𝒮.infinitesimalScale 𝒮.infinitesimalScale 2 (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) ∧ InnerProductScale.algebraicIndex (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) = 0 ∧
    LinearMap.ker (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) = LinearMap.ker (𝒮.infinitesimalAction t u)

def ScaledSystemValid : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : LiftedPrincipalBundle.ScaledSystem B), DeformationPath.IsGeometric 𝒟 𝒮 → 𝒮.IsAdmissible

end MonopoleEquations
