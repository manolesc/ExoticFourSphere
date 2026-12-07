import MonopoleEquations.LinearizationLimits.WeightedDensityPerturbationBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedDensityMaxBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem inner_weightOperator_self_nonneg [Fact BlockWeightedExtensionIdentities] (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ) (v : V) :
    0 ≤ ⟪E.weightOperator n v, v⟫ := by
  obtain ⟨-, -, -, -, hwt, -⟩ := (Fact.out : BlockWeightedExtensionIdentities) _ _ V P 1 hP E hE
  rw [(hwt n v).1]
  exact Finset.sum_nonneg fun β _ => mul_nonneg (hE.weight_nonneg n β) (sq_nonneg _)

theorem inner_weightOperator_matterField_le_max [Fact BlockWeightedExtensionIdentities] [Fact BilinearProductRule] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact SpinorSecondOrderCurvatureIdentities] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c) (τ : GaugeFactor r s → ℝ)
    (η Uf : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (Ug : 𝒜.LocalFamily V)
    (heqF : ∀ a, ∀ x ∈ 𝒜.chartTarget a, E.selfDualCurvatureMinusMoment M τ c a x = η a x + Uf a x)
    (heqD : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperatorAdjoint (M.frame a) (c.potential a) (P.chiralOperator (M.frame a) (c.potential a) (c.matterField a)) x = Ug a x)
    {m cp S H Cμ A : ℝ} (hm : 0 < m) (hτ : ∀ f, m ≤ τ f) (hcp : 0 < cp)
    (hprop : ∀ n v, cp * ⟪E.weightOperator n v, v⟫ ^ 2 ≤ ‖P.scaledMomentMap 1 (E.weightOperator n v) v‖ ^ 2)
    (hS : 0 ≤ S) (hH : 0 ≤ H) (hC : 0 ≤ Cμ) (hA : 0 ≤ A)
    (hCμ : ∀ n v, ‖P.scaledMomentMap 1 (E.weightOperator n v) v‖ ≤ Cμ * ⟪E.weightOperator n v, v⟫)
    (hsc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |(M.frame a).scalarCurvature x| ≤ S) (hη : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖η a x‖ ≤ H)
    (hUf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖Uf a x‖ ≤ 1) (hUg : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖Ug a x‖ ≤ 1 / (1 + A))
    (hwA : ∀ v, ‖E.weightOperator (E.blockSqNorms M c) v‖ ^ 2 ≤ A * ⟪E.weightOperator (E.blockSqNorms M c) v, v⟫) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ⟪E.weightOperator (E.blockSqNorms M c) (c.matterField a x), c.matterField a x⟫ ≤
      max 1 ((S / 4 + (H + 1) * Cμ + 2) / (m * cp)) := by
  obtain ⟨-, -, -, hsym, -, -, hcl, hconn⟩ := (Fact.out : BlockWeightedExtensionIdentities) _ _ V P 1 hP E hE
  intro a x hx
  set n := E.blockSqNorms M c
  have hAt : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have capi : TransitionCocycle.SmoothSectionCalculus M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have hBA : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP
  have hvalid : B.positiveActionCocycle.IsOrthogonalCocycle := hBA.positiveActionCocycle_isOrthogonalCocycle
  have hwΦ : B.positiveActionCocycle.IsSmoothSection (fun a x => E.weightOperator n (c.matterField a x)) := capi.isSmoothSection_map (isConstantBundleMap_weightOperator hE n) hc.isSmoothSection
  have hfc : 𝒜.IsContinuous (fun a x => ⟪E.weightOperator n (c.matterField a x), c.matterField a x⟫) := (capi.isSmooth_inner hvalid hwΦ hc.isSmoothSection).1
  obtain ⟨b0, y, hy, hmaxall⟩ := hAt.exists_forall_le hfc a x hx
  refine (hmaxall a x hx).trans ?_
  have hU : IsOpen (𝒜.chartTarget b0) := hAt.isOpen_chartTarget b0
  have hMA : M.HasSmoothGaugeOperations τ := (@Fact.out HasSmoothOperations _) M τ hP
  have hΓ := (hMA.positiveSpinorConnection_isMetricConnection hc.isConnection).isMetricOn b0
  have hcomm : ∀ x i β, E.blockProjection β * P.positiveSpinorConnection (M.frame b0) (c.potential b0) x i = P.positiveSpinorConnection (M.frame b0) (c.potential b0) x i * E.blockProjection β :=
    fun x i β => (hconn (M.frame b0) (c.potential b0) x i β).1
  have hlm := inner_divCovariantDeriv_weightOperator_nonpos_of_isMaxOn hE n (inner_weightOperator_self_nonneg hP hE n) hU (M.frame_isSmoothOn b0) hΓ hcomm (hc.isSmoothSection.1 b0) hy
    (fun z hz => hmaxall b0 z hz)
  have hW := (@Fact.out SpinorSecondOrderCurvatureIdentities _).chiralOperatorAdjoint_comp_eq hP (M.frame_isSmoothOn b0) (hc.isConnection.smooth b0) (hc.isSmoothSection.1 b0) y hy
  rw [heqD b0 y hy] at hW
  have hL : divCovariantDeriv (M.frame b0) (P.positiveSpinorConnection (M.frame b0) (c.potential b0)) (c.matterField b0) y = ((M.frame b0).scalarCurvature y / 4) • c.matterField b0 y +
      P.imQuaternionTensorAction (fun a => selfDualFieldStrength (M.frame b0) (c.potential b0) y a) (c.matterField b0 y) - Ug b0 y := by
    rw [hW]; abel
  have hF : selfDualFieldStrength (M.frame b0) (c.potential b0) y = η b0 y + Uf b0 y + P.scaledMomentMap τ (E.weightOperator n (c.matterField b0 y)) (c.matterField b0 y) := by
    have := heqF b0 y hy
    simp only [BlockWeightedExtension.selfDualCurvatureMinusMoment] at this
    rw [← this]; abel
  have hk := mul_sq_norm_scaledMomentMap_le_of_inner_nonpos hE n hcl (fun k τ v w => (hsym k τ v w).1) hτ (c.matterField b0 y) _ (Ug b0 y) _ (η b0 y)
    (Uf b0 y) _ hL hF hlm
  exact le_max_one_div_of_mul_sq_norm_le hm hcp hS hH hC hA (inner_weightOperator_self_nonneg hP hE n _) hk (hsc b0 y hy) (hη b0 y hy) (hUf b0 y hy)
    (hUg b0 y hy) (hwA _) (hCμ n _) (hprop n _)

end WeightedDensityMaxBound
end MonopoleEquations
