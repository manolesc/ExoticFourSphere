import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped RealInnerProductSpace ContDiff Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace EnergyIdentity

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem topologicalChargeDensity_eq (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    topologicalChargeDensity f F = factorNormSq f (selfDualComponents _ F) - factorNormSq f (antiSelfDualComponents _ F) := by
  unfold topologicalChargeDensity factorNormSq factorInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

theorem factorNormSq_scaledMomentMap (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (f : GaugeFactor r s) (v : V) :
    factorNormSq f (P.scaledMomentMap t v v) =
      t f ^ 2 * ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then P.momentMap v a α ^ 2 else 0 := by
  unfold factorNormSq factorInner QuaternionicRepresentation.scaledMomentMap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs with h
  · simp only [InfinitesimalGaugeAlgebra.couplingScale_apply, QuaternionicRepresentation.momentMap]; rw [h]; ring
  · simp

theorem weightedMomentMapNormSq_eq_sum_factorNormSq (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} (ht : ∀ f, t f ≠ 0) (v : V) :
    P.weightedMomentMapNormSq t v = ∑ f, factorNormSq f (P.scaledMomentMap t v v) / t f := by
  have e : ∀ f, factorNormSq f (P.scaledMomentMap t v v) / t f =
      ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, t f * (if α.factor = f then P.momentMap v a α ^ 2 else 0) := by
    intro f
    rw [factorNormSq_scaledMomentMap, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    field_simp [ht f]
  simp_rw [e]
  unfold QuaternionicRepresentation.weightedMomentMapNormSq
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [mul_ite, Finset.sum_ite_eq]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

theorem isContinuous_div_const (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => f a x / c :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => (hf.2 a).div_const c⟩
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ)

theorem integral_energy_sum_eq_zero_of_isSolution [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
    [Fact IntegralDivergenceEqZero] [Fact SolutionTraceSecondDerivNormSqIdentity] (hP : P.IsQuaternionicUnitary) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (c : Configuration 𝒜 r s V) (hs : M.IsSolution t η c) :
    M.frameGeometry.integral (fun a x => ‖covariantDeriv (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) (c.matterField a) x‖ ^ 2) +
      M.frameGeometry.integral (fun a x => (M.frame a).scalarCurvature x / 4 * ‖c.matterField a x‖ ^ 2) +
      M.frameGeometry.integral (fun a x => P.weightedMomentMapNormSq t (c.matterField a x)) +
      M.frameGeometry.integral (fun a x => ⟪P.imQuaternionTensorAction (fun b => η a x b) (c.matterField a x), c.matterField a x⟫) = 0 := by
  have h0 : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have hMeas : M.frameGeometry.IntegralProperties := h0 M.frameGeometry
  have h1 : HasSmoothOperations := @Fact.out HasSmoothOperations _
  have hMet : M.HasSmoothGaugeOperations t := h1 M t hP
  have hC : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hCn : HasMetricConnectionCalculus := @Fact.out HasMetricConnectionCalculus _
  have hB : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hD : IntegralDivergenceEqZero := @Fact.out IntegralDivergenceEqZero _
  have hSB : SolutionTraceSecondDerivNormSqIdentity := @Fact.out SolutionTraceSecondDerivNormSqIdentity _
  have hκP : B.positiveActionCocycle.IsOrthogonalCocycle := (hB B.adjointCocycle hP).positiveActionCocycle_isOrthogonalCocycle
  have hΦ : B.positiveActionCocycle.IsSmoothSection c.matterField := hs.isSmoothConfiguration.isSmoothSection
  have hCP := hC M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have hnorm := hCP.isSmooth_norm_sq hκP hΦ
  have hCA := (hCn M.frameGeometry).2.2 B.positiveActionCocycle (fun a => P.positiveSpinorConnection (M.frame a) (c.potential a)) B.positiveActionCocycle
    (fun a => P.positiveSpinorConnection (M.frame a) (c.potential a)) hκP (hMet.positiveSpinorConnection_isMetricConnection hs.isSmoothConfiguration.isConnection)
  have c1 : 𝒜.IsContinuous fun a x => ‖covariantDeriv (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) (c.matterField a) x‖ ^ 2 :=
    ((hC M.frameGeometry (B.positiveActionCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).isSmooth_norm_sq (hCP.cotangentTensor_isOrthogonalCocycle hκP) (hCA.isSmoothSection_covariantDeriv hΦ)).2.1
  have c2 : 𝒜.IsContinuous fun a x => (M.frame a).scalarCurvature x / 4 * ‖c.matterField a x‖ ^ 2 :=
    isContinuous_mul (isContinuous_div_const 4 (hCn M.frameGeometry).1.1) hnorm.2.1
  have c3 : 𝒜.IsContinuous fun a x => P.weightedMomentMapNormSq t (c.matterField a x) := hMet.smooth_weightedMomentMapNormSq hΦ
  have hη : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection η :=
    (hC M.frameGeometry (B.selfDualCocycle B.adjointCocycle) B.positiveActionCocycle).isSmoothSection_congr (hMet.isSmoothSection_curvatureResidual hs.isSmoothConfiguration)
      fun a x hx => ((hs.isSolutionOn a).curvatureResidual_eq x hx).symm
  have c4 : 𝒜.IsContinuous fun a x => ⟪P.imQuaternionTensorAction (fun b => η a x b) (c.matterField a x), c.matterField a x⟫ :=
    (hCP.isSmooth_inner hκP (hMet.isSmoothSection_imQuaternionTensorAction hη hΦ) hΦ).1
  rw [← hMeas.integral_add c1 c2, ← hMeas.integral_add (isContinuous_add c1 c2) c3,
    ← hMeas.integral_add (isContinuous_add (isContinuous_add c1 c2) c3) c4]
  have hCt := hC M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hsm : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection fun a y => ‖c.matterField a y‖ ^ 2 :=
    hCt.trivial_isSmoothSection_iff.2 ⟨hnorm.2.2, hnorm.2.1.1⟩
  have hw := ((hCn M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCt.trivial_isOrthogonalCocycle
    (hCn M.frameGeometry).2.1).isSmoothSection_covariantDeriv hsm
  have hdiv : M.frameGeometry.integral (fun a x => divCovariantDeriv (M.frame a) (0 : Connection ℝ) (fun y => ‖c.matterField a y‖ ^ 2) x) = 0 :=
    hD M.frameGeometry _ hw
  have heq : M.frameGeometry.integral (fun a x =>
      ‖covariantDeriv (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) (c.matterField a) x‖ ^ 2 +
        (M.frame a).scalarCurvature x / 4 * ‖c.matterField a x‖ ^ 2 + P.weightedMomentMapNormSq t (c.matterField a x) +
        ⟪P.imQuaternionTensorAction (fun b => η a x b) (c.matterField a x), c.matterField a x⟫) =
      M.frameGeometry.integral (fun a x => (1 / 2 : ℝ) *
        divCovariantDeriv (M.frame a) (0 : Connection ℝ) (fun y => ‖c.matterField a y‖ ^ 2) x) := by
    apply hMeas.integral_congr
    intro a x hx
    have hb := hSB hP (M.frame_isSmoothOn a) (hs.isSolutionOn a) x hx
    linarith
  rw [heq, hMeas.integral_const_mul, hdiv, mul_zero]

theorem topologicalCharge_eq_integral_factorNormSq_sub [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (A : Fin 𝒜.numCharts → GaugePotential r s)
    (hA : M.IsConnection A) (f : GaugeFactor r s) : 8 * Real.pi ^ 2 * M.topologicalCharge f A =
      M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) -
        M.frameGeometry.integral fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (A a) x) := by
  have h0 : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have hMeas : M.frameGeometry.IntegralProperties := h0 M.frameGeometry
  have h1 : HasSmoothOperations := @Fact.out HasSmoothOperations _
  have hMet : M.HasSmoothGaugeOperations (fun _ => (0 : ℝ)) := h1 M _ hP
  rw [← hMeas.integral_sub (hMet.isContinuous_factorNormSq_of_selfDual (hMet.isSmoothSection_selfDualFieldStrength hA) f) (hMet.isContinuous_factorNormSq_of_antiSelfDual (hMet.isSmoothSection_antiSelfDualFieldStrength hA) f)]
  have h8 : (8 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  rw [CompatibleMetric.topologicalCharge, mul_div_cancel₀ _ h8]
  congr 1
  funext a x
  exact topologicalChargeDensity_eq f _

theorem integral_weightedMomentMapNormSq_eq_of_isSolution [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (c : Configuration 𝒜 r s V)
    (hs : M.IsSolution t 0 c) (ht : ∀ f, t f ≠ 0) : M.frameGeometry.integral (fun a x => P.weightedMomentMapNormSq t (c.matterField a x)) =
    ∑ f, (8 * Real.pi ^ 2 * M.topologicalCharge f c.potential +
      M.frameGeometry.integral fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) / t f := by
  have h0 : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have hMeas : M.frameGeometry.IntegralProperties := h0 M.frameGeometry
  have h1 : HasSmoothOperations := @Fact.out HasSmoothOperations _
  have hMet : M.HasSmoothGaugeOperations t := h1 M t hP
  have hchargeIntegral : ∀ f, 8 * Real.pi ^ 2 * M.topologicalCharge f c.potential +
      M.frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) =
      M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (c.potential a) x)) := fun f => by
    rw [topologicalCharge_eq_integral_factorNormSq_sub M hP c.potential hs.isSmoothConfiguration.isConnection f]; ring
  have e1 : ∀ f, (8 * Real.pi ^ 2 * M.topologicalCharge f c.potential +
      M.frameGeometry.integral fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) / t f =
      M.frameGeometry.integral (fun a x => (t f)⁻¹ * factorNormSq f (selfDualFieldStrength (M.frame a) (c.potential a) x)) := fun f => by
    rw [hchargeIntegral f, hMeas.integral_const_mul, div_eq_inv_mul]
  rw [Finset.sum_congr rfl fun f _ => e1 f,
    ← hMeas.integral_finset_sum Finset.univ (f := fun f a x => (t f)⁻¹ * factorNormSq f (selfDualFieldStrength (M.frame a) (c.potential a) x))
      fun f _ => isContinuous_const_mul _ (hMet.isContinuous_factorNormSq_of_selfDual (hMet.isSmoothSection_selfDualFieldStrength hs.isSmoothConfiguration.isConnection) f)]
  apply hMeas.integral_congr
  intro a x hx
  have hF : P.curvatureResidual t (M.frame a) (c.potential a) (c.matterField a) x = 0 := (hs.isSolutionOn a).curvatureResidual_eq x hx
  have hF' : selfDualFieldStrength (M.frame a) (c.potential a) x = P.scaledMomentMap t (c.matterField a x) (c.matterField a x) := by
    unfold QuaternionicRepresentation.curvatureResidual at hF; exact sub_eq_zero.mp hF
  simp only [hF', weightedMomentMapNormSq_eq_sum_factorNormSq P ht, div_eq_inv_mul]
end
end EnergyIdentity

theorem integratedEnergyIdentities_of_traceIdentity [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
    [Fact IntegralDivergenceEqZero] [Fact SolutionTraceSecondDerivNormSqIdentity] : IntegratedEnergyIdentities := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M t hP
  exact ⟨fun η c hs => EnergyIdentity.integral_energy_sum_eq_zero_of_isSolution M t hP η c hs,
    fun A hA f => EnergyIdentity.topologicalCharge_eq_integral_factorNormSq_sub M hP A hA f,
    fun c hs ht => EnergyIdentity.integral_weightedMomentMapNormSq_eq_of_isSolution M t hP c hs ht⟩

instance instFactIntegratedEnergyIdentities
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
    [Fact IntegralDivergenceEqZero] [Fact SolutionTraceSecondDerivNormSqIdentity] : Fact IntegratedEnergyIdentities := ⟨integratedEnergyIdentities_of_traceIdentity⟩

end MonopoleEquations
