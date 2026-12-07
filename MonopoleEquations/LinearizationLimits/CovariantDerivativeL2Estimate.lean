import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalCovariantDerivL2Estimate

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem l2NormSq_ofSameSpinTransitions {B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : (M.ofSameSpinTransitions h).l2NormSq u = M.l2NormSq u := by
  unfold CompatibleMetric.l2NormSq OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rfl

theorem l2NormSq_localCovariantDeriv_le [Fact DeformationOperatorGlobalProperties] [Fact IntegrationByPartsIdentities] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    (hP : P.IsQuaternionicUnitary) (M' : CompatibleMetric B) {Cw K : ℝ}
    (hW : ∀ e U A, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ∀ x ∈ U, ∀ u : RealFourSpace → DeformationDomainFiber r s V,
      ContDiffOn ℝ ∞ u U →
      ‖P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x + divCovariantDeriv e (P.domainFiberConnection e A) u x‖ ≤ Cw * (‖selfDualFieldStrength e A x‖ + ‖e.curvatureAsTensor x‖) * ‖u x‖)
    (A : Fin 𝒜.numCharts → GaugePotential r s) (hA : M'.IsConnection A)
    (hK : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Cw * (‖selfDualFieldStrength (M'.frame a) (A a) x‖ + ‖(M'.frame a).curvatureAsTensor x‖) ≤ K)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hu : B.positiveFieldCocycle.IsSmoothSection u) :
    M'.l2NormSq (M'.localCovariantDeriv A u) ≤ M'.l2NormSq (M'.localDeformationOperator A u) + K * M'.l2NormSq u := by
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M' hP
  have hval : B.positiveFieldCocycle.IsOrthogonalCocycle := hD.1
  have hc := hD.2.2.2.2.2.2.2.2 A hA
  have hconn := hc.1
  have hDp := hc.2.2.1 u hu
  have hDm := hc.2.2.2.1 _ hDp
  have hadj := hc.2.2.2.2 u _ hu hDp
  have hI2 : M'.frameGeometry.integral (fun a x => ⟪divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x, u a x⟫) =
      -M'.frameGeometry.integral (fun a x => ⟪covariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x,
        covariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x⟫) :=
    ((‹Fact IntegrationByPartsIdentities›).out M'.frameGeometry B.positiveFieldCocycle _ hval hconn).2.1 u u hu hu
  have hMe : M'.frameGeometry.IntegralProperties := (‹Fact IntegralPropertiesHold›).out M'.frameGeometry
  have hCA := (‹Fact HasSmoothSectionCalculus›).out M'.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have hlapS : B.positiveFieldCocycle.IsSmoothSection (fun a => divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a)) :=
    (((‹Fact HasMetricConnectionCalculus›).out M'.frameGeometry).2.2 B.positiveFieldCocycle _ B.positiveFieldCocycle
    (fun a => P.domainFiberConnection (M'.frame a) (A a)) hval hconn).isSmoothSection_traceSecondCovariantDeriv hu
  have hZS := hCA.isSmoothSection_add hDm hlapS
  have c2 := (hCA.isSmooth_inner hval hDm hu).1
  have c3 := (hCA.isSmooth_inner hval hlapS hu).1
  have c4 := (hCA.isSmooth_norm_sq hval hu).2.1
  have e1 : M'.l2NormSq (M'.localCovariantDeriv A u) = -M'.frameGeometry.integral (fun a x =>
      ⟪divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x, u a x⟫) := by
    rw [hI2, neg_neg]; unfold CompatibleMetric.l2NormSq CompatibleMetric.localCovariantDeriv; congr 1; funext a x
    exact (real_inner_self_eq_norm_sq _).symm
  have e2 : M'.l2NormSq (M'.localDeformationOperator A u) = M'.frameGeometry.integral (fun a x => ⟪M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x, u a x⟫) := by
    have : M'.l2NormSq (M'.localDeformationOperator A u) = M'.l2Inner (M'.localDeformationOperator A u) (M'.localDeformationOperator A u) := by
      unfold CompatibleMetric.l2NormSq CompatibleMetric.l2Inner; congr 1; funext a x; exact (real_inner_self_eq_norm_sq _).symm
    rw [this, hadj]; unfold CompatibleMetric.l2Inner; congr 1; funext a x; exact real_inner_comm _ _
  have e3 : M'.frameGeometry.integral (fun a x => ⟪M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x +
      divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x, u a x⟫) =
      M'.frameGeometry.integral (fun a x => ⟪M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x, u a x⟫) +
      M'.frameGeometry.integral (fun a x => ⟪divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x, u a x⟫) := by
    simp only [inner_add_left]; exact hMe.integral_add c2 c3
  have cK : 𝒜.IsContinuous (fun a x => K * ‖u a x‖ ^ 2) :=
    ⟨fun a b x hx => by simp only [c4.1 a b x hx], fun a => continuousOn_const.mul (c4.2 a)⟩
  have c1 : 𝒜.IsContinuous (fun a x => ⟪M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x +
      divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x, u a x⟫) := (hCA.isSmooth_inner hval hZS hu).1
  have e4 := hMe.integral_add cK c1
  have e5 : M'.frameGeometry.integral (fun a x => K * ‖u a x‖ ^ 2) = K * M'.l2NormSq u := hMe.integral_const_mul K _
  have hpos : 0 ≤ M'.frameGeometry.integral (fun a x => K * ‖u a x‖ ^ 2 + ⟪M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x +
      divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x, u a x⟫) := by
    apply hMe.integral_nonneg
    intro a x hx
    have hZ := hW (M'.frame a) (𝒜.chartTarget a) (A a) (M'.frame_isSmoothOn a) (hA.smooth a) x hx (u a) (hu.1 a)
    have h3 := abs_real_inner_le_norm (M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x +
      divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x) (u a x)
    have h4 := neg_abs_le ⟪M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x +
      divCovariantDeriv (M'.frame a) (P.domainFiberConnection (M'.frame a) (A a)) (u a) x, u a x⟫
    have h5 := mul_le_mul_of_nonneg_right hZ (norm_nonneg (u a x))
    have h6 := mul_le_mul_of_nonneg_right (hK a x hx) (sq_nonneg ‖u a x‖)
    have : M'.localDeformationAdjoint A (M'.localDeformationOperator A u) a x = P.adjointChiralCodiffOperator (M'.frame a) (A a) (P.unperturbedDeformationOperator (M'.frame a) (A a) (u a)) x := rfl
    rw [this] at h3 h4 ⊢
    nlinarith
  linarith

end LocalCovariantDerivL2Estimate

open LocalCovariantDerivL2Estimate in
theorem covariantDerivL2Estimate_holds [Fact CompositeOperatorCurvatureBound] [Fact CurvatureVolumeBounded] [Fact DeformationOperatorGlobalProperties] [Fact IntegrationByPartsIdentities] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasMetricConnectionCalculus] : CovariantDerivL2Estimate := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM b
  obtain ⟨Cw, hCw0, hW⟩ := (Fact.out : CompositeOperatorCurvatureBound) r s V P (fun _ => 0) hP
  obtain ⟨Cg, hCg0, hG⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B M hP hM
  refine ⟨Cw * (|b| + Cg), ?_⟩
  intro t ht B' A hA hF u hu
  have key := l2NormSq_localCovariantDeriv_le hP (B'.metric M t) (fun e U A he hA x hx u hu => (hW e U A he hA x hx).1 u hu) A hA
    (K := Cw * (|b| + Cg)) ?_ u hu
  · have e1 : (B'.metric M t).l2NormSq ((B'.metric M t).localCovariantDeriv A u) = (M t).l2NormSq ((M t).localCovariantDeriv A u) := l2NormSq_ofSameSpinTransitions _ _ _
    have e2 : (B'.metric M t).l2NormSq ((B'.metric M t).localDeformationOperator A u) = (M t).l2NormSq ((M t).localDeformationOperator A u) := l2NormSq_ofSameSpinTransitions _ _ _
    have e3 : (B'.metric M t).l2NormSq u = (M t).l2NormSq u := l2NormSq_ofSameSpinTransitions _ _ _
    rw [e1, e2, e3] at key; exact key
  intro a x hx
  have h1 : ‖selfDualFieldStrength ((M t).frame a) (A a) x‖ ≤ b := hF a x hx
  have h2 : ‖((M t).frame a).curvatureAsTensor x‖ ≤ Cg := (hG t ht).1 a x hx
  have h3 : ‖selfDualFieldStrength ((M t).frame a) (A a) x‖ + ‖((M t).frame a).curvatureAsTensor x‖ ≤ |b| + Cg := by
    linarith [le_abs_self b]
  exact mul_le_mul_of_nonneg_left h3 hCw0.le

instance instFactCovariantDerivL2Estimate
    [Fact CompositeOperatorCurvatureBound] [Fact CurvatureVolumeBounded] [Fact DeformationOperatorGlobalProperties] [Fact IntegrationByPartsIdentities] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasMetricConnectionCalculus] : Fact CovariantDerivL2Estimate := ⟨covariantDerivL2Estimate_holds⟩

end MonopoleEquations
