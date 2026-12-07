import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.LinearizationLimits.LFourElementaryInequalities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace LFourCovariantDerivBound

theorem sq_le_of_le_mul_add {C g c K F p T u d l : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hF : 0 ≤ F) (hg : 0 ≤ g)
    (hp : p ≤ c * F) (hT : T ≤ g) (hu0 : 0 ≤ u) (hu : u ≤ K) (hl0 : 0 ≤ l)
    (hl : l ≤ C * (p + T) * u + d) :
    l ^ 2 ≤ 2 * d ^ 2 + (4 * (C * K * c) ^ 2 * F ^ 2 + 4 * (C * K * g) ^ 2 * 1) := by
  have h1 : C * (p + T) * u ≤ C * (c * F + g) * K :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hp hT) hC) hu hu0 (by positivity)
  have h2 : l ^ 2 ≤ (C * K * c * F + C * K * g + d) ^ 2 :=
    pow_le_pow_left₀ hl0 (by linarith) 2
  nlinarith [sq_nonneg (C * K * c * F + C * K * g - d), sq_nonneg (C * K * c * F - C * K * g)]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

set_option maxHeartbeats 800000 in
theorem l4Norm_localCovariantDeriv_and_deformation_le [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus]
    (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {C g c K C₀ : ℝ} (hC : 0 < C) (hg : 0 < g) (hc0 : 0 ≤ c)
    (hc : ∀ F, ‖selfDualComponents (InfinitesimalGaugeAlgebra r s) F‖ ≤ c * ‖F‖)
    (hW : ∀ (e : Frame) U A, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
      ∀ x ∈ U, (∀ u : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ u U →
      ‖P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x + divCovariantDeriv e (P.domainFiberConnection e A) u x‖ ≤ C * (‖selfDualFieldStrength e A x‖ + ‖e.curvatureAsTensor x‖) * ‖u x‖) ∧
      ∀ i j, ‖curvature e (P.domainFiberConnection e A) x i j‖ ≤ C * (‖fieldStrength e A x‖ + ‖e.curvatureAsTensor x‖))
    (gT : 𝒜.IsNormBoundedBy (fun a => (M.frame a).curvatureAsTensor) g) (gV : M.frameGeometry.integral (fun _ _ => 1) ≤ g)
    (gR : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ j k, |(M.frame a).contractedCurvature x j k| ≤ g) {κ₀ : ℝ}
    (hκ₀ : κ₀ = max K (max (2 * C ^ 2 * K + 2 * (C * g + g) ^ 2 * g)
      (2 * K + (4 * (C * K * c) ^ 2 * K + 4 * (C * K * g) ^ 2 * g))))
    (h₀ : ∀ (κ : TransitionCocycle 𝒜 (DeformationDomainFiber r s V)) Γ
      (ρ : 𝒜.LocalFamily ℝ), κ.IsOrthogonalCocycle → κ.IsMetricConnection M.frameGeometry Γ → 𝒜.IsContinuous ρ → M.l2NormSq ρ ≤ κ₀ →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, ‖curvature (M.frame a) (Γ a) x i j‖ ≤ ρ a x ∧ |(M.frame a).contractedCurvature x i j| ≤ ρ a x) →
      ∀ u, κ.IsSmoothSection u → 𝒜.IsNormBoundedBy u κ₀ → M.l2NormSq (fun a => divCovariantDeriv (M.frame a) (Γ a) (u a)) ≤ κ₀ →
      M.integralNormPowFour (fun a => covariantDeriv (M.frame a) (Γ a) (u a)) ≤ C₀)
    {A} (hA : M.IsConnection A) (hF : M.l2NormSq (M.localCurvature A) ≤ K) {u} (hu : B.positiveFieldCocycle.IsSmoothSection u) (hb : 𝒜.IsNormBoundedBy u K)
    (hL : M.l2NormSq (M.localDeformationAdjoint A (M.localDeformationOperator A u)) ≤ K) :
    M.integralNormPowFour (M.localCovariantDeriv A u) ≤ max C₀ (‖principalSymbol P.deformationSymbol‖ ^ 4 * C₀) ∧
      M.integralNormPowFour (M.localDeformationOperator A u) ≤ max C₀ (‖principalSymbol P.deformationSymbol‖ ^ 4 * C₀) := by
  subst hκ₀
  obtain ⟨vp, vm, vT, -, -, -, -, -, dA⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  obtain ⟨cp, -, sp, sm, -⟩ := dA A hA
  have hD := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).1
  have mA := Fact.out (p := IntegralPropertiesHold) M.frameGeometry
  have cP := Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have cM := Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry B.negativeFieldCocycle B.positiveFieldCocycle
  have cT := Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry B.cotangentAdjointCocycle B.positiveFieldCocycle
  have cTT := Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry (B.cotangentAdjointCocycle.cotangentTensor M.frameGeometry) B.positiveFieldCocycle
  have hcalc := Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry (B.positiveFieldCocycle.cotangentTensor M.frameGeometry) B.positiveFieldCocycle
  have nP := (Fact.out (p := HasMetricConnectionCalculus) M.frameGeometry).2.2 _ _ B.positiveFieldCocycle (fun a => P.domainFiberConnection (M.frame a) (A a)) vp cp
  have sF : (B.cotangentAdjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection (M.localCurvature A) := (Fact.out (p := HasSmoothOperations) M 0 hP).isSmoothSection_fieldStrength hA
  have fF := cTT.isSmooth_norm_sq (cT.cotangentTensor_isOrthogonalCocycle vT) sF
  have hF' : M.frameGeometry.integral (fun a x => ‖M.localCurvature A a x‖ ^ 2) ≤ K := hF
  have hL' : M.frameGeometry.integral (fun a x => ‖M.localDeformationAdjoint A (M.localDeformationOperator A u) a x‖ ^ 2) ≤ K := hL
  have fρ : 𝒜.IsContinuous fun a x => C * ‖M.localCurvature A a x‖ + (C * g + g) := isContinuous_add (isContinuous_const_mul C fF.1) (isContinuous_const _)
  have fL := (cP.isSmooth_norm_sq vp (sm _ (sp u hu))).2.1
  have key := h₀ _ _ _ vp cp fρ ?_ ?_ u hu
    (fun a x hx => (hb a x hx).trans (le_max_left _ _)) ?_
  · refine ⟨key.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
    have f4 := isContinuous_pow 4 (hcalc.isSmooth_norm_sq (cP.cotangentTensor_isOrthogonalCocycle vp) (nP.isSmoothSection_covariantDeriv hu)).1
    refine (mA.integral_mono (isContinuous_pow 4 (cM.isSmooth_norm_sq vm (sp u hu)).1) (isContinuous_const_mul (‖principalSymbol P.deformationSymbol‖ ^ 4) f4)
      fun a x hx => ?_).trans ?_
    · have d1 := ((hu.1 a).contDiffAt ((M.frame_isSmoothOn a).isOpen.mem_nhds hx)).differentiableAt
        (by simp)
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
      have e : M.localDeformationOperator A u a x = _ := (hD (M.frame a) (A a) (u a) x d1).trans (firstOrderOperator_eq_principalSymbol _)
      rw [e]
      exact ContinuousLinearMap.le_opNorm _ _
    · rw [mA.integral_const_mul]
      exact mul_le_mul_of_nonneg_left key (by positivity)
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    refine (mA.integral_mono (isContinuous_pow 2 (f := fun a x => ‖C * ‖M.localCurvature A a x‖ + (C * g + g)‖)
      ⟨fun a b x hx => congrArg norm (fρ.1 a b x hx), fun a => (fρ.2 a).norm⟩)
      (isContinuous_add (isContinuous_const_mul (2 * C ^ 2) fF.2.1) (isContinuous_const_mul (2 * (C * g + g) ^ 2) (isContinuous_const 1)))
      fun a x hx => ?_).trans ?_
    · rw [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (C * ‖M.localCurvature A a x‖ - (C * g + g))]
    · rw [mA.integral_add (isContinuous_const_mul _ fF.2.1) (isContinuous_const_mul _ (isContinuous_const 1)), mA.integral_const_mul, mA.integral_const_mul]
      gcongr
  · intro a x hx i j
    have h1 := (hW _ _ _ (M.frame_isSmoothOn a) (hA.smooth a) x hx).2 i j
    have h2 := mul_le_mul_of_nonneg_left (gT a x hx) hC.le
    have h3 := gR a x hx i j
    have h4 : 0 ≤ C * ‖M.localCurvature A a x‖ := by positivity
    have h5 : 0 ≤ C * g := by positivity
    refine ⟨h1.trans ?_, h3.trans (by linarith)⟩
    show C * (‖M.localCurvature A a x‖ + _) ≤ _
    linarith
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    have fl : 𝒜.IsContinuous fun a x => ‖divCovariantDeriv (M.frame a) (P.domainFiberConnection (M.frame a) (A a)) (u a) x‖ ^ 2 := by
      have h := (cP.isSmooth_norm_sq vp (nP.isSmoothSection_traceSecondCovariantDeriv hu)).2.1
      rw [show M.frameGeometry.frame = M.frame from rfl] at h
      exact h
    unfold CompatibleMetric.l2NormSq
    refine (mA.integral_mono fl (isContinuous_add (isContinuous_const_mul 2 fL)
      (isContinuous_add (isContinuous_const_mul (4 * (C * K * c) ^ 2) fF.2.1) (isContinuous_const_mul (4 * (C * K * g) ^ 2) (isContinuous_const 1))))
      fun a x hx => ?_).trans ?_
    · have h1 := (hW _ _ _ (M.frame_isSmoothOn a) (hA.smooth a) x hx).1 (u a) (hu.1 a)
      have h2 := (norm_le_add_norm_add' _ _).trans (add_le_add h1 le_rfl)
      unfold selfDualFieldStrength at h2
      have h3 := sq_le_of_le_mul_add hC.le hc0 (norm_nonneg _) hg.le (hc (fieldStrength (M.frame a) (A a) x)) (gT a x hx)
        (norm_nonneg _) (hb a x hx) (norm_nonneg _) h2
      unfold CompatibleMetric.localDeformationAdjoint CompatibleMetric.localDeformationOperator CompatibleMetric.localCurvature
      exact h3
    · rw [mA.integral_add (isContinuous_const_mul _ fL) (isContinuous_add (isContinuous_const_mul _ fF.2.1) (isContinuous_const_mul _ (isContinuous_const 1))),
        mA.integral_add (isContinuous_const_mul _ fF.2.1) (isContinuous_const_mul _ (isContinuous_const 1)), mA.integral_const_mul, mA.integral_const_mul,
        mA.integral_const_mul]
      gcongr

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] in
theorem ofSameSpinTransitions_operators_eq (M : CompatibleMetric B) {B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') :
    (M.ofSameSpinTransitions h).frameGeometry.integral = M.frameGeometry.integral ∧ (M.ofSameSpinTransitions h).localDeformationOperator = M.localDeformationOperator ∧ (M.ofSameSpinTransitions h).localDeformationAdjoint = M.localDeformationAdjoint ∧
      (M.ofSameSpinTransitions h).localCurvature = M.localCurvature ∧ (M.ofSameSpinTransitions h).localCovariantDeriv = M.localCovariantDeriv := by
  have he : (M.ofSameSpinTransitions h).frame = M.frame := rfl
  have hg : (M.ofSameSpinTransitions h).frameGeometry.frame = M.frameGeometry.frame := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext f; rw [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure, OrthonormalFrameMetric.frameVolumeMeasure, hg]
  · funext A u; unfold CompatibleMetric.localDeformationOperator; rw [he]
  · funext A u; unfold CompatibleMetric.localDeformationAdjoint; rw [he]
  · funext A; unfold CompatibleMetric.localCurvature; rw [he]
  · funext A u; unfold CompatibleMetric.localCovariantDeriv; rw [he]
end LFourCovariantDerivBound
open LFourCovariantDerivBound

theorem l4CovariantDerivBound [Fact L4GradientBoundOfBoundedSection] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations]
    [Fact CompositeOperatorCurvatureBound] [Fact CurvatureVolumeBounded] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] : L4CovariantDerivBound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM K
  obtain ⟨C, hC, hW⟩ := (Fact.out : CompositeOperatorCurvatureBound) r s V P 0 hP
  obtain ⟨g, hg, hG⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B M hP hM
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ F, ‖selfDualComponents (InfinitesimalGaugeAlgebra r s) F‖ ≤ c * ‖F‖ :=
    ⟨_, norm_nonneg _, (selfDualComponents (InfinitesimalGaugeAlgebra r s)).le_opNorm⟩
  obtain ⟨C₀, h₀⟩ := (Fact.out : L4GradientBoundOfBoundedSection) (max K (max (2 * C ^ 2 * K + 2 * (C * g + g) ^ 2 * g)
    (2 * K + (4 * (C * K * c) ^ 2 * K + 4 * (C * K * g) ^ 2 * g))))
  refine ⟨max C₀ (‖principalSymbol P.deformationSymbol‖ ^ 4 * C₀), ?_⟩
  intro t ht B' A hA hF u hu hb hL
  obtain ⟨gT, gV, gR, -⟩ := hG t ht
  obtain ⟨e1, e2, e3, e4, e5⟩ := ofSameSpinTransitions_operators_eq (M t) B'.2.1
  have := l4Norm_localCovariantDeriv_and_deformation_le ((M t).ofSameSpinTransitions B'.2.1) hP hC hg hc0 hc hW gT (by rw [e1]; exact gV)
    (fun a x hx => (gR a x hx).2) rfl (h₀ r s V X P 𝒜 B'.1 _ hP _) hA
    (by rw [CompatibleMetric.l2NormSq, e1, e4]; exact hF) hu hb (by rw [CompatibleMetric.l2NormSq, e1, e2, e3]; exact hL)
  rw [CompatibleMetric.integralNormPowFour, CompatibleMetric.integralNormPowFour, e1, e2, e5] at this
  exact this

instance instFactL4GradientEstimate
    [Fact L4GradientBoundOfBoundedSection] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations]
    [Fact CompositeOperatorCurvatureBound] [Fact CurvatureVolumeBounded] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] : Fact L4CovariantDerivBound := ⟨l4CovariantDerivBound⟩
end MonopoleEquations
