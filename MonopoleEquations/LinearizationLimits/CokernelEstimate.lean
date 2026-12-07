import MonopoleEquations.LinearizationLimits.SameSpinTransitionInvariance
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open CokernelEstimates in
theorem cokernel_estimate [Fact ZeroOrderTermsL2Bound] [Fact LinearizationMapsSections] [Fact CovariantDerivL2Estimate] [Fact UniformL4Bound] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact CurvatureVolumeBounded] : CokernelEstimate := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM p b κ hp hx hBig
  obtain ⟨CL, hLE⟩ := (Fact.out : ZeroOrderTermsL2Bound) r s V X P 𝒜 B M hP hM p b κ hp hx hBig
  obtain ⟨Cc, hCov⟩ := (Fact.out : CovariantDerivL2Estimate) r s V X P 𝒜 B M hP hM b
  obtain ⟨Cs, hSob⟩ := (Fact.out : UniformL4Bound) r s V X P 𝒜 B M hP hM
  obtain ⟨Cg, _, hGB⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B M hP hM
  set k2 := cokernelTestConstant P |b| |κ| |CL| |Cg| |CL| with hk2
  set Q := |CL| + 1 with hQ
  set Kb := (symbolNormMulActionNorm P * |b|) ^ 2 + 1 with hKb
  set KK := starSymbolNormMulActionNorm P ^ 2 * max 1 (|CL| * |Cs|) with hKK
  refine ⟨1 + 2 * k2 + 4 * (2 * Q + Kb * k2 + KK * (1 + |Cc| + k2)) + |Cc|, ?_⟩
  intro B' z τ hL y h hco
  obtain ⟨_, hD4, _, hwt, hlin⟩ := hLE B' z τ hL
  have hc := hL.isConfiguration
  have hG := integralProperties (M z.time).frameGeometry
  have hb : CokernelTestBounds (B'.metric M z.time) p z τ |b| |κ| |CL| |Cg| |CL| :=
    { matterBound_nonneg := abs_nonneg _
      couplingBound_nonneg := abs_nonneg _
      weightBound_nonneg := abs_nonneg _
      volumeBound_nonneg := abs_nonneg _
      linearizationConstant_nonneg := abs_nonneg _
      norm_matterField_le := fun a x hx => (hL.isNormBoundedBy_and_curvature_le.1 a x hx).trans (le_abs_self b)
      norm_coupling_le := hL.norm_parameters_le.2.2.trans (le_abs_self κ)
      norm_parameter_le_one := hL.norm_parameters_le.1
      norm_constraintParameter_le_one := hL.norm_parameters_le.2.1
      norm_weight_le := hwt.trans (le_abs_self _)
      volume_le := by
        have := (hGB z.time hL.time_mem_Icc).2.1
        rw [integral_frameGeometry_equivalentOffFiniteMetric]; exact this.trans (le_abs_self _)
      linearizationBounds := ⟨fun u hu γ => by
          have h1 := (hlin u hu).1 γ
          rw [← l2NormSq_equivalentOffFiniteMetric B' M z.time, ← l2NormSq_equivalentOffFiniteMetric B' M z.time] at h1
          have h2 : CL * ‖γ‖ ^ 2 * (B'.metric M z.time).l2NormSq u ≤ |CL| * ‖γ‖ ^ 2 * (B'.metric M z.time).l2NormSq u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
              (l2NormSq_nonneg _ _)
          linarith,
        fun u hu => by
          have h1 := (hlin u hu).2.2
          rw [← l2NormSq_equivalentOffFiniteMetric B' M z.time] at h1
          have h2 : CL * (B'.metric M z.time).l2NormSq (fun a x => (u a x).snd) ≤
              |CL| * (B'.metric M z.time).l2NormSq (fun a x => (u a x).snd) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (l2NormSq_nonneg _ _)
          linarith⟩ }
  set M' := B'.metric M z.time with hM'
  have hp' : p.IsAdmissible B'.1 := thickening_isAdmissible_of_sameSpinTransitions B'.2.1 hp
  have hw := snd_eqOnTargets_chiralOperator_of_isOrthogonalToRange hP M' hp' hx hc hco hb.linearizationBounds
  have h2 := l2NormSq_snd_le_of_isOrthogonalToRange hP M' hp' hx hc hco hb
  have hD' := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B'.1 M' hP
  have hcon := hD'.2.2.2.2.2.2.2.2 z.configuration.potential hc.1.isConnection
  have hsob := integralNormPowFour_le_of_chiralOperator_eq hP (M z.time) B'.1 B'.2.1 hc.1.isConnection hco.2.1.1 hw
    (fun u hu => hCov z.time hL.time_mem_Icc B' z.configuration.potential hc.1.isConnection hL.isNormBoundedBy_and_curvature_le.2.1 u hu)
    (fun u hu => hSob z.time hL.time_mem_Icc (DeformationDomainFiber r s V) B'.1.positiveFieldCocycle _ hD'.1 (isCompatibleConnection_of_ofSameSpinTransitions B'.2.1 (M z.time) hcon.1) u hu)
  set R := (1 + |Cc|) * (M z.time).l2NormSq h + (M z.time).l2NormSq (fun a x => (y a x).snd) with hR
  have hR0 : 0 ≤ R := by
    have := l2NormSq_nonneg (M z.time) h; have := l2NormSq_nonneg (M z.time) (fun a x => (y a x).snd); positivity
  have hn4' : M'.integralNormPowFour h ≤ |Cs| * R ^ 2 := by rw [integralNormPowFour_equivalentOffFiniteMetric]; exact hsob
  have hD4' : M'.integralNormPowFour (fun a => P.chiralOperator (M'.frame a) (z.configuration.potential a) (z.configuration.matterField a)) ≤ |CL| := by
    rw [integralNormPowFour_equivalentOffFiniteMetric]; exact hD4.trans (le_abs_self _)
  have h4 := l2NormSq_cutoffCotangentGaugeAlgebraPart_le hP M' hp' hx hc hco hb hR0 (abs_nonneg Cs) hn4' hD4'
  simp only [hM', l2NormSq_equivalentOffFiniteMetric] at h2 h4
  simp only [← hM'] at h4
  have hYy := (hD'.2.2.2.2.2.2.2.1 y).1 hco.1.1
  have cA := smoothSectionCalculus (M z.time).frameGeometry B'.1.adjointCocycle B'.1.adjointCocycle
  have hcoW : B'.1.positiveFieldCocycle.IsSmoothSection (cokernelSection y h) := (hD'.2.2.2.2.1 _).2 ⟨hco.2.1.1, cA.isSmoothSection_zero, hYy.1⟩
  have hcovc := hCov z.time hL.time_mem_Icc B' z.configuration.potential hc.1.isConnection hL.isNormBoundedBy_and_curvature_le.2.1 (cokernelSection y h) hcoW
  refine ⟨hcoW, hw, ?_⟩
  have cSD := smoothSectionCalculus (M z.time).frameGeometry (B'.1.selfDualCocycle B'.1.adjointCocycle) (B'.1.selfDualCocycle B'.1.adjointCocycle)
  have cM := smoothSectionCalculus (M z.time).frameGeometry B'.1.negativeActionCocycle B'.1.negativeActionCocycle
  have cTg := smoothSectionCalculus (M z.time).frameGeometry B'.1.cotangentAdjointCocycle B'.1.cotangentAdjointCocycle
  have cβ2 := (cSD.isSmooth_norm_sq (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hYy.1).2.1
  have cw2 := (cM.isSmooth_norm_sq (negativeActionCocycle_isOrthogonalCocycle hP) hYy.2).2.1
  have ny : (M z.time).l2NormSq y = (M z.time).l2NormSq (fun a x => (y a x).fst) + (M z.time).l2NormSq (fun a x => (y a x).snd) := by
    unfold CompatibleMetric.l2NormSq; rw [← hG.integral_add cβ2 cw2]; congr 1; funext a x; exact norm_sq_orthogonalSum_eq _
  have ncw : (M z.time).l2NormSq (cokernelSection y h) = (M z.time).l2NormSq h + (M z.time).l2NormSq (fun a x => (y a x).fst) := by
    have ch2 := ((smoothSectionCalculus (M z.time).frameGeometry B'.1.positiveActionCocycle B'.1.positiveActionCocycle).isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hco.2.1.1).2.1
    unfold CompatibleMetric.l2NormSq; rw [← hG.integral_add ch2 cβ2]; congr 1; funext a x
    show ‖orthogonalSumMk (h a x) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (y a x).fst)‖ ^ 2 = _
    rw [norm_sq_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd, norm_orthogonalSumMk_right]
  have hv : B'.1.positiveFieldCocycle.IsSmoothSection fun a x => orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (y a x).fst) :=
    (hD'.2.2.2.2.1 _).2 ⟨(smoothSectionCalculus (M z.time).frameGeometry B'.1.positiveActionCocycle B'.1.positiveActionCocycle).isSmoothSection_zero, cA.isSmoothSection_zero, hYy.1⟩
  have hα0S : B'.1.cotangentAdjointCocycle.IsSmoothSection (cutoffCotangentGaugeAlgebraPart M' z.configuration.potential y) :=
    cTg.isSmoothSection_indicatorTarget ((hD'.2.2.2.2.2.1 _).1 (hcon.2.2.1 _ hv)).2
  have ca2 := (cTg.isSmooth_norm_sq hD'.2.2.1 hα0S).2.1
  have nDp : (M z.time).l2NormSq ((M z.time).localDeformationOperator z.configuration.potential (cokernelSection y h)) =
      (M z.time).l2NormSq (fun a x => (y a x).snd) + (M z.time).l2NormSq (cutoffCotangentGaugeAlgebraPart M' z.configuration.potential y) := by
    unfold CompatibleMetric.l2NormSq; rw [← hG.integral_add cw2 ca2]
    refine hG.integral_congr fun a x hx => ?_
    have hw' : (y a x).snd = P.chiralOperator (M'.frame a) (z.configuration.potential a) (h a) x := hw a hx
    show ‖orthogonalSumMk (P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (fun x' => (cokernelSection y h a x').fst) x)
      (QuaternionicRepresentation.codiffSelfDualAdjoint ((M z.time).frame a) (z.configuration.potential a) (fun x' => (cokernelSection y h a x').snd) x)‖ ^ 2 = _
    rw [norm_sq_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd, hw', cutoffCotangentGaugeAlgebraPart_eq_codiffSelfDualAdjoint M' z.configuration.potential y a x hx]
    rfl
  rw [nDp, ncw] at hcovc
  rw [ny, ncw]
  set nβ := (M z.time).l2NormSq (fun a x => (y a x).fst)
  set nw := (M z.time).l2NormSq (fun a x => (y a x).snd)
  set nh := (M z.time).l2NormSq h
  set na := (M z.time).l2NormSq (cutoffCotangentGaugeAlgebraPart M' z.configuration.potential y)
  set nc := (M z.time).l2NormSq ((M z.time).localCovariantDeriv z.configuration.potential (cokernelSection y h))
  have hβ0 : 0 ≤ nβ := l2NormSq_nonneg _ _
  have hh0 : 0 ≤ nh := l2NormSq_nonneg _ _
  have hw0 : 0 ≤ nw := l2NormSq_nonneg _ _
  have hQ0 : 0 ≤ Q := by positivity
  have hKb0 : 0 ≤ Kb := by positivity
  have hKK0 : 0 ≤ KK := by positivity
  have h2' : nw ≤ k2 * (nβ + nh) := h2
  have h4' : na ≤ 4 * (Q * nβ + Kb * nw + Q * nh + KK * R) := h4
  have p1 : Kb * nw ≤ Kb * (k2 * (nβ + nh)) := mul_le_mul_of_nonneg_left h2 hKb0
  have p2 : KK * R ≤ KK * ((1 + |Cc|) * (nh + nβ) + k2 * (nβ + nh)) := by
    refine mul_le_mul_of_nonneg_left ?_ hKK0
    have : (1 + |Cc|) * nh ≤ (1 + |Cc|) * (nh + nβ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hR]; linarith
  have p3 : Cc * (nh + nβ) ≤ |Cc| * (nh + nβ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have p4 : Q * nβ + Q * nh ≤ 2 * Q * (nh + nβ) := by nlinarith
  have eK : (1 + 2 * k2 + 4 * (2 * Q + Kb * k2 + KK * (1 + |Cc| + k2)) + |Cc|) * (nh + nβ) =
      (nh + nβ) + 2 * (k2 * (nβ + nh)) + 4 * (2 * Q * (nh + nβ) + Kb * (k2 * (nβ + nh)) +
        KK * ((1 + |Cc|) * (nh + nβ) + k2 * (nβ + nh))) + |Cc| * (nh + nβ) := by ring
  rw [eK]
  linarith

instance instFactCokernelEstimate
    [Fact ZeroOrderTermsL2Bound] [Fact LinearizationMapsSections] [Fact CovariantDerivL2Estimate] [Fact UniformL4Bound] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact CurvatureVolumeBounded] : Fact CokernelEstimate := ⟨cokernel_estimate⟩

end MonopoleEquations
