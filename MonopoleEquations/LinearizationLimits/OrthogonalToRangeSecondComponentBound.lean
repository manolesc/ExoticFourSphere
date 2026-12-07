import MonopoleEquations.LinearizationLimits.CokernelTestBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem l2NormSq_snd_le_of_isOrthogonalToRange [Fact DeformationOperatorGlobalProperties] [Fact LinearizationMapsSections] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P) {z : StabilizedConfiguration 𝒜 r s V p.numWords}
    (hc : M.IsSmoothConfigurationSection z.configuration) {τ : GaugeFactor r s → ℝ} {y : 𝒜.LocalFamily (EquationFibre r s V)} {h : 𝒜.LocalFamily V}
    (hco : z.IsOrthogonalToRange M τ y h) {b κ Cw Cv C : ℝ} (hb : CokernelTestBounds M p z τ b κ Cw Cv C) :
    M.l2NormSq (fun a x => (y a x).snd) ≤
      cokernelTestConstant P b κ Cw Cv C * (M.l2NormSq (fun a x => (y a x).fst) + M.l2NormSq h) := by
  have hG := integralProperties M.frameGeometry
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  set u : 𝒜.LocalFamily (ConfigurationFibre r s V) := fun a x => orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x) with hudef
  have hu : u ∈ B.configCocycle.smoothSections := by
    refine ⟨(hD.2.2.2.2.2.2.1 u).2 ⟨(smoothSectionCalculus M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle).isSmoothSection_zero, hco.2.1.1⟩, fun a x hx => ?_⟩
    show orthogonalSumMk (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h a x) = 0
    rw [hco.2.1.2 a x hx]; rfl
  have h0 : (0 : ThickenedTargetSpace 𝒜 V p.numWords).1 ∈ B.negativeActionCocycle.smoothSections := Submodule.zero_mem _
  have hLS := ((Fact.out : LinearizationMapsSections) r s V X P 𝒜 B M hP p z τ hp hx hc).2 u hu 0 h0
  have hY1 := (hD.2.2.2.2.2.2.2.1 _).1 hLS.1
  have hYy := (hD.2.2.2.2.2.2.2.1 y).1 hco.1.1
  have key := hco.2.2 u hu 0 h0
  have hwD := snd_eqOnTargets_chiralOperator_of_isOrthogonalToRange hP M hp hx hc hco hb.linearizationBounds
  have hdUγ := (hLS.2.2.1 z.spinorParameter).1
  have hdUF := (hLS.2.2.1 z.curvatureParameter).1
  have cSD := smoothSectionCalculus M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)
  have cP := smoothSectionCalculus M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have cM := smoothSectionCalculus M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have cWp := smoothSectionCalculus M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have cβL : 𝒜.IsContinuous fun a x => ⟪(y a x).fst, (z.linearizedFieldEquations M τ u 0 a x).fst⟫ :=
    (cSD.isSmooth_inner (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hYy.1 hY1.1).1
  have cw2 : 𝒜.IsContinuous fun a x => ‖(y a x).snd‖ ^ 2 := (cM.isSmooth_norm_sq (negativeActionCocycle_isOrthogonalCocycle hP) hYy.2).2.1
  have e1 : M.l2Inner y (z.linearizedFieldEquations M τ u 0) =
      M.l2Inner (fun a x => (y a x).fst) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).fst) +
        M.l2NormSq (fun a x => (y a x).snd) := by
    unfold CompatibleMetric.l2Inner CompatibleMetric.l2NormSq
    rw [← hG.integral_add cβL cw2]
    refine hG.integral_congr fun a x hx => ?_
    show _ = ⟪(y a x).fst, (z.linearizedFieldEquations M τ u 0 a x).fst⟫ + ‖(y a x).snd‖ ^ 2
    have hw' : (y a x).snd = P.chiralOperator (M.frame a) (z.configuration.potential a) (h a) x := hwD a hx
    rw [inner_orthogonalSum_eq, linearizedFieldEquations_matter_snd, ← hw', real_inner_self_eq_norm_sq]
  have hb1 := abs_l2Inner_le M (cSD.isSmooth_norm_sq (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hYy.1).1 (cSD.isSmooth_norm_sq (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hY1.1).1 cβL one_pos
  have hb2 := abs_l2Inner_le M (cP.isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hco.2.1.1).1 (cP.isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hLS.2.1).1
    (cP.isSmooth_inner (positiveActionCocycle_isOrthogonalCocycle hP) hco.2.1.1 hLS.2.1).1 one_pos
  have hn2u : M.l2NormSq u = M.l2NormSq h := l2NormSq_congr_norm M fun a x _ => norm_orthogonalSumMk_right (h a x)
  have hdU1 : ∀ γ : StandardInnerSpace p.numWords, ‖γ‖ ≤ 1 → M.l2NormSq (p.wordCombinationDeriv M z.configuration γ u) ≤ C * M.l2NormSq h := by
    intro γ hγ
    have := hb.linearizationBounds.l2NormSq_paramDeriv_le u hu γ
    rw [hn2u] at this
    have h2 : ‖γ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg γ]
    have h3 : C * ‖γ‖ ^ 2 * M.l2NormSq h ≤ C * M.l2NormSq h :=
      mul_le_mul_of_nonneg_right (by nlinarith [hb.linearizationConstant_nonneg]) (l2NormSq_nonneg M h)
    linarith
  have hdw : ‖p.extension.weightDeriv M z.configuration u‖ ^ 2 ≤ C * M.l2NormSq h := hb.linearizationBounds.norm_sq_weightDeriv_le u hu
  set dw := ‖p.extension.weightDeriv M z.configuration u‖
  set K1 := 2 * (momentMapBoundConstant P * κ * Cw * b)
  set K3 := momentMapBoundConstant P * κ * b ^ 2 * dw
  have hK1 : 0 ≤ K1 := by have := momentMapBoundConstant_nonneg (P := P); have := hb.couplingBound_nonneg; have := hb.weightBound_nonneg; have := hb.matterBound_nonneg; positivity
  have cH : 𝒜.IsContinuous fun a x => ‖h a x‖ := (cP.isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hco.2.1.1).1
  have cdF : 𝒜.IsContinuous fun a x => ‖p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x‖ := (cWp.isSmooth_norm_sq hD.1 hdUF).1
  have cdγ : 𝒜.IsContinuous fun a x => ‖p.wordCombinationDeriv M z.configuration z.spinorParameter u a x‖ := (cWp.isSmooth_norm_sq hD.1 hdUγ).1
  have nL : M.l2NormSq (fun a x => (z.linearizedFieldEquations M τ u 0 a x).fst) ≤
      4 * (M.frameGeometry.integral (fun a x => (K1 * ‖h a x‖) ^ 2) + M.frameGeometry.integral (fun _ _ => K3 ^ 2) +
        M.frameGeometry.integral (fun a x => ‖p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x‖ ^ 2) + M.frameGeometry.integral (fun _ _ => (0 : ℝ) ^ 2)) := by
    refine l2NormSq_le_of_norm_le_sum_four M (cSD.isSmooth_norm_sq (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hY1.1).1 (isContinuous_mul (isContinuous_const K1) cH) (isContinuous_const K3) cdF
      (isContinuous_const 0) fun a x hx => ?_
    rw [linearizedFieldEquations_matter_fst]
    have hΦ := hb.norm_matterField_le a x hx
    have hwh : ‖p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (h a x)‖ ≤ Cw * ‖h a x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb.norm_weight_le (norm_nonneg _))
    have hwΦ : ‖p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (z.configuration.matterField a x)‖ ≤ Cw * b :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hb.norm_weight_le hΦ (norm_nonneg _) hb.weightBound_nonneg)
    have hdΦ : ‖p.extension.weightDeriv M z.configuration u (z.configuration.matterField a x)‖ ≤ dw * b :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hΦ (norm_nonneg _))
    have t1 := norm_scaledMomentMap_le_of_le (P := P) τ hb.norm_coupling_le hwh hΦ
    have t2 := norm_scaledMomentMap_le_of_le (P := P) τ hb.norm_coupling_le hwΦ (le_refl ‖h a x‖)
    have t3 := norm_scaledMomentMap_le_of_le (P := P) τ hb.norm_coupling_le hdΦ hΦ
    have hsnd_le : ‖(p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd‖ ≤ ‖p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x‖ :=
      (norm_snd_le_norm_pair _).trans (norm_snd_le_norm_pair _)
    have n1 := norm_sub_le (-P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (h a x)) (z.configuration.matterField a x) -
        P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (z.configuration.matterField a x)) (h a x) -
        P.scaledMomentMap τ (p.extension.weightDeriv M z.configuration u (z.configuration.matterField a x)) (z.configuration.matterField a x)) (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd
    have n2 := norm_sub_le (-P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (h a x)) (z.configuration.matterField a x) -
        P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (z.configuration.matterField a x)) (h a x))
        (P.scaledMomentMap τ (p.extension.weightDeriv M z.configuration u (z.configuration.matterField a x)) (z.configuration.matterField a x))
    have n3 := norm_sub_le (-P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (h a x)) (z.configuration.matterField a x))
        (P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (z.configuration.matterField a x)) (h a x))
    have n4 := norm_neg (P.scaledMomentMap τ (p.extension.weightOperator (p.extension.blockSqNorms M z.configuration) (h a x)) (z.configuration.matterField a x))
    have e1' : momentMapBoundConstant P * (κ * (Cw * ‖h a x‖) * b) + momentMapBoundConstant P * (κ * (Cw * b) * ‖h a x‖) = K1 * ‖h a x‖ := by
      simp only [K1]; ring
    have e3' : momentMapBoundConstant P * (κ * (dw * b) * b) = K3 := by simp only [K3]; ring
    linarith
  have nH : M.l2NormSq (z.linearizedAdjointEquation M u 0) ≤ C * M.l2NormSq h := by
    refine le_trans ?_ (hdU1 z.spinorParameter hb.norm_parameter_le_one)
    refine l2NormSq_mono M (cP.isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hLS.2.1).1 cdγ fun a x _ => ?_
    rw [linearizedAdjointEquation_matter, norm_neg]; exact norm_fst_le_norm_pair _
  have i1 : M.frameGeometry.integral (fun a x => (K1 * ‖h a x‖) ^ 2) = K1 ^ 2 * M.l2NormSq h := integral_const_mul_sq M K1 _
  have i2 : M.frameGeometry.integral (fun _ _ => K3 ^ 2) ≤ (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * C * Cv * M.l2NormSq h := by
    rw [integral_const_sq]
    have hv := hb.volume_le
    have h1 : K3 ^ 2 = (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * dw ^ 2 := by simp only [K3]; ring
    have h2 : 0 ≤ M.frameGeometry.integral (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => (1 : ℝ)) := hG.integral_nonneg fun _ _ _ => zero_le_one
    have h3 : K3 ^ 2 * M.frameGeometry.integral (fun _ _ => 1) ≤ K3 ^ 2 * Cv := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    have h4 : K3 ^ 2 ≤ (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * (C * M.l2NormSq h) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left hdw (sq_nonneg _)
    have h5 : K3 ^ 2 * Cv ≤ (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * (C * M.l2NormSq h) * Cv :=
      mul_le_mul_of_nonneg_right h4 hb.volumeBound_nonneg
    nlinarith
  have i3 : M.frameGeometry.integral (fun a x => ‖p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x‖ ^ 2) ≤ C * M.l2NormSq h := hdU1 z.curvatureParameter hb.norm_constraintParameter_le_one
  have i4 := integral_zero_sq M
  have hβ := l2NormSq_nonneg M (fun a x => (y a x).fst)
  have hh := l2NormSq_nonneg M h
  have hn2w : M.l2NormSq (fun a x => (y a x).snd) ≤
      |M.l2Inner (fun a x => (y a x).fst) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).fst)| + |M.l2Inner h (z.linearizedAdjointEquation M u 0)| := by
    have := le_abs_self (-M.l2Inner (fun a x => (y a x).fst) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).fst))
    have := le_abs_self (-M.l2Inner h (z.linearizedAdjointEquation M u 0))
    rw [abs_neg] at *
    linarith
  have hK2 : cokernelTestConstant P b κ Cw Cv C * (M.l2NormSq (fun a x => (y a x).fst) + M.l2NormSq h) =
      (1 + C) * (M.l2NormSq (fun a x => (y a x).fst) + M.l2NormSq h) +
      4 * (4 * (momentMapBoundConstant P * κ * Cw * b) ^ 2 + (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * C * Cv + C) *
        (M.l2NormSq (fun a x => (y a x).fst) + M.l2NormSq h) := by unfold cokernelTestConstant; ring
  have hK1sq : K1 ^ 2 = 4 * (momentMapBoundConstant P * κ * Cw * b) ^ 2 := by simp only [K1]; ring
  have hC := hb.linearizationConstant_nonneg
  have hQ : 0 ≤ 4 * (momentMapBoundConstant P * κ * Cw * b) ^ 2 + (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * C * Cv + C := by
    have := hb.volumeBound_nonneg; positivity
  have hQβ : 0 ≤ (4 * (4 * (momentMapBoundConstant P * κ * Cw * b) ^ 2 + (momentMapBoundConstant P * κ * b ^ 2) ^ 2 * C * Cv + C)) *
      M.l2NormSq (fun a x => (y a x).fst) := by positivity
  rw [hK2]
  rw [i1, i4, hK1sq] at nL
  nlinarith

end CokernelEstimates
end MonopoleEquations
