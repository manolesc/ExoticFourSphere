import MonopoleEquations.LinearizationLimits.PotentialLinearization
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem mul_le_div_eight_of_le_mul {C A N δ : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hN : N ≤ C * A) (hδ : δ = 1 / (8 * (C + 1))) :
    δ * N ≤ A / 8 := by
  have h1 : 0 < C + 1 := by linarith
  have h2 : δ * (C + 1) = 1 / 8 := by rw [hδ]; field_simp
  have h3 : 0 ≤ δ := by rw [hδ]; positivity
  calc δ * N ≤ δ * (C * A) := mul_le_mul_of_nonneg_left hN h3
    _ ≤ δ * ((C + 1) * A) := mul_le_mul_of_nonneg_left (by nlinarith) h3
    _ = A / 8 := by rw [← mul_assoc, h2]; ring

theorem div_four_mul_eq_two_mul_add_one_mul {C N δ : ℝ} (hC : 0 ≤ C) (hδ : δ = 1 / (8 * (C + 1))) :
    N / (4 * δ) = 2 * (C + 1) * N := by
  have h1 : 0 < C + 1 := by linarith
  rw [hδ]; field_simp; ring

theorem l2Inner_neg_right [Fact IntegralPropertiesHold] (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f g : 𝒜.LocalFamily W) : M.l2Inner f (fun a x => -g a x) = -M.l2Inner f g := by
  unfold CompatibleMetric.l2Inner
  have := (integralProperties M.frameGeometry).integral_const_mul (-1) (fun a x => ⟪f a x, g a x⟫)
  simp only [neg_one_mul] at this
  simp only [inner_neg_right]; exact this

set_option maxHeartbeats 1000000 in
theorem l2NormSq_cutoffCotangentGaugeAlgebraPart_le [Fact DeformationOperatorGlobalProperties] [Fact LinearizationMapsSections] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P) {z : StabilizedConfiguration 𝒜 r s V p.numWords}
    (hc : M.IsSmoothConfigurationSection z.configuration) {τ : GaugeFactor r s → ℝ} {y : 𝒜.LocalFamily (EquationFibre r s V)} {h : 𝒜.LocalFamily V}
    (hco : z.IsOrthogonalToRange M τ y h) {b κ Cw Cv C : ℝ} (hb : CokernelTestBounds M p z τ b κ Cw Cv C)
    {R CL Cs : ℝ} (hR : 0 ≤ R) (hCs : 0 ≤ Cs) (hn4 : M.integralNormPowFour h ≤ Cs * R ^ 2)
    (hD4 : M.integralNormPowFour (fun a => P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a)) ≤ CL) :
    M.l2NormSq (cutoffCotangentGaugeAlgebraPart M z.configuration.potential y) ≤ 4 * ((C + 1) * M.l2NormSq (fun a x => (y a x).fst) +
      ((symbolNormMulActionNorm P * b) ^ 2 + 1) * M.l2NormSq (fun a x => (y a x).snd) + (C + 1) * M.l2NormSq h +
      starSymbolNormMulActionNorm P ^ 2 * max 1 (CL * Cs) * R) := by
  have hG := integralProperties M.frameGeometry
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hMA := (‹Fact HasSmoothOperations›).out M τ hP
  have cSD := smoothSectionCalculus M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)
  have cP := smoothSectionCalculus M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have cM := smoothSectionCalculus M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have cWp := smoothSectionCalculus M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have cTg := smoothSectionCalculus M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle
  have hYy := (hD.2.2.2.2.2.2.2.1 y).1 hco.1.1
  have hcon := hD.2.2.2.2.2.2.2.2 z.configuration.potential hc.1.isConnection
  have hC := hb.linearizationConstant_nonneg
  set v : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (y a x).fst) with hvdef
  have hv : B.positiveFieldCocycle.IsSmoothSection v := (hD.2.2.2.2.1 v).2 ⟨cP.isSmoothSection_zero, (smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_zero, hYy.1⟩
  have hDv := hcon.2.2.1 v hv
  have hα0s : B.cotangentAdjointCocycle.IsSmoothSection fun a x => (M.localDeformationOperator z.configuration.potential v a x).snd := ((hD.2.2.2.2.2.1 _).1 hDv).2
  set α0 := cutoffCotangentGaugeAlgebraPart M z.configuration.potential y with hα0def
  have hα0S : B.cotangentAdjointCocycle.IsSmoothSection α0 := cTg.isSmoothSection_indicatorTarget hα0s
  have hα0U : ∀ a, ∀ x ∈ 𝒜.chartTarget a, α0 a x = (M.localDeformationOperator z.configuration.potential v a x).snd := fun a x hx => by
    simp only [hα0def, cutoffCotangentGaugeAlgebraPart, FiniteAtlas.indicatorTarget]; exact Set.indicator_of_mem hx _
  set u : 𝒜.LocalFamily (ConfigurationFibre r s V) := fun a x => orthogonalSumMk (α0 a x) (0 : V) with hudef
  have hu : u ∈ B.configCocycle.smoothSections := by
    refine ⟨(hD.2.2.2.2.2.2.1 u).2 ⟨hα0S, cP.isSmoothSection_zero⟩, fun a x hx => ?_⟩
    show orthogonalSumMk (α0 a x) (0 : V) = 0
    rw [show α0 a x = 0 by simp only [hα0def, cutoffCotangentGaugeAlgebraPart, FiniteAtlas.indicatorTarget]; exact Set.indicator_of_notMem hx _]; rfl
  have h0 : (0 : ThickenedTargetSpace 𝒜 V p.numWords).1 ∈ B.negativeActionCocycle.smoothSections := Submodule.zero_mem _
  have hLS := ((Fact.out : LinearizationMapsSections) r s V X P 𝒜 B M hP p z τ hp hx hc).2 u hu 0 h0
  have hY1 := (hD.2.2.2.2.2.2.2.1 _).1 hLS.1
  have key := hco.2.2 u hu 0 h0
  have hdw0 := weightDeriv_eq_zero_of_snd_eq_zero hb.linearizationBounds hu (fun _ _ => rfl)
  have hdUγ := (hLS.2.2.1 z.spinorParameter).1
  have hdUF := (hLS.2.2.1 z.curvatureParameter).1
  have hdFs : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x => (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd :=
    ((hD.2.2.2.2.1 _).1 hdUF).2.2
  have hdγs : B.positiveActionCocycle.IsSmoothSection fun a x => (p.wordCombinationDeriv M z.configuration z.spinorParameter u a x).fst := ((hD.2.2.2.2.1 _).1 hdUγ).1
  have hTs : B.positiveActionCocycle.IsSmoothSection fun a x =>
      ∑ i, P.adjointSymbol i (P.infinitesimalAction (α0 a x i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x)) := by
    refine cP.isSmoothSection_congr (cP.isSmoothSection_sub (cP.isSmoothSection_neg hLS.2.1) hdγs) fun a x _ => ?_
    show _ = -(z.linearizedAdjointEquation M u 0 a x) - (p.wordCombinationDeriv M z.configuration z.spinorParameter u a x).fst
    rw [linearizedAdjointEquation_potential]; abel
  have cβL := (cSD.isSmooth_inner (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hYy.1 hY1.1).1
  have cwG := (cM.isSmooth_inner (negativeActionCocycle_isOrthogonalCocycle hP) hYy.2 hY1.2).1
  have cβdF := (cSD.isSmooth_inner (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hYy.1 hdFs).1
  have chT := (cP.isSmooth_inner (positiveActionCocycle_isOrthogonalCocycle hP) hco.2.1.1 hTs).1
  have chd := (cP.isSmooth_inner (positiveActionCocycle_isOrthogonalCocycle hP) hco.2.1.1 hdγs).1
  have cβDd : 𝒜.IsContinuous fun a x => ⟪(y a x).fst, (codiffSelfDualOperator (M.frame a) (adjointConnection (z.configuration.potential a)) (α0 a) x).snd⟫ :=
    isContinuous_of_forall_eq (isContinuous_add cβL cβdF) fun a x => by
      show _ = ⟪(y a x).fst, (z.linearizedFieldEquations M τ u 0 a x).fst⟫ + ⟪(y a x).fst, (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd⟫
      rw [linearizedFieldEquations_potential_fst M p z τ α0 hdw0, inner_sub_right, ← hudef]; ring
  have e1 : M.l2Inner y (z.linearizedFieldEquations M τ u 0) = M.l2Inner (fun a x => (y a x).fst) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).fst) +
      M.l2Inner (fun a x => (y a x).snd) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).snd) := by
    unfold CompatibleMetric.l2Inner; rw [← hG.integral_add cβL cwG]; congr 1
  have e2 : M.l2Inner (fun a x => (y a x).fst) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).fst) =
      M.l2Inner (fun a x => (y a x).fst) (fun a x => (codiffSelfDualOperator (M.frame a) (adjointConnection (z.configuration.potential a)) (α0 a) x).snd) -
      M.l2Inner (fun a x => (y a x).fst) (fun a x => (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd) :=
    l2Inner_eq_sub_of_eq_sub M cβDd cβdF fun a x => linearizedFieldEquations_potential_fst M p z τ α0 hdw0 a x
  have e3 : M.l2Inner h (z.linearizedAdjointEquation M u 0) = -M.l2Inner h (fun a x =>
      ∑ i, P.adjointSymbol i (P.infinitesimalAction (α0 a x i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x))) -
      M.l2Inner h (fun a x => (p.wordCombinationDeriv M z.configuration z.spinorParameter u a x).fst) := by
    rw [← l2Inner_neg_right M]
    exact l2Inner_eq_sub_of_eq_sub M (isContinuous_of_forall_eq (isContinuous_neg chT) fun a x => inner_neg_right _ _) chd fun a x => linearizedAdjointEquation_potential M p z α0 a x
  have hχ : B.negativeFieldCocycle.IsSmoothSection fun a x => orthogonalSumMk (0 : V) (α0 a x) := (hD.2.2.2.2.2.1 _).2 ⟨cM.isSmoothSection_zero, hα0S⟩
  have hadj := hcon.2.2.2.2 v _ hv hχ
  have eA : M.l2NormSq α0 =
      M.l2Inner (fun a x => (y a x).fst) (fun a x => (codiffSelfDualOperator (M.frame a) (adjointConnection (z.configuration.potential a)) (α0 a) x).snd) := by
    have l : M.l2Inner (M.localDeformationOperator z.configuration.potential v) (fun a x => orthogonalSumMk (0 : V) (α0 a x)) = M.l2NormSq α0 := by
      unfold CompatibleMetric.l2Inner CompatibleMetric.l2NormSq
      refine hG.integral_congr fun a x hx => ?_
      show ⟪M.localDeformationOperator z.configuration.potential v a x, orthogonalSumMk (0 : V) (α0 a x)⟫ = ‖α0 a x‖ ^ 2
      rw [inner_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_right, zero_add, ← hα0U a x hx,
        real_inner_self_eq_norm_sq]
    have rr : M.l2Inner v (M.localDeformationAdjoint z.configuration.potential fun a x => orthogonalSumMk (0 : V) (α0 a x)) =
        M.l2Inner (fun a x => (y a x).fst) (fun a x => (codiffSelfDualOperator (M.frame a) (adjointConnection (z.configuration.potential a)) (α0 a) x).snd) := by
      unfold CompatibleMetric.l2Inner CompatibleMetric.localDeformationAdjoint QuaternionicRepresentation.adjointChiralCodiffOperator; congr 1; funext a x; simp [v]
    rw [← l, hadj, rr]
  have hA0 := l2NormSq_nonneg M α0
  have hn2u : M.l2NormSq u = M.l2NormSq α0 := l2NormSq_congr_norm M fun a x _ => norm_orthogonalSumMk_left (α0 a x)
  have hdU1 : ∀ γ : StandardInnerSpace p.numWords, ‖γ‖ ≤ 1 → M.l2NormSq (p.wordCombinationDeriv M z.configuration γ u) ≤ C * M.l2NormSq α0 := by
    intro γ hγ
    have := hb.linearizationBounds.l2NormSq_paramDeriv_le u hu γ
    rw [hn2u] at this
    have h2 : ‖γ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg γ) hγ
    have h3 : C * ‖γ‖ ^ 2 * M.l2NormSq α0 ≤ C * M.l2NormSq α0 :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC h2) hA0
    linarith
  have ndF : M.l2NormSq (fun a x => (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd) ≤ C * M.l2NormSq α0 :=
    (l2NormSq_mono M (cSD.isSmooth_norm_sq (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hdFs).1 (cWp.isSmooth_norm_sq hD.1 hdUF).1
      fun a x _ => (norm_snd_le_norm_pair _).trans (norm_snd_le_norm_pair _)).trans (hdU1 _ hb.norm_constraintParameter_le_one)
  have ndγ : M.l2NormSq (fun a x => (p.wordCombinationDeriv M z.configuration z.spinorParameter u a x).fst) ≤ C * M.l2NormSq α0 :=
    (l2NormSq_mono M (cP.isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hdγs).1 (cWp.isSmooth_norm_sq hD.1 hdUγ).1
      fun a x _ => norm_fst_le_norm_pair _).trans (hdU1 _ hb.norm_parameter_le_one)
  have cF := (cTg.isSmooth_norm_sq hD.2.2.1 hα0S).1
  have hKgb : 0 ≤ symbolNormMulActionNorm P * b := mul_nonneg symbolNormMulActionNorm_nonneg hb.matterBound_nonneg
  have nG : M.l2NormSq (fun a x => (z.linearizedFieldEquations M τ u 0 a x).snd) ≤ (symbolNormMulActionNorm P * b) ^ 2 * M.l2NormSq α0 := by
    refine l2NormSq_le_sq_mul_of_norm_le_mul M (cM.isSmooth_norm_sq (negativeActionCocycle_isOrthogonalCocycle hP) hY1.2).1 cF hKgb fun a x hx => ?_
    rw [linearizedFieldEquations_potential_snd]
    refine (norm_sum_apply_infinitesimalAction_le P P.symbol (α0 a x) (z.configuration.matterField a x)).trans ?_
    have := hb.norm_matterField_le a x hx
    have h1 : ‖α0 a x‖ * ‖z.configuration.matterField a x‖ ≤ ‖α0 a x‖ * b := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (symbolNormMulActionNorm_nonneg (P := P))
    unfold symbolNormMulActionNorm at h2 ⊢
    linarith
  have hDΦ : B.negativeActionCocycle.IsSmoothSection fun a => P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) := hMA.isSmoothSection_chiralOperator hc.1.isConnection hc.1.isSmoothSection
  have cDΦ := (cM.isSmooth_norm_sq (negativeActionCocycle_isOrthogonalCocycle hP) hDΦ).1
  have cZ := (cP.isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hco.2.1.1).1
  set Xi := M.frameGeometry.integral (fun a x => ‖α0 a x‖ * (‖P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x‖ * ‖h a x‖)) with hXi
  have hX0 : 0 ≤ Xi := hG.integral_nonneg fun _ _ _ => by positivity
  have hHo : Xi ^ 4 ≤ M.l2NormSq α0 ^ 2 * M.integralNormPowFour (fun a => P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a)) * M.integralNormPowFour h :=
    integral_mul_mul_pow_four_le M cF cDΦ cZ
  set KX := max 1 (CL * Cs) with hKXdef
  have hCL : 0 ≤ CL := (integralNormPowFour_nonneg M _).trans hD4
  have hKX : 1 ≤ KX := le_max_left _ _
  have hX2 : Xi ^ 2 ≤ M.l2NormSq α0 * (KX * R) := by
    have h1 : M.integralNormPowFour (fun a => P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a)) * M.integralNormPowFour h ≤ CL * (Cs * R ^ 2) :=
      mul_le_mul hD4 hn4 (integralNormPowFour_nonneg M h) hCL
    have h2 : CL * (Cs * R ^ 2) ≤ (KX * R) ^ 2 := by
      have e1 : CL * Cs ≤ KX := le_max_right _ _
      have e2 : KX ≤ KX ^ 2 := by
        calc KX = KX * 1 := (mul_one _).symm
          _ ≤ KX * KX := mul_le_mul_of_nonneg_left hKX (by linarith)
          _ = KX ^ 2 := (sq KX).symm
      have e3 : CL * Cs * R ^ 2 ≤ KX * R ^ 2 := mul_le_mul_of_nonneg_right e1 (sq_nonneg R)
      have e4 : KX * R ^ 2 ≤ KX ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right e2 (sq_nonneg R)
      calc CL * (Cs * R ^ 2) = CL * Cs * R ^ 2 := by ring
        _ ≤ KX ^ 2 * R ^ 2 := e3.trans e4
        _ = (KX * R) ^ 2 := by ring
    have h3 : (Xi ^ 2) ^ 2 ≤ (M.l2NormSq α0 * (KX * R)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg (M.l2NormSq α0))
      calc (Xi ^ 2) ^ 2 = Xi ^ 4 := by ring
        _ ≤ _ := hHo
        _ = M.l2NormSq α0 ^ 2 * (M.integralNormPowFour (fun a => P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a)) * M.integralNormPowFour h) := by ring
        _ ≤ M.l2NormSq α0 ^ 2 * (KX * R) ^ 2 := this
        _ = _ := by ring
    exact (abs_le_of_sq_le_sq' h3 (by positivity)).2
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |⟪h a x, ∑ i, P.adjointSymbol i (P.infinitesimalAction (α0 a x i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x))⟫| ≤
      starSymbolNormMulActionNorm P * (‖α0 a x‖ * (‖P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x‖ * ‖h a x‖)) := by
    intro a x _
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (norm_sum_apply_infinitesimalAction_le P P.adjointSymbol (α0 a x) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x))
      (norm_nonneg (h a x))
    unfold starSymbolNormMulActionNorm; linarith [show ‖h a x‖ * ((∑ i, ‖P.adjointSymbol i‖) * ‖P.infinitesimalAction‖ * (‖α0 a x‖ * ‖P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x‖)) =
      (∑ i, ‖P.adjointSymbol i‖) * ‖P.infinitesimalAction‖ * (‖α0 a x‖ * (‖P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x‖ * ‖h a x‖)) by ring]
  have hT : |M.l2Inner h (fun a x => ∑ i, P.adjointSymbol i (P.infinitesimalAction (α0 a x i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x)))| ≤
      starSymbolNormMulActionNorm P * Xi := by
    have := abs_integral_le_of_abs_le M chT (isContinuous_mul (isContinuous_const (starSymbolNormMulActionNorm P)) (isContinuous_mul cF (isContinuous_mul cDΦ cZ))) hpt
    rw [hG.integral_const_mul] at this; exact this
  have hT8 : starSymbolNormMulActionNorm P * Xi ≤ 1 / 8 * M.l2NormSq α0 + starSymbolNormMulActionNorm P ^ 2 * (KX * R) / (4 * (1 / 8)) := by
    refine le_mul_add_div_of_sq_le_mul (by have := starSymbolNormMulActionNorm_nonneg (P := P); positivity) hA0 (by norm_num) ?_
    have := mul_le_mul_of_nonneg_left hX2 (sq_nonneg (starSymbolNormMulActionNorm P))
    calc (starSymbolNormMulActionNorm P * Xi) ^ 2 = starSymbolNormMulActionNorm P ^ 2 * Xi ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  set δ1 : ℝ := 1 / (8 * (C + 1)) with hδ1
  set δ2 : ℝ := 1 / (8 * ((symbolNormMulActionNorm P * b) ^ 2 + 1)) with hδ2
  have hδ1p : 0 < δ1 := by rw [hδ1]; positivity
  have hδ2p : 0 < δ2 := by rw [hδ2]; positivity
  have t1 := abs_l2Inner_le M (cSD.isSmooth_norm_sq (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hYy.1).1 (cSD.isSmooth_norm_sq (selfDualCocycle_adjointCocycle_isOrthogonalCocycle hP) hdFs).1 cβdF hδ1p
  have t2 := abs_l2Inner_le M (cM.isSmooth_norm_sq (negativeActionCocycle_isOrthogonalCocycle hP) hYy.2).1 (cM.isSmooth_norm_sq (negativeActionCocycle_isOrthogonalCocycle hP) hY1.2).1 cwG hδ2p
  have t3 := abs_l2Inner_le M cZ (cP.isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hdγs).1 chd hδ1p
  have d1 := mul_le_div_eight_of_le_mul hC hA0 ndF hδ1
  have d2 := mul_le_div_eight_of_le_mul (sq_nonneg (symbolNormMulActionNorm P * b)) hA0 nG hδ2
  have d3 := mul_le_div_eight_of_le_mul hC hA0 ndγ hδ1
  rw [div_four_mul_eq_two_mul_add_one_mul hC hδ1] at t1 t3
  rw [div_four_mul_eq_two_mul_add_one_mul (sq_nonneg (symbolNormMulActionNorm P * b)) hδ2] at t2
  have hid : M.l2NormSq α0 =
      M.l2Inner (fun a x => (y a x).fst) (fun a x => (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd) -
      M.l2Inner (fun a x => (y a x).snd) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).snd) +
      M.l2Inner h (fun a x => ∑ i, P.adjointSymbol i (P.infinitesimalAction (α0 a x i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x))) +
      M.l2Inner h (fun a x => (p.wordCombinationDeriv M z.configuration z.spinorParameter u a x).fst) := by
    rw [e1, e2, e3] at key; linarith
  have a1 := le_abs_self (M.l2Inner (fun a x => (y a x).fst) (fun a x => (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd))
  have a2 := neg_abs_le (M.l2Inner (fun a x => (y a x).snd) (fun a x => (z.linearizedFieldEquations M τ u 0 a x).snd))
  have a3 := le_abs_self (M.l2Inner h (fun a x => ∑ i, P.adjointSymbol i (P.infinitesimalAction (α0 a x i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x))))
  have a4 := le_abs_self (M.l2Inner h (fun a x => (p.wordCombinationDeriv M z.configuration z.spinorParameter u a x).fst))
  have e8 : starSymbolNormMulActionNorm P ^ 2 * (KX * R) / (4 * (1 / 8)) = 2 * (starSymbolNormMulActionNorm P ^ 2 * KX * R) := by ring
  rw [e8] at hT8
  linarith

end CokernelEstimates
end MonopoleEquations
