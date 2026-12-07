import MonopoleEquations.LinearizationLimits.BlockProjectionIntegralEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationIntegralEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem integral_eq_of_frame_eq (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  simp only [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure, h]

theorem exists_l2NormSq_wordCombinationDeriv_le [Fact WordValueDerivUniformL2Bound] [Fact WordValueDerivIsOrderZero] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold]
    (M : ℝ → CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) {p : ThickeningChoice 𝒜 r s V} {b κ : ℝ}
    (hp : p.IsAdmissible B) (hBig : IsLargeShift M b p.shift) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) c, (B'.metric M t).IsSmoothConfigurationSection c → 𝒜.IsNormBoundedBy c.matterField b →
      𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b → (M t).l2NormSq ((M t).localCurvature c.potential) ≤ κ → ∀ u ∈ B'.1.configCocycle.smoothSections, ∀ γ,
      (M t).l2NormSq (p.wordCombinationDeriv (B'.metric M t) c γ u) ≤ C * ‖γ‖ ^ 2 * (M t).l2NormSq u := by
  have H : ∀ i, ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) c, (B'.metric M t).IsSmoothConfigurationSection c →
      𝒜.IsNormBoundedBy c.matterField b → 𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b → (M t).l2NormSq ((M t).localCurvature c.potential) ≤ κ → ∀ u ∈ B'.1.configCocycle.smoothSections,
      (M t).l2NormSq ((B'.metric M t).wordValueDeriv p.shift c u (p.word i)) ≤ C * (M t).l2NormSq u :=
    fun i => (Fact.out (p := WordValueDerivUniformL2Bound)) r s V X P 𝒜 B M hP hM b p.shift κ hBig (p.word i) (hp.2.1 i)
  choose C hC using H
  have hS : 0 ≤ ∑ i, max (C i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
  refine ⟨(p.numWords : ℝ) * ∑ i, max (C i) 0, by positivity, fun t ht B' c hc h1 h2 h3 u hu γ => ?_⟩
  have hsm : ∀ i, B'.1.positiveFieldCocycle.IsSmoothSection ((B'.metric M t).wordValueDeriv p.shift c u (p.word i)) := fun i => by
    obtain ⟨K, Ks, hK, -⟩ := (Fact.out (p := WordValueDerivIsOrderZero)) r s V X P 𝒜 B'.1 (B'.metric M t) hP p.shift c hp.1 hc
      (p.word i) (operatorWord_isAdmissible_of_hasSameSpinTransitions B'.2.1 _ (hp.2.1 i))
    have := (K ⟨u, hu⟩).2.1
    rwa [hK] at this
  have DG := (Fact.out (p := DeformationOperatorGlobalProperties)) r s V X P 𝒜 B'.1 (B'.metric M t) hP
  have CA := (Fact.out (p := HasSmoothSectionCalculus)) (M t).frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle
  have hG := integralPropertiesHold_of_fact (M t).frameGeometry
  have hsum := isSmoothSection_sum_smul hsm (fun i => γ i)
  have hcf : ∀ i ∈ (Finset.univ : Finset (Fin p.numWords)),
      𝒜.IsContinuous fun a x => ‖(B'.metric M t).wordValueDeriv p.shift c u (p.word i) a x‖ ^ 2 :=
    fun i _ => (CA.isSmooth_norm_sq DG.1 (hsm i)).2.1
  have e1 : (M t).l2NormSq (p.wordCombinationDeriv (B'.metric M t) c γ u) ≤ (M t).frameGeometry.integral fun a x =>
      ‖γ‖ ^ 2 * ((p.numWords : ℝ) * ∑ i, ‖(B'.metric M t).wordValueDeriv p.shift c u (p.word i) a x‖ ^ 2) :=
    hG.integral_mono (CA.isSmooth_norm_sq DG.1 hsum).2.1
      (isContinuous_mul (isContinuous_const _) (isContinuous_mul (isContinuous_const _) (isContinuous_sum _ hcf)))
      fun a x _ => norm_sum_smul_sq_le γ _
  have e2 : ((M t).frameGeometry.integral fun a x =>
      ‖γ‖ ^ 2 * ((p.numWords : ℝ) * ∑ i, ‖(B'.metric M t).wordValueDeriv p.shift c u (p.word i) a x‖ ^ 2)) =
      ‖γ‖ ^ 2 * ((p.numWords : ℝ) * ∑ i, (M t).l2NormSq ((B'.metric M t).wordValueDeriv p.shift c u (p.word i))) := by
    rw [hG.integral_const_mul (‖γ‖ ^ 2)
      (fun a x => (p.numWords : ℝ) * ∑ i, ‖(B'.metric M t).wordValueDeriv p.shift c u (p.word i) a x‖ ^ 2)]
    rw [hG.integral_const_mul (p.numWords : ℝ)
      (fun a x => ∑ i, ‖(B'.metric M t).wordValueDeriv p.shift c u (p.word i) a x‖ ^ 2)]
    rw [hG.integral_finset_sum _ hcf]
    rfl
  have hn2 : 0 ≤ (M t).l2NormSq u := integral_sq_norm_nonneg (M t).frameGeometry u
  have e3 : ∑ i, (M t).l2NormSq ((B'.metric M t).wordValueDeriv p.shift c u (p.word i)) ≤ (∑ i, max (C i) 0) * (M t).l2NormSq u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hC i t ht B' c hc h1 h2 h3 u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn2)
  calc (M t).l2NormSq (p.wordCombinationDeriv (B'.metric M t) c γ u)
      ≤ ‖γ‖ ^ 2 * ((p.numWords : ℝ) * ∑ i, (M t).l2NormSq ((B'.metric M t).wordValueDeriv p.shift c u (p.word i))) := e2 ▸ e1
    _ ≤ ‖γ‖ ^ 2 * ((p.numWords : ℝ) * ((∑ i, max (C i) 0) * (M t).l2NormSq u)) := by gcongr
    _ = (p.numWords : ℝ) * (∑ i, max (C i) 0) * ‖γ‖ ^ 2 * (M t).l2NormSq u := by ring

end WordCombinationIntegralEstimates

open WordCombinationIntegralEstimates in
theorem linearizedL2Estimate [Fact WordValuesUniformlyBounded] [Fact WordValueDerivUniformL2Bound] [Fact WordValueDerivIsOrderZero] [Fact L4CovariantDerivBound] [Fact CurvatureVolumeBounded]
    [Fact BlockWeightedExtensionIdentities] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasAssociatedBundleCocycles] : ZeroOrderTermsL2Bound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM p b κ hp hx hBig
  obtain ⟨C1, hC1, hU⟩ := exists_isNormBoundedBy_wordCombination M hP hM hp hBig
  obtain ⟨Cg, hCg, hV⟩ := exists_integral_one_le M hP hM
  obtain ⟨C4, hC4⟩ := exists_l4Norm_chiralOperator_le (κ := κ) M hP hM hp hBig
  obtain ⟨C5, hC5, hdU⟩ := exists_l2NormSq_wordCombinationDeriv_le (κ := κ) M hP hM hp hBig
  obtain ⟨K, hK, hKb⟩ := exists_norm_weight_and_fderiv_blockWeight_le hx (b ^ 2 * Cg)
  have hR : 0 ≤ b ^ 2 * Cg := by positivity
  have hSπ : 0 ≤ ∑ β, ‖p.extension.blockProjection β‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C := max (max (max C1 C4) (max (b ^ 2 * Cg) K))
    (max (max C5 (4 * (b ^ 2 * Cg))) ((K * ∑ β, ‖p.extension.blockProjection β‖) ^ 2 * (4 * (b ^ 2 * Cg)))) with hCdef
  have l1 : C1 ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have l4 : C4 ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have lR : b ^ 2 * Cg ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have lK : K ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have l5 : C5 ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have lD : 4 * (b ^ 2 * Cg) ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have lW : (K * ∑ β, ‖p.extension.blockProjection β‖) ^ 2 * (4 * (b ^ 2 * Cg)) ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, fun B' z τ hL => ?_⟩
  have hc := hL.isConfiguration
  have hvol : (B'.metric M z.time).frameGeometry.integral (fun _ _ => 1) ≤ Cg := by
    rw [integral_eq_of_frame_eq (B'.metric M z.time).frameGeometry (M z.time).frameGeometry rfl]; exact hV z.time hL.time_mem_Icc
  have hnrm : ‖p.extension.blockSqNorms (B'.metric M z.time) z.configuration‖ ≤ b ^ 2 * Cg :=
    (norm_blockSqNorms_le hP hx B'.1 (B'.metric M z.time) hc.1.isSmoothSection hL.isNormBoundedBy_and_curvature_le.1).trans
      (mul_le_mul_of_nonneg_left hvol (sq_nonneg b))
  have hdn : ∀ u ∈ B'.1.configCocycle.smoothSections, ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ ^ 2 ≤
      4 * (b ^ 2 * Cg) * (M z.time).l2NormSq fun a x => (u a x).snd := fun u hu => by
    have DG := (Fact.out (p := DeformationOperatorGlobalProperties)) r s V X P 𝒜 B'.1 (B'.metric M z.time) hP
    have hu2 := ((DG.2.2.2.2.2.2.1 u).1 hu.1).2
    have h := sq_norm_blockSqNormsDeriv_le hP hx B'.1 (B'.metric M z.time) hc.1.isSmoothSection hL.isNormBoundedBy_and_curvature_le.1 hu2
    have hn : 0 ≤ (M z.time).l2NormSq fun a x => (u a x).snd := integral_sq_norm_nonneg (M z.time).frameGeometry _
    refine h.trans ?_
    have e : (B'.metric M z.time).l2NormSq (fun a x => (u a x).snd) = (M z.time).l2NormSq (fun a x => (u a x).snd) :=
      integral_eq_of_frame_eq (B'.metric M z.time).frameGeometry (M z.time).frameGeometry rfl _
    rw [e]
    gcongr
  refine ⟨fun γ a x hx' => (hU z.time hL.time_mem_Icc B' z.configuration hc hL.isNormBoundedBy_and_curvature_le.1 hL.isNormBoundedBy_and_curvature_le.2.1 γ a x hx').trans
      (mul_le_mul_of_nonneg_right l1 (norm_nonneg _)),
    (hC4 B' z τ hL).trans l4, hnrm.trans lR, ((hKb _ hnrm).1).trans lK, fun u hu => ⟨fun γ => ?_, ?_, ?_⟩⟩
  · have hn : 0 ≤ (M z.time).l2NormSq u := integral_sq_norm_nonneg (M z.time).frameGeometry u
    refine (hdU z.time hL.time_mem_Icc B' z.configuration hc hL.isNormBoundedBy_and_curvature_le.1 hL.isNormBoundedBy_and_curvature_le.2.1 hL.isNormBoundedBy_and_curvature_le.2.2 u hu γ).trans ?_
    gcongr
  · have hn : 0 ≤ (M z.time).l2NormSq fun a x => (u a x).snd := integral_sq_norm_nonneg (M z.time).frameGeometry _
    exact (hdn u hu).trans (mul_le_mul_of_nonneg_right lD hn)
  · have hn : 0 ≤ (M z.time).l2NormSq fun a x => (u a x).snd := integral_sq_norm_nonneg (M z.time).frameGeometry _
    have h1 := norm_weightDeriv_le p.extension (B'.metric M z.time) z.configuration u
    have h2 : ‖p.extension.weightDeriv (B'.metric M z.time) z.configuration u‖ ≤ K * (∑ β, ‖p.extension.blockProjection β‖) * ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ := by
      refine h1.trans ?_
      have := (hKb _ hnrm).2
      calc ‖fderiv ℝ p.extension.blockWeight (p.extension.blockSqNorms (B'.metric M z.time) z.configuration)‖ * ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ *
            ∑ β, ‖p.extension.blockProjection β‖ ≤ K * ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ * ∑ β, ‖p.extension.blockProjection β‖ := by gcongr
        _ = K * (∑ β, ‖p.extension.blockProjection β‖) * ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ := by ring
    have h3 : ‖p.extension.weightDeriv (B'.metric M z.time) z.configuration u‖ ^ 2 ≤
        (K * ∑ β, ‖p.extension.blockProjection β‖) ^ 2 * ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ ^ 2 := by
      calc _ ≤ (K * (∑ β, ‖p.extension.blockProjection β‖) * ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = _ := by ring
    calc _ ≤ (K * ∑ β, ‖p.extension.blockProjection β‖) ^ 2 * ‖p.extension.blockSqNormsDeriv (B'.metric M z.time) z.configuration u‖ ^ 2 := h3
      _ ≤ (K * ∑ β, ‖p.extension.blockProjection β‖) ^ 2 * (4 * (b ^ 2 * Cg) * (M z.time).l2NormSq fun a x => (u a x).snd) :=
          mul_le_mul_of_nonneg_left (hdn u hu) (sq_nonneg _)
      _ = (K * ∑ β, ‖p.extension.blockProjection β‖) ^ 2 * (4 * (b ^ 2 * Cg)) * (M z.time).l2NormSq fun a x => (u a x).snd := by ring
      _ ≤ C * (M z.time).l2NormSq fun a x => (u a x).snd := mul_le_mul_of_nonneg_right lW hn

instance instFactLinearizationEstimates
    [Fact WordValuesUniformlyBounded] [Fact WordValueDerivUniformL2Bound] [Fact WordValueDerivIsOrderZero] [Fact L4CovariantDerivBound] [Fact CurvatureVolumeBounded] [Fact BlockWeightedExtensionIdentities]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasAssociatedBundleCocycles] : Fact ZeroOrderTermsL2Bound := ⟨linearizedL2Estimate⟩

end MonopoleEquations
