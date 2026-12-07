import MonopoleEquations.APrioriEstimates.CovariantDerivativeBootstrap
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledRegularity

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

theorem continuousOn_jetNormSq_zero {D : LocalConfiguration r s V} (h : D.IsSmooth) : ContinuousOn (D.jetNormSq P 0) D.domain := by
  have : D.jetNormSq P 0 = fun y => ‖fieldStrength D.frame D.potential y‖ ^ 2 + ∑ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor y‖ ^ 2 :=
    funext (jetNormSq_zero P D)
  rw [this]
  exact ((contDiffOn_fieldStrength h.frame_isSmoothOn h.potential_contDiffOn).continuousOn.norm.pow 2).add (continuousOn_finsetSum _ fun i _ =>
    (contDiffOn_covariantDerivAlong_of_frame h.frame_isSmoothOn (contDiffOn_gaugeConnection P h.potential_contDiffOn) h.spinor_contDiffOn i).continuousOn.norm.pow 2)

theorem continuousOn_antiSelfDualFieldStrength_sq {D : LocalConfiguration r s V} (h : D.IsSmooth) : ContinuousOn (fun y => ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2) D.domain :=
  ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (contDiffOn_fieldStrength h.frame_isSmoothOn h.potential_contDiffOn).continuousOn).norm.pow 2

theorem jetNormSq_zero_nonneg (D : LocalConfiguration r s V) (y : RealFourSpace) : 0 ≤ D.jetNormSq P 0 y := by
  rw [jetNormSq_zero]; positivity

theorem jetNormSq_zero_le_of_small (hFA : TwoFormDecomposition) (hcomm : CovariantDerivCommutatorIdentities) (hP : P.IsQuaternionicUnitary) {D : LocalConfiguration r s V} (h : D.IsSmooth) {y : RealFourSpace}
    (hy : y ∈ D.domain) {C δ : ℝ} (hδC : 2 * δ * C ≤ 1)
    (hL : ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor y‖ ≤ C * (1 + D.jetNormSq P 0 y)) (hΦ : ‖D.spinor y‖ ≤ δ)
    (hF : ‖selfDualFieldStrength D.frame D.potential y‖ ≤ δ) :
    D.jetNormSq P 0 y ≤ frameSumSecondDeriv D.frame (fun z => ‖D.spinor z‖ ^ 2) y + (2 * δ * C + 2 * δ ^ 2) +
      2 * ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 := by
  have hm : (P.gaugeConnection D.potential).IsMetricOn D.domain :=
    ⟨contDiffOn_gaugeConnection P h.potential_contDiffOn, fun x _ i v w => hP.inner_infinitesimalAction_eq_neg _ v w⟩
  have h1 := ((hcomm V D.frame D.domain _ D.spinor h.frame_isSmoothOn hm.contDiffOn h.spinor_contDiffOn).2.2 hm y hy).2
  have h2 := (hFA.eq_selfDual_add_antiSelfDual_of_skew (fieldStrength D.frame D.potential y) (fieldStrength_swap D.frame D.potential y)).2.1
  have h3 := jetNormSq_zero P D y
  have h4 := abs_real_inner_le_norm (D.spinor y) (sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor y)
  have hj := jetNormSq_zero_nonneg P D y
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hΦ
  have h5 : ‖D.spinor y‖ * ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor y‖ ≤ δ * (C * (1 + D.jetNormSq P 0 y)) :=
    mul_le_mul hΦ hL (norm_nonneg _) hδ
  have h6 : ‖selfDualFieldStrength D.frame D.potential y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF 2
  have h7 := neg_abs_le ⟪D.spinor y, sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor y⟫
  have h8 : 2 * δ * C * D.jetNormSq P 0 y ≤ D.jetNormSq P 0 y := mul_le_of_le_one_left hj hδC
  change _ = ‖selfDualFieldStrength D.frame D.potential y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 at h2
  rw [h1]
  nlinarith

theorem exists_energy_le_of_small (hN : EquivariantCovariantJetChainRule) (hUB : UniformContDiffBoundClosure) (hW : BasicFieldWeights) (hFA : TwoFormDecomposition) (hcomm : CovariantDerivCommutatorIdentities)
    (hIL : IntegralCutoffFrameSecondDerivBound) (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (D : LocalConfiguration r s V) NF ND, D.domain = ball 0 1 → D.IsPerturbedSolution P τ NF ND 3 K →
    (∀ y ∈ D.domain, ‖D.spinor y‖ ≤ δ ∧ ‖selfDualFieldStrength D.frame D.potential y‖ ≤ δ) →
    (∫ y in closedBall (0 : RealFourSpace) (3 / 4), ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2) ≤ δ →
    IntegrableOn (D.jetNormSq P 0) (ball 0 (1 / 2)) ∧ D.energy P (ball 0 (1 / 2)) ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sumCovariantDerivSq_le P hN hUB hW hP τ K
  obtain ⟨Ci, hCi0, hCi⟩ := hIL K
  let χ : ContDiffBump (0 : RealFourSpace) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y, (|χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖) := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun y => by positivity
  set Q := closedBall (0 : RealFourSpace) (3 / 4) with hQ
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hQm : MeasurableSet Q := measurableSet_closedBall
  obtain ⟨v, hv⟩ : ∃ v, v = (volume : Measure RealFourSpace).real Q := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; exact measureReal_nonneg
  obtain ⟨L, hL⟩ : ∃ L, L = Ci * I + (2 * C + 2) * v + 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨δ, hδ0, hδ1, hδC, hδL⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 * δ * C ≤ 1 ∧ δ * L ≤ ε := by
    refine ⟨min (min 1 (1 / (2 * C + 1))) (ε / L), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · have h1 : min (min 1 (1 / (2 * C + 1))) (ε / L) ≤ 1 / (2 * C + 1) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have h0 : 0 < min (min 1 (1 / (2 * C + 1))) (ε / L) := by positivity
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    · exact (le_div_iff₀ hL0).1 (min_le_right _ _)
  refine ⟨δ, hδ0, hδ1, fun D NF ND hU hs hb hM => ?_⟩
  have hQU : Q ⊆ D.domain := hU ▸ closedBall_subset_ball (by norm_num)
  have hBQ : ball (0 : RealFourSpace) (1 / 2) ⊆ Q := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))
  have hok := hs.isSmooth
  have hjQ : IntegrableOn (D.jetNormSq P 0) Q := ((continuousOn_jetNormSq_zero P hok).mono hQU).integrableOn_compact hQc
  refine ⟨hjQ.mono_set hBQ, ?_⟩
  have hw : ContDiffOn ℝ ∞ (fun z => ‖D.spinor z‖ ^ 2) D.domain := hok.spinor_contDiffOn.norm_sq ℝ
  set h := frameSumSecondDeriv D.frame (fun z => ‖D.spinor z‖ ^ 2) with hh
  have hhc : ContinuousOn h D.domain :=
    continuousOn_finsetSum _ fun i _ => (hok.frame_isSmoothOn.contDiffOn_directionalDeriv (hok.frame_isSmoothOn.contDiffOn_directionalDeriv hw i) i).continuousOn
  have hχc : Continuous χ := χ.continuous
  have hts : tsupport χ = Q := χ.tsupport_eq
  have hlap := hCi D.frame D.domain _ χ (δ ^ 2) hok.frame_isSmoothOn
    (fun y hy => ⟨(hs.frameBoundedOn y hy).1, fun j hj => (hs.frameBoundedOn y hy).2 j (by omega)⟩) hw χ.contDiff
    χ.hasCompactSupport (hts ▸ hQU) (fun y hy => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hb y hy).1 2)
  rw [← hI, ← hh] at hlap
  have e1 : (∫ y in Q, χ y * h y) = ∫ y, χ y * h y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (f := χ) (hts ▸ hy), zero_mul]
  have i1 : IntegrableOn (fun y => χ y * D.jetNormSq P 0 y) Q :=
    (hχc.continuousOn.mul ((continuousOn_jetNormSq_zero P hok).mono hQU)).integrableOn_compact hQc
  have i2 : IntegrableOn (fun y => χ y * h y) Q :=
    (hχc.continuousOn.mul (hhc.mono hQU)).integrableOn_compact hQc
  have i3 : IntegrableOn (fun _ : RealFourSpace => 2 * δ * C + 2 * δ ^ 2) Q :=
    continuousOn_const.integrableOn_compact hQc
  have i4 : IntegrableOn (fun y => 2 * ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2) Q :=
    (continuousOn_const.mul ((continuousOn_antiSelfDualFieldStrength_sq hok).mono hQU)).integrableOn_compact hQc
  have s1 : D.energy P (ball 0 (1 / 2)) = ∫ y in ball (0 : RealFourSpace) (1 / 2), χ y * D.jetNormSq P 0 y :=
    setIntegral_congr_fun measurableSet_ball fun y hy => by
      simp only [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have s2 : (∫ y in ball (0 : RealFourSpace) (1 / 2), χ y * D.jetNormSq P 0 y) ≤ ∫ y in Q, χ y * D.jetNormSq P 0 y :=
    setIntegral_mono_set i1 (ae_of_all _ fun y => mul_nonneg χ.nonneg (jetNormSq_zero_nonneg P D y))
      hBQ.eventuallyLE
  have s3 : (∫ y in Q, χ y * D.jetNormSq P 0 y) ≤
      ∫ y in Q, (χ y * h y + (2 * δ * C + 2 * δ ^ 2) + 2 * ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2) := by
    refine setIntegral_mono_on i1 ((i2.add i3).add i4) hQm fun y hy => ?_
    have p := jetNormSq_zero_le_of_small P hFA hcomm hP hok (hQU hy) hδC (hC D NF ND hs y (hQU hy))
      (hb y (hQU hy)).1 (hb y (hQU hy)).2
    rw [← hh] at p
    have q0 : 0 ≤ χ y := χ.nonneg
    have q1 : χ y ≤ 1 := χ.le_one
    have q2 : 0 ≤ (2 * δ * C + 2 * δ ^ 2) + 2 * ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left p q0, mul_le_of_le_one_left q2 q1]
  have i5 : IntegrableOn (fun y => χ y * h y + (2 * δ * C + 2 * δ ^ 2)) Q := i2.add i3
  rw [integral_add i5 i4, integral_add i2 i3, e1, integral_const_mul, setIntegral_const,
    ← hv, smul_eq_mul] at s3
  have t1 := (le_abs_self _).trans hlap
  have t2 : δ ^ 2 ≤ δ := by nlinarith
  have t3 : Ci * δ ^ 2 * I ≤ Ci * δ * I := by gcongr
  have hvδ : v * (2 * δ * C + 2 * δ ^ 2) ≤ v * (2 * δ * C + 2 * δ) := by gcongr
  rw [hL] at hδL
  rw [s1]
  nlinarith

end RescaledRegularity
end MonopoleEquations
