import MonopoleEquations.ThinTubeGluing.CounterexampleSequenceJetBounds
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

variable {N₀ : RealFourSpace → MatterSpace → EquationSpace} {Z : RealFourSpace → FieldSpace} {h : GaugeAmbientAlgebra 2 2} {R₀ η : ℝ} {J θ θ' ρ : ℕ → ℝ}
  {L : ℕ → DeckLattice} {N : ℕ → RealFourSpace → MatterSpace → EquationSpace} {c w : ℕ → RealFourSpace → FieldSpace}
  {a : ℕ → RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget} {b : ℕ → RealFourSpace → FieldSpace →L[ℝ] DeformationTarget}

theorem ApproxKernelCounterexampleSeq.differentiableAt_field (hC : CoverCoordinateDeckProperties) (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) (n : ℕ) {x : RealFourSpace}
    (hx : x ∈ tube (ρ n)) : DifferentiableAt ℝ (w n) x :=
  ((H.contDiffOn_approxKernel n).differentiableOn (by simp)).differentiableAt
    (((hC.2.2.2.2.2.2.2.2.2.2.1 (ρ n)).1).mem_nhds hx)

theorem ApproxKernelCounterexampleSeq.tendsto_integralJetNormSq_deformationOperator_zero (hC : CoverCoordinateDeckProperties) (hP : NormalizedIntegralProperties) (hO : DeformationOperatorCalculus) (hE : DeformationOperatorDeckEquivariance) (hF : PerturbedInteriorEstimate) (hJC : LocalJetEstimates)
    (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) (binf : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget)
    (hbs : ContDiffOn ℝ ∞ binf univ)
    (hbT : ∀ v x, DifferentiableAt ℝ v x → deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z v x = symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol binf v x)
    {K : Set RealFourSpace} (hK : IsCompact K) :
    Tendsto (fun n => integralJetNormSq K 0 (deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n))) atTop (𝓝 0) := by
  have hbox := hC.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C, R, hC0, hR0, -, hbK⟩ := H.eventually_setIntegral_le_normalizedIntegral hC hP hK
  set B1 := box 1 R with hB1
  set B2 := box 2 (R + 1) with hB2
  have cB1 : IsCompact B1 := (hbox 1 R).1
  have cB2 : IsCompact B2 := (hbox 2 (R + 1)).1
  obtain ⟨C1, R1, hC10, -, -, hb1⟩ := H.eventually_setIntegral_le_normalizedIntegral hC hP cB1
  obtain ⟨C2, R2, hC20, -, -, hb2⟩ := H.eventually_setIntegral_le_normalizedIntegral hC hP cB2
  obtain ⟨M, hM, hMcmp⟩ := exists_setIntegral_comparable_weighted_of_isCompact hC cB1
  have hNest : CompactNesting B1 B2 (tube (R + 2)) := (hbox 1 R).2.2 2 (R + 1) (R + 2) (by norm_num) (by linarith)
    (by linarith)
  obtain ⟨θF, hθF, CF, hCF, hFE⟩ := hF FieldSpace DeformationTarget B1 B2 (tube (R + 2)) 0 branchedCoverMetric.orthonormalFrame deformationSymbol binf hNest (orthonormalFrame_isSmoothOn_tube hC _)
    (hbs.mono (subset_univ _)) hO.1
  set β : ℕ → ℝ := fun n => C * (M * (2 * (C1 * θ n) + 2 * (2 * θ' n * (CF * (C2 * θ n + C2)))))
  have hβ : Tendsto β atTop (𝓝 0) := by
    have := ((((H.tendsto_errorBound_zero.const_mul C1).const_mul 2).add
      (((H.tendsto_perturbationBound_zero.const_mul 2).mul (((H.tendsto_errorBound_zero.const_mul C2).add_const C2).const_mul CF)).const_mul 2)).const_mul
      M).const_mul C
    simpa using this
  have hTn : ∀ n, ContinuousOn (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) (tube (ρ n)) :=
    fun n => (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).1.norm.pow 2
  have hTi : ∀ n, ContinuousOn (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x‖ ^ 2) (tube (ρ n)) :=
    fun n => (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.1.norm.pow 2
  refine squeeze_zero' (Eventually.of_forall fun n => by rw [integralJetNormSq_zero]; exact setIntegral_nonneg hK.measurableSet fun x _ => by positivity) ?_ hβ
  have hθ'ev : ∀ᶠ n in atTop, θ' n < min θF 1 := H.tendsto_perturbationBound_zero.eventually (gt_mem_nhds (lt_min hθF one_pos))
  have hmev : ∀ᶠ n in atTop, (L n).mesh < 1 / 10 :=
    (H.tendsto_mesh_zero hC).eventually (gt_mem_nhds (by norm_num))
  have hJev : ∀ᶠ n in atTop, R + 2 ≤ J n := H.tendsto_integrationRadius_atTop.eventually_ge_atTop _
  filter_upwards [hbK (fun n x => ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x‖ ^ 2) hTi (fun n x _ => by positivity)
      (fun n => (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.2.2.2),
    hb1 (fun n x => ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) hTn (fun n x _ => by positivity)
      (fun n => (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.2.2.1),
    hb2 (fun n x => ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) hTn (fun n x _ => by positivity)
      (fun n => (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.2.2.1),
    hb2 (fun n x => ‖w n x‖ ^ 2) (fun n => (H.continuousOn_field n).norm.pow 2) (fun n x _ => by positivity)
      (fun n => (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.2.1),
    hθ'ev, hmev, hJev] with n hK1 hB1n hB2n hB2w hθ' hm hJ
  have hρ : R + 2 < ρ n := lt_of_le_of_lt hJ (H.radius_lt_tubeRadius n)
  have sB2 : B2 ⊆ tube (ρ n) := fun x hx => lt_of_le_of_lt hx.2.2 (by linarith)
  have sB1 : B1 ⊆ B2 := fun x hx =>
    ⟨hx.1.trans (by norm_num), hx.2.1.trans (by norm_num), hx.2.2.trans (by linarith)⟩
  have sB1T := sB1.trans sB2
  have sB24 : B2 ⊆ box 4 (J n) := fun x hx =>
    ⟨hx.1.trans (by norm_num), hx.2.1.trans (by norm_num), hx.2.2.trans (by linarith)⟩
  have sUT : tube (R + 2) ⊆ tube (ρ n) := fun x hx => lt_trans hx hρ
  have hrel : ∀ x ∈ tube (ρ n), deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x =
      deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x + firstOrderOp (a n) (b n) (w n) x := fun x hx => by
    rw [H.operator_eq_limit_sub_perturbation n x hx (H.differentiableAt_field hC n hx)]; abel
  have hDi := (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.2.2.2
  have hP7 := ((hP (L n) (ρ n) _ (hTi n) (fun x _ => by positivity) 0 R (by linarith)).2.2.2.2.2.2.1
    hDi hm.le 1 le_rfl (by norm_num)).1
  rw [annularBox_zero_eq_box hC] at hP7
  have s3 := (hMcmp _ ((hTi n).mono sB1T) (fun x _ => by positivity)).2
  have cTi := (hTi n).mono sB1T
  have cTn := (hTn n).mono sB1T
  have cD : ContinuousOn (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x - deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) B1 :=
    (((H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.1.sub (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).1).norm.pow 2).mono sB1T
  have i2 : IntegrableOn (fun x => 2 * ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2 +
      2 * ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x - deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) B1 := by
    exact ((cTn.integrableOn_compact cB1).const_mul 2).add ((cD.integrableOn_compact cB1).const_mul 2)
  have s4 : (∫ x in B1, ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x‖ ^ 2) ≤
      2 * (∫ x in B1, ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) +
      2 * ∫ x in B1, ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x - deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((cTn.integrableOn_compact cB1).const_mul 2) ((cD.integrableOn_compact cB1).const_mul 2)]
    refine setIntegral_mono_on (cTi.integrableOn_compact cB1) i2 cB1.measurableSet fun x _ => ?_
    have := norm_add_sq_le (deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x) (deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x - deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x)
    rwa [add_sub_cancel] at this
  have s5 : (∫ x in B1, ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) ≤ C1 * θ n :=
    hB1n.1.trans (mul_le_mul_of_nonneg_left (hB1n.2.trans (H.normalizedIntegral_operator_sq_le_errorBound n)) hC10)
  have hj1 : ContinuousOn (jetNormSq 1 (w n)) (tube (ρ n)) :=
    ((hJC FieldSpace FieldSpace FieldSpace B1 (tube (ρ n)) 1 cB1 (hC.2.2.2.2.2.2.2.2.2.2.1 (ρ n)).1 sB1T).2.2.2.2
      (w n) (w n) (H.contDiffOn_approxKernel n) (H.contDiffOn_approxKernel n)).1
  have hint_le : (∫ x in B1, ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x - deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x‖ ^ 2) ≤
      2 * θ' n * integralJetNormSq B1 1 (w n) := by
    rw [integralJetNormSq, ← integral_const_mul]
    refine setIntegral_mono_on (cD.integrableOn_compact cB1)
      (((hj1.mono sB1T).integrableOn_compact cB1).const_mul _) cB1.measurableSet fun x hx => ?_
    rw [hrel x (sB1T hx), add_sub_cancel_left]
    have hab := H.coeff_jet_le_perturbationBound n x (sB24 (sB1 hx))
    exact norm_firstOrderOp_sq_le _ _ _ _ _ hab.1 hab.2
  have s7 := hFE (a n) (b n) ((H.contDiffOn_firstOrderCoeff n).mono sUT) ((H.contDiffOn_zeroOrderCoeff n).mono sUT)
    (fun x hx => ⟨((H.coeff_jet_le_perturbationBound n x (sB24 hx)).1).trans (hθ'.le.trans (min_le_left _ _)),
      ((H.coeff_jet_le_perturbationBound n x (sB24 hx)).2).trans (hθ'.le.trans (min_le_right _ _))⟩) (w n) ((H.contDiffOn_approxKernel n).mono sUT)
  have s8 : integralJetNormSq B2 0 (fun x => symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol binf (w n) x - firstOrderOp (a n) (b n) (w n) x) =
      integralJetNormSq B2 0 (deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n)) :=
    integralJetNormSq_zero_congr_norm cB2.measurableSet _ _ fun x hx => by
      rw [← hbT (w n) x (H.differentiableAt_field hC n (sB2 hx)), H.operator_eq_limit_sub_perturbation n x (sB2 hx) (H.differentiableAt_field hC n (sB2 hx))]
  have s9 : integralJetNormSq B2 0 (deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n)) ≤ C2 * θ n := by
    rw [integralJetNormSq_zero]; exact hB2n.1.trans (mul_le_mul_of_nonneg_left (hB2n.2.trans (H.normalizedIntegral_operator_sq_le_errorBound n)) hC20)
  have s10 : integralJetNormSq B2 0 (w n) ≤ C2 := by
    rw [integralJetNormSq_zero]
    exact hB2w.1.trans ((mul_le_mul_of_nonneg_left (hB2w.2.trans (H.normalizedIntegral_sq_le_one n)) hC20).trans (mul_one _).le)
  rw [s8] at s7
  have e1 : integralJetNormSq K 0 (deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n)) ≤ C * (M * ∫ x in B1, ‖deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z (w n) x‖ ^ 2) := by
    rw [integralJetNormSq_zero]; exact hK1.1.trans (mul_le_mul_of_nonneg_left (hP7.trans s3) hC0)
  have hfn : integralJetNormSq B1 1 (w n) ≤ CF * (C2 * θ n + C2) :=
    s7.trans (mul_le_mul_of_nonneg_left (add_le_add s9 s10) hCF)
  have hθ'0 := H.perturbationBound_nonneg n
  refine e1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM.le) hC0)
  have := hint_le.trans (mul_le_mul_of_nonneg_left hfn (by positivity))
  linarith

end PeriodicTubeKernelCompactness
end MonopoleEquations
