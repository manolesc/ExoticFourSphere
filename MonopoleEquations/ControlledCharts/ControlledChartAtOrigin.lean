import MonopoleEquations.ControlledCharts.GluedMetricOperatorDifferentiability
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedMetricOperatorSmoothness
open MonopoleEquations.BubbleGluing

theorem complexPairToRealFourSpace_zero : complexPairToRealFourSpace (0 : ComplexTwoSpace) = 0 := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace]

section
variable [Fact HolomorphicMapCalculus] [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus]
variable {c : ConstantChoice} {L : ℝ} {u : ComplexTwoSpace} {Φ : ComplexTwoSpace → ComplexTwoSpace} {C ε : ℝ}

theorem controlledChart_realMap_apply_zero (h : IsControlledHolomorphicChart c L u Φ C ε) : realMapOfComplexPairMap Φ 0 = complexPairToRealFourSpace u := by
  simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_zero, h.map_zero]

theorem controlledChart_realMap_contDiffAt_zero (h : IsControlledHolomorphicChart c L u Φ C ε) : ContDiffAt ℝ ∞ (realMapOfComplexPairMap Φ) 0 :=
  ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt (h.analyticAt_complexDerivDet_ne_zero 0 (mem_ball_self one_pos)).1).1.self_of_nhds

theorem controlledChart_eventually_fderiv_isInvertible (h : IsControlledHolomorphicChart c L u Φ C ε) : ∀ᶠ y in 𝓝 (0 : RealFourSpace), (fderiv ℝ (realMapOfComplexPairMap Φ) y).IsInvertible := by
  filter_upwards [ball_mem_nhds (0 : RealFourSpace) one_pos] with y hy
  obtain ⟨ha, hj, -⟩ := h.analyticAt_complexDerivDet_ne_zero y hy
  have hd := ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt ha).2.2.2.1
  apply isInvertible_of_det_ne_zero
  rw [hd]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)

theorem contDiffAt_glued_and_volume_le_of_controlledChart (h : IsControlledHolomorphicChart c L u Φ C ε) (hC : 1 ≤ C) (hε : 0 ≤ ε) (hεC : ε ≤ 1 / (2 * C)) :
    ContDiffAt ℝ ∞ (c.gluedStructureMap L) (complexPairToRealFourSpace u) ∧ ContDiffAt ℝ ∞ (c.gluedMetricOperator L) (complexPairToRealFourSpace u) ∧
    ContDiffAt ℝ ∞ (c.gluedLogVolume L) (complexPairToRealFourSpace u) ∧ (c.gluedStructureMap L (complexPairToRealFourSpace u)).IsInvertible ∧
    (∀ w, w ≠ 0 → 0 < ⟪c.gluedMetricOperator L (complexPairToRealFourSpace u) w, w⟫) ∧
    √(c.gluedMetricOperator L (complexPairToRealFourSpace u)).det * |(c.gluedStructureMap L (complexPairToRealFourSpace u)).det| ≤
      2000 * (C + 1) ^ 2 * Real.exp C * Real.exp (c.potential (scaleParameter c L) u) := by
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  have hp0 := controlledChart_realMap_apply_zero h
  have hφ := controlledChart_realMap_contDiffAt_zero h
  have hi := controlledChart_eventually_fderiv_isInvertible h
  have hA := hi.self_of_nhds
  obtain ⟨hθ, hH, hf, hb⟩ := h.data_close_to_pullbackPotential 0 h0
  obtain ⟨hb1, hb2, -⟩ := hb 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at hb1 hb2
  have hCp : 0 < C := by linarith
  have hε1 : ε ≤ 1 / 2 := by
    calc ε ≤ 1 / (2 * C) := hεC
      _ ≤ 1 / (2 * 1) := by gcongr
      _ = 1 / 2 := by norm_num
  have hεC' : ε < C⁻¹ := by
    calc ε ≤ 1 / (2 * C) := hεC
      _ < 1 / C := by gcongr; linarith
      _ = C⁻¹ := one_div C
  have hb1' : ‖(fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0 - 1‖ ≤ ε := hb1
  have hb2' : ‖adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0)) -
      complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) 0‖ ≤ ε := hb2
  have hθi := isInvertible_of_norm_sub_one_lt_one (lt_of_le_of_lt hb1' (by linarith))
  have hci := isInvertible_and_det_eq_of_eq_conj hA rfl hθi
  have hpos : ∀ w, w ≠ 0 → 0 < ⟪c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0) w, w⟫ :=
    inner_self_pos_of_adjointConj_near_coercive (H' := adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0)))
      (Lv := complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) 0) hA rfl (h.complexSecondDeriv_coercive 0 h0) hb2' hεC'
  have g1 : ContDiffAt ℝ ∞ (c.gluedStructureMap L) (realMapOfComplexPairMap Φ 0) := contDiffAt_of_contDiffAt_fderiv_conj hφ hi hθ.self_of_nhds
  have g2 : ContDiffAt ℝ ∞ (c.gluedMetricOperator L) (realMapOfComplexPairMap Φ 0) := contDiffAt_of_contDiffAt_adjointConj_fderiv hφ hi hH.self_of_nhds
  have g3 : ContDiffAt ℝ ∞ (c.gluedLogVolume L) (realMapOfComplexPairMap Φ 0) := contDiffAt_of_contDiffAt_comp hφ hA hf.self_of_nhds
  rw [← hp0]
  refine ⟨g1, g2, g3, hci.1, hpos, ?_⟩
  have hAd : (fderiv ℝ (realMapOfComplexPairMap Φ) 0).det ≠ 0 := by
    obtain ⟨ha, hj, -⟩ := h.analyticAt_complexDerivDet_ne_zero 0 h0
    rw [((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt ha).2.2.2.1]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
  have hdH : (adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0))).det = (fderiv ℝ (realMapOfComplexPairMap Φ) 0).det ^ 2 * (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0)).det := det_adjointConj _ _
  have hHC : (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0)).det = (adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0))).det / |(fderiv ℝ (realMapOfComplexPairMap Φ) 0).det| ^ 2 := by
    rw [sq_abs, hdH]; field_simp
  obtain ⟨hsm, hbd⟩ := h.pullbackPotential_deriv_bounded 0 h0
  have hLv : ‖complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) 0‖ ≤ C :=
    ((Fact.out : ComplexSecondDerivCalculus).norm_complexSecondDeriv_le hsm).trans (hbd 2 (by norm_num))
  have hnH : ‖(adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0)))‖ ≤ C + 1 := by
    calc ‖(adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0)))‖ = ‖((adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0))) - complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) 0) + complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) 0‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖(adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0))) - complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) 0‖ + ‖complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) 0‖ := norm_add_le _ _
      _ ≤ ε + C := add_le_add hb2' hLv
      _ ≤ C + 1 := by linarith
  have hdHH : (adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0))).det ≤ 24 * (C + 1) ^ 4 := by
    calc (adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0))).det ≤ |(adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0))).det| := le_abs_self _
      _ ≤ 24 * ‖(adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) 0) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ 0)))‖ ^ 4 := abs_det_le_norm_pow_four _
      _ ≤ 24 * (C + 1) ^ 4 := by gcongr
  have hnθ : ‖((fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0)‖ ≤ 2 := by
    calc ‖((fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0)‖ = ‖(((fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖((fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0) - 1‖ + ‖(1 : RealFourSpace →L[ℝ] RealFourSpace)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := add_le_add (hb1'.trans hε1) ContinuousLinearMap.norm_id_le
      _ ≤ 2 := by norm_num
  have hdθ : |((fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0).det| ≤ 384 := by
    calc |((fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0).det| ≤ 24 * ‖((fderiv ℝ (realMapOfComplexPairMap Φ) 0).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ 0) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) 0)‖ ^ 4 := abs_det_le_norm_pow_four _
      _ ≤ 24 * 2 ^ 4 := by gcongr
      _ = 384 := by norm_num
  have hv := hbd 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Function.comp_apply, realFourSpaceToComplexPair_zero, Real.norm_eq_abs] at hv
  have hu : c.potential (scaleParameter c L) u = volumeFormPullback (c.potential (scaleParameter c L)) Φ 0 - Real.log |(fderiv ℝ (realMapOfComplexPairMap Φ) 0).det| := by
    rw [volumeFormPullback, logAbsDetFDeriv, (Fact.out : LogAbsDetFDerivPullbackProperties).det_fderiv_real_eq_det_fderiv Φ 0, realFourSpaceToComplexPair_zero, h.map_zero]; ring
  rw [hHC, ← hci.2, hu]
  exact sqrt_div_sq_mul_abs_le_exp_bound (abs_pos.mpr hAd) hdHH hdθ (neg_le_of_abs_le hv) (by linarith)

theorem complexSecondDeriv_mem_posDef_of_controlledChart (h : IsControlledHolomorphicChart c L u Φ C ε) (hC : 1 ≤ C) (hsm : IsSmoothNear (c.potential (scaleParameter c L)) u) :
    complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators := by
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  obtain ⟨ha, hj, -⟩ := h.analyticAt_complexDerivDet_ne_zero 0 h0
  rw [realFourSpaceToComplexPair_zero] at ha hj
  have hhol : IsHolomorphicWithSignAt Φ 1 0 := Or.inl ⟨rfl, ha, hj⟩
  have hl := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) Φ 1 0 hhol (by rw [h.map_zero]; exact hsm)
  rw [complexPairToRealFourSpace_zero, h.map_zero] at hl
  obtain ⟨-, -, -, hiff, -⟩ := hl
  show complexSecondDeriv (c.potential (scaleParameter c L) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators
  apply hiff.mp
  apply ((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ 0 (h.pullbackPotential_deriv_bounded 0 h0).1).1.mp
  intro v hv
  have h1 := h.complexSecondDeriv_coercive 0 h0 v
  have h2 : 0 < C⁻¹ * ‖v‖ ^ 2 :=
    mul_pos (inv_pos.mpr (by linarith)) (pow_pos (norm_pos_iff.mpr hv) 2)
  linarith
end
end MonopoleEquations.GluedMetricOperatorSmoothness
