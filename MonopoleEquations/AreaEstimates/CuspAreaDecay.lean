import MonopoleEquations.AreaEstimates.CuspDensityBound
open scoped Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspAreaDecay
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem measurableSet_densityRegion_inter_le_cuspDepth (P : LengthIndependentData) (hS : P.StandardHypotheses) (hPun : PunctureEstimatesHold) (t b : ℝ) :
    MeasurableSet (P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x}) := by
  have hP := hPun P.baseModulus (by linarith [baseModulus_ge_twenty_two_hundred P hS])
  have hopen : IsOpen (offPunctures P.baseModulus) := hP.isOpen_offPunctures_and_invariant.1
  have hcont : ContinuousOn P.cuspDepthOfData (offPunctures P.baseModulus) := hS.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn
  have hK : IsClosed {y : ℝ | b ≤ y ∧ t * (P.constants.lengthOffset + y) ≤ 1 / 2} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (continuous_const.mul (continuous_const.add continuous_id)) continuous_const)
  have hF : MeasurableSet (fundamentalRectangle P.baseModulus) := by
    have : fundamentalRectangle P.baseModulus = {z : ℂ | z.re / P.baseModulus ∈ Ico (-(1 / 2)) (1 / 2)} ∩
        {z : ℂ | z.im / (2 * π) ∈ Ico (-(1 / 2)) (1 / 2)} := by
      ext z; simp only [fundamentalRectangle, realLatticeIndex, imagLatticeIndex, mem_ofPred_eq, mem_inter_iff, round_eq_zero_iff]
    rw [this]
    exact (measurableSet_Ico.preimage (Complex.measurable_re.div_const _)).inter
      (measurableSet_Ico.preimage (Complex.measurable_im.div_const _))
  have hM : MeasurableSet (offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' {y : ℝ | b ≤ y ∧ t * (P.constants.lengthOffset + y) ≤ 1 / 2}) := by
    have e : offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' {y : ℝ | b ≤ y ∧ t * (P.constants.lengthOffset + y) ≤ 1 / 2} =
        offPunctures P.baseModulus \ (offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' {y : ℝ | b ≤ y ∧ t * (P.constants.lengthOffset + y) ≤ 1 / 2}ᶜ) := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_compl_iff]; tauto
    rw [e]
    exact hopen.measurableSet.diff (hcont.isOpen_inter_preimage hopen hK.isOpen_compl).measurableSet
  have : P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x} =
      fundamentalRectangle P.baseModulus ∩ (offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' {y : ℝ | b ≤ y ∧ t * (P.constants.lengthOffset + y) ≤ 1 / 2}) := by
    ext x; simp only [LengthIndependentData.densityRegion, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
  rw [this]
  exact hF.inter hM

theorem measurable_twistCoordOfLog (l : ℝ) : Measurable (twistCoordOfLog l) := by
  unfold twistCoordOfLog twistCoordinate localCoordAtOne
  fun_prop

theorem eventualCuspAreaDecay (P : LengthIndependentData) (hS : P.StandardHypotheses) (hPun : PunctureEstimatesHold) (hAth : TwoArtanhHalfProperties) (hDif : SmoothDiffeoFamilyClosure) (hPI : LIntegralProductFormulas) :
    P.EventualCuspAreaDecay := by
  obtain ⟨b2, hb2s, hb2⟩ := hS.densityProperties.exists_density_eq_cuspDensity_of_deep
  have hK0 : 0 ≤ π * P.constants.lengthOffset ^ 2 / 4 := by positivity
  refine ⟨b2, 4 * (π * P.constants.lengthOffset ^ 2 / 4 * (8 * π)), ?_⟩
  intro t τ B ht hD b hb
  have hl0 := baseModulus_ge_twenty_two_hundred P hS
  have hP0 := hPun P.baseModulus (by linarith)
  have hb0 : 1 ≤ b := by linarith [hS.isAdmissible.initialDepth_add_two_le_terminalDepth, hS.isAdmissible.twenty_le_initialDepth]
  have hmeasS := measurableSet_densityRegion_inter_le_cuspDepth P hS hPun t b
  have hmv := measurable_twistCoordOfLog P.baseModulus
  have pt : ∀ x ∈ P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x},
      P.areaDensity t τ B x ≤ ENNReal.ofReal (π * P.constants.lengthOffset ^ 2 / 4) * ENNReal.ofReal (Complex.normSq (deriv (twistCoordOfLog P.baseModulus) x) /
        (‖twistCoordOfLog P.baseModulus x‖ ^ 2 * Real.log ‖twistCoordOfLog P.baseModulus x‖ ^ 2)) ∧ HasDerivAt (twistCoordOfLog P.baseModulus) (deriv (twistCoordOfLog P.baseModulus) x) x ∧
      twistCoordOfLog P.baseModulus x ≠ 0 ∧ P.cuspDepthOfData x = 2 * |Real.log ‖twistCoordOfLog P.baseModulus x‖| ∧ 10 < |Real.log ‖twistCoordOfLog P.baseModulus x‖| ∧
      ‖x‖ < 2 ∧ x ≠ -(puncturePos P.baseModulus : ℂ) := by
    intro x hx
    obtain ⟨-, -, h10, hbe, -, hxm, -, hana, hv0, hx2⟩ :=
      cusp_properties_of_terminalDepth_add_le_cuspDepth P hS hPun hx.1 (by have : b ≤ P.cuspDepthOfData x := hx.2; linarith)
    refine ⟨?_, hana.differentiableAt.hasDerivAt, hv0, hbe, h10, hx2, hxm⟩
    refine (areaDensity_le_of_le_cuspDepth P hS hPun hAth hDif hb2s hb2 ht hD hx.1 (le_trans hb hx.2)).trans ?_
    rw [← ENNReal.ofReal_mul hK0]
    apply ENNReal.ofReal_le_ofReal
    change 10 < |Real.log ‖twistCoordOfLog P.baseModulus x‖| at h10
    change P.cuspDepthOfData x = 2 * |Real.log ‖twistCoordOfLog P.baseModulus x‖| at hbe
    have hA := hS.isAdmissible.one_le_lengthOffset
    have hL : 0 < Real.log ‖twistCoordOfLog P.baseModulus x‖ ^ 2 := by
      rw [← sq_abs]; positivity
    have hv : 0 < ‖twistCoordOfLog P.baseModulus x‖ := norm_pos_iff.2 hv0
    have h1 : P.constants.lengthOffset ^ 2 / (P.constants.lengthOffset + P.cuspDepthOfData x) ^ 2 ≤ P.constants.lengthOffset ^ 2 / (4 * Real.log ‖twistCoordOfLog P.baseModulus x‖ ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [hbe, ← sq_abs (Real.log ‖twistCoordOfLog P.baseModulus x‖)]
      nlinarith [abs_nonneg (Real.log ‖twistCoordOfLog P.baseModulus x‖)]
    calc π * (P.constants.lengthOffset ^ 2 / (P.constants.lengthOffset + P.cuspDepthOfData x) ^ 2) * (Complex.normSq (deriv (twistCoordOfLog P.baseModulus) x) / ‖twistCoordOfLog P.baseModulus x‖ ^ 2)
        ≤ π * (P.constants.lengthOffset ^ 2 / (4 * Real.log ‖twistCoordOfLog P.baseModulus x‖ ^ 2)) *
          (Complex.normSq (deriv (twistCoordOfLog P.baseModulus) x) / ‖twistCoordOfLog P.baseModulus x‖ ^ 2) := by
          gcongr
          exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
      _ = _ := by field_simp
  set S := P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x} with hSdef
  set g0 : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (Complex.normSq (deriv (twistCoordOfLog P.baseModulus) x) /
        (‖twistCoordOfLog P.baseModulus x‖ ^ 2 * Real.log ‖twistCoordOfLog P.baseModulus x‖ ^ 2)) with hg0
  have hbpos : 0 < b := by linarith
  have hm1 : MeasurableSet (S ∩ {x | ‖twistCoordOfLog P.baseModulus x‖ < 1}) :=
    hmeasS.inter (measurableSet_lt hmv.norm measurable_const)
  have hm2 : MeasurableSet (S ∩ {x | 1 ≤ ‖twistCoordOfLog P.baseModulus x‖}) :=
    hmeasS.inter (measurableSet_le measurable_const hmv.norm)
  have hsub : S ⊆ {W : ℂ | ‖W‖ < 2 ∧ W ≠ -(puncturePos P.baseModulus : ℂ)} :=
    fun x hx => ⟨(pt x hx).2.2.2.2.2.1, (pt x hx).2.2.2.2.2.2⟩
  have hinj : InjOn (twistCoordOfLog P.baseModulus) S := hP0.twistCoordOfLog_injOn.mono hsub
  have I1 : ∫⁻ x in S ∩ {x | ‖twistCoordOfLog P.baseModulus x‖ < 1}, g0 x ≤ ENNReal.ofReal (8 * π / b) := by
    refine lintegral_le_eight_pi_div_of_injOn hPI hbpos hm1 (fun x hx => (pt x hx.1).2.1) (hinj.mono inter_subset_left) ?_ g0
      (fun x _ => le_rfl)
    intro x hx
    obtain ⟨-, -, hv0, hbe, h10, -⟩ := pt x hx.1
    have hlt : ‖twistCoordOfLog P.baseModulus x‖ < 1 := hx.2
    have hv : 0 < ‖twistCoordOfLog P.baseModulus x‖ := norm_pos_iff.2 hv0
    have hneg : Real.log ‖twistCoordOfLog P.baseModulus x‖ < 0 := Real.log_neg hv hlt
    have hbx : b ≤ P.cuspDepthOfData x := hx.1.2
    rw [hbe, abs_of_neg hneg] at hbx
    rw [← Real.exp_log hv]
    exact Real.exp_le_exp.2 (by linarith)
  have I2 : ∫⁻ x in S ∩ {x | 1 ≤ ‖twistCoordOfLog P.baseModulus x‖}, g0 x ≤ ENNReal.ofReal (8 * π / b) := by
    refine lintegral_le_eight_pi_div_of_injOn hPI (f := fun y => (twistCoordOfLog P.baseModulus y)⁻¹) (f' := fun y => -deriv (twistCoordOfLog P.baseModulus) y / twistCoordOfLog P.baseModulus y ^ 2)
      hbpos hm2 (fun x hx => (pt x hx.1).2.1.inv (pt x hx.1).2.2.1) ?_ ?_ g0 ?_
    · intro x hx y hy hxy
      exact hinj hx.1 hy.1 (inv_injective hxy)
    · intro x hx
      obtain ⟨-, -, hv0, hbe, h10, -⟩ := pt x hx.1
      have hge : 1 ≤ ‖twistCoordOfLog P.baseModulus x‖ := hx.2
      have hv : 0 < ‖twistCoordOfLog P.baseModulus x‖ := norm_pos_iff.2 hv0
      have hnn : 0 ≤ Real.log ‖twistCoordOfLog P.baseModulus x‖ := Real.log_nonneg hge
      have hbx : b ≤ P.cuspDepthOfData x := hx.1.2
      rw [hbe, abs_of_nonneg hnn] at hbx
      show ‖(twistCoordOfLog P.baseModulus x)⁻¹‖ ≤ _
      rw [norm_inv, ← Real.exp_log hv, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    · intro x hx
      obtain ⟨-, -, hv0, -⟩ := pt x hx.1
      apply le_of_eq
      simp only [hg0]
      congr 1
      have hv : 0 < ‖twistCoordOfLog P.baseModulus x‖ := norm_pos_iff.2 hv0
      rw [norm_inv, Real.log_inv, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_div, norm_neg,
        norm_pow]
      field_simp
  have hsplit : S ⊆ (S ∩ {x | ‖twistCoordOfLog P.baseModulus x‖ < 1}) ∪ (S ∩ {x | 1 ≤ ‖twistCoordOfLog P.baseModulus x‖}) := by
    intro x hx
    rcases lt_or_ge ‖twistCoordOfLog P.baseModulus x‖ 1 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have J : ∀ T ⊆ S, MeasurableSet T → ∫⁻ x in T, g0 x ≤ ENNReal.ofReal (8 * π / b) →
      ∫⁻ x in T, P.areaDensity t τ B x ≤ ENNReal.ofReal (π * P.constants.lengthOffset ^ 2 / 4 * (8 * π / b)) := by
    intro T hT hTm hI
    calc ∫⁻ x in T, P.areaDensity t τ B x ≤ ∫⁻ x in T, ENNReal.ofReal (π * P.constants.lengthOffset ^ 2 / 4) * g0 x :=
          setLIntegral_mono' hTm (fun x hx => (pt x (hT hx)).1)
      _ = ENNReal.ofReal (π * P.constants.lengthOffset ^ 2 / 4) * ∫⁻ x in T, g0 x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (π * P.constants.lengthOffset ^ 2 / 4) * ENNReal.ofReal (8 * π / b) := by gcongr
      _ = _ := (ENNReal.ofReal_mul hK0).symm
  have hQ : 0 ≤ π * P.constants.lengthOffset ^ 2 / 4 * (8 * π) := by positivity
  calc ∫⁻ x in S, P.areaDensity t τ B x
      ≤ ∫⁻ x in (S ∩ {x | ‖twistCoordOfLog P.baseModulus x‖ < 1}) ∪ (S ∩ {x | 1 ≤ ‖twistCoordOfLog P.baseModulus x‖}), P.areaDensity t τ B x :=
        lintegral_mono_set hsplit
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (π * P.constants.lengthOffset ^ 2 / 4 * (8 * π / b)) +
          ENNReal.ofReal (π * P.constants.lengthOffset ^ 2 / 4 * (8 * π / b)) :=
        add_le_add (J _ inter_subset_left hm1 I1) (J _ inter_subset_left hm2 I2)
    _ = ENNReal.ofReal (2 * (π * P.constants.lengthOffset ^ 2 / 4 * (8 * π)) / b) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ hbpos (by linarith)]
        nlinarith

end MonopoleEquations.CuspAreaDecay

namespace MonopoleEquations.SurfaceDegenerationHypotheses
theorem cuspAreaEstimate_holds [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact SmoothDiffeoFamilyClosure] [Fact LIntegralProductFormulas] : CuspAreaEstimate :=
  fun P hS => MonopoleEquations.CuspAreaDecay.eventualCuspAreaDecay P hS (Fact.out (p := PunctureEstimatesHold)) (Fact.out (p := TwoArtanhHalfProperties))
    (Fact.out (p := SmoothDiffeoFamilyClosure)) (Fact.out (p := LIntegralProductFormulas))

instance instFactCuspAreaEstimate
    [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact SmoothDiffeoFamilyClosure] [Fact LIntegralProductFormulas] : Fact CuspAreaEstimate := ⟨cuspAreaEstimate_holds⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
