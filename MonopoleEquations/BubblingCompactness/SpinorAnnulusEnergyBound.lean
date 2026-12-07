import MonopoleEquations.BubblingCompactness.AnnulusCutoffFunctions
import MonopoleEquations.BubblingCompactness.SpinorAnnulusJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpinorAnnulusEnergy

theorem spinorAnnulusEnergyBound_of_commutatorIdentities (hIL : IntegralCutoffFrameSecondDerivBound) (hcomm : CovariantDerivCommutatorIdentities) (hJB : JetNormSqSecondDerivLowerBound) (hRL : RepresentationBracketIdentities) : SpinorAnnulusEnergyBound := by
  intro r s V _ _ _ P τ hP K κ
  obtain ⟨C0, hC0, hcut⟩ := exists_cutoff_annulus_integral_le
  obtain ⟨CI, hCI, hIL'⟩ := hIL K
  obtain ⟨C1, hC1, hgb⟩ := exists_bound_of_backgroundJetBound P τ hJB hP
  set vol := volume.real (ball (0 : RealFourSpace) 1) with hvol_def
  have hballVol_nonneg : 0 ≤ vol := measureReal_nonneg
  set k := |κ|
  have hk : 0 ≤ k := abs_nonneg κ
  refine ⟨CI * κ ^ 2 * C0 + 2 * (k * C1 * (16 * vol * k ^ 3 + 16 * vol + 1)) + 1, by positivity, ?_⟩
  intro D z a b hD ha hab hb hU hFB hBg hInt hEn
  have hb0 : 0 < b := by linarith
  set U := annulus z (a / 2) (2 * b) with hU_def
  obtain ⟨χ, hχc, hχs, hχt, hχ01, hχ1, hχI⟩ := hcut z a b ha hab (by linarith)
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hUm : MeasurableSet U := hUo.measurableSet
  have heU : D.frame.IsSmoothOn U := ⟨hUo, hD.frame_isSmoothOn.contDiffOn.mono hU, fun x hx => hD.frame_isSmoothOn.isInvertible x (hU hx)⟩
  have hAU : ContDiffOn ℝ ∞ D.potential U := hD.potential_contDiffOn.mono hU
  have hΦU : ContDiffOn ℝ ∞ D.spinor U := hD.spinor_contDiffOn.mono hU
  have hL := hRL r s V P hP
  have hΓ : ContDiffOn ℝ ∞ (P.gaugeConnection D.potential) U :=
    contDiffOn_pi.mpr fun i => P.infinitesimalAction.contDiff.comp_contDiffOn
      ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hAU)
  have hM : (P.gaugeConnection D.potential).IsMetricOn U := ⟨hΓ, fun _ _ _ _ _ => hL.inner_infinitesimalAction_eq_neg _ _ _⟩
  have hcc := hcomm V D.frame U (P.gaugeConnection D.potential) D.spinor heU hΓ hΦU
  set f := iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor with hf_def
  set g := fun y => ⟪D.spinor y, sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor y⟫ with hg_def
  set u := D.jetNormSq P 0 with hu_def
  have hfnn : ∀ y, 0 ≤ f y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfu : ∀ y, f y ≤ u y := fun y => iteratedCovariantDerivNormSq_one_spinor_le_jetNormSq P D y
  have hcovc : ∀ i, ContinuousOn (covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor) U :=
    fun i => (hcc.1 [i]).continuousOn
  have hfc : ContinuousOn f U := by
    have : f = fun y => ∑ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor y‖ ^ 2 :=
      funext fun y => iteratedCovariantDerivNormSq_one _ _ _ _
    rw [this]
    exact continuousOn_finsetSum _ fun i _ => ((hcovc i).norm).pow 2
  have hlapc : ContinuousOn (sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor) U :=
    continuousOn_finsetSum _ fun i _ => (hcc.1 [i, i]).continuousOn
  have hgc : ContinuousOn g U := hΦU.continuousOn.inner hlapc
  have hχcont : Continuous χ := hχc.continuous
  have hχ0 : ∀ y, y ∉ U → χ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hχt h)
  have hlap : ∀ y ∈ U, χ y * frameSumSecondDeriv D.frame (fun y => ‖D.spinor y‖ ^ 2) y =
      2 * (χ y * f y) + 2 * (χ y * g y) := by
    intro y hy
    rw [((hcc.2.2 hM) y hy).2]
    simp only [hf_def, hg_def, iteratedCovariantDerivNormSq_one]
    ring
  have hfin : volume U ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt (measure_ball_lt_top (x := z) (r := 2 * b))).ne
  have hIu : IntegrableOn u U := hInt
  have hIχf : IntegrableOn (fun y => χ y * f y) U := by
    refine Integrable.mono' hIu ((hχcont.continuousOn.mul hfc).aestronglyMeasurable hUm) ?_
    refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun y _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ01 y).1 (hfnn y))]
    calc χ y * f y ≤ 1 * f y := mul_le_mul_of_nonneg_right (hχ01 y).2 (hfnn y)
      _ ≤ u y := by rw [one_mul]; exact hfu y
  set G := fun y => k * C1 * (k ^ 3 + b * u y + b⁻¹ ^ 3) with hG_def
  have hGe : G = fun y => (k * C1 * (k ^ 3 + b⁻¹ ^ 3)) + (k * C1 * b) * u y := by
    funext y; simp only [hG_def]; ring
  have hgG : ∀ y ∈ U, |g y| ≤ G y := by
    intro y hy
    have hB := hBg y hy
    have h1 := hgb D hD y (hU hy) κ b hb0 hB.1 hB.2
    have hκk : κ = k := (abs_of_nonneg hB.1.nonneg).symm
    rw [hκk] at h1
    exact h1
  have hIG : IntegrableOn G U := by
    rw [hGe]
    exact (integrableOn_const hfin).add (hIu.const_mul _)
  have hIχg : IntegrableOn (fun y => χ y * g y) U := by
    refine Integrable.mono' hIG ((hχcont.continuousOn.mul hgc).aestronglyMeasurable hUm) ?_
    refine (ae_restrict_iff' hUm).2 (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 y).2).trans (hgG y hy)
  have hI : ∫ y, χ y * frameSumSecondDeriv D.frame (fun y => ‖D.spinor y‖ ^ 2) y =
      2 * (∫ y in U, χ y * f y) + 2 * ∫ y in U, χ y * g y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun y hy => by rw [hχ0 y hy, zero_mul]), setIntegral_congr_fun hUm hlap,
      integral_add (hIχf.const_mul 2) (hIχg.const_mul 2), integral_const_mul, integral_const_mul]
  have hwb : ∀ y ∈ U, |‖D.spinor y‖ ^ 2| ≤ κ ^ 2 := by
    intro y hy
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBg y hy).2 2
  have hIL1 := hIL' D.frame U (fun y => ‖D.spinor y‖ ^ 2) χ (κ ^ 2) heU hFB (hΦU.norm_sq ℝ) hχc hχs hχt hwb
  have hvol : volume.real U ≤ 16 * b ^ 4 * vol := by
    calc volume.real U ≤ volume.real (ball z (2 * b)) :=
          measureReal_mono sdiff_subset measure_ball_lt_top.ne
      _ = 16 * b ^ 4 * vol := by rw [volume_real_ball_eq_pow_mul z (by positivity)]; ring
  have hb4 : b ^ 4 ≤ b := pow_le_of_le_one hb0.le (by linarith) (by norm_num)
  have hb2 : b ^ 2 ≤ b := pow_le_of_le_one hb0.le (by linarith) (by norm_num)
  have hY : |∫ y in U, χ y * g y| ≤ k * C1 * (16 * vol * k ^ 3 + 16 * vol + 1) * b := by
    have h1 : |∫ y in U, χ y * g y| ≤ ∫ y in U, G y := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hIG ((ae_restrict_iff' hUm).2
        (Eventually.of_forall fun y hy => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 y).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 y).2).trans (hgG y hy)))
    have h2 : ∫ y in U, G y = k * C1 * ((k ^ 3 + b⁻¹ ^ 3) * volume.real U + b * ∫ y in U, u y) := by
      have hc : IntegrableOn (fun _ => k * C1 * (k ^ 3 + b⁻¹ ^ 3)) U := integrableOn_const hfin
      rw [hGe, integral_add hc (hIu.const_mul _), setIntegral_const,
        integral_const_mul, smul_eq_mul]
      ring
    have hEn' : ∫ y in U, u y ≤ 1 := hEn
    have hvolb : (k ^ 3 + b⁻¹ ^ 3) * volume.real U ≤ (16 * vol * k ^ 3 + 16 * vol) * b := by
      have e1 : (k ^ 3 + b⁻¹ ^ 3) * volume.real U ≤ (k ^ 3 + b⁻¹ ^ 3) * (16 * b ^ 4 * vol) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
      have e2 : (k ^ 3 + b⁻¹ ^ 3) * (16 * b ^ 4 * vol) = 16 * vol * k ^ 3 * b ^ 4 + 16 * vol * b := by
        field_simp
      have e4 : 16 * vol * k ^ 3 * b ^ 4 ≤ 16 * vol * k ^ 3 * b :=
        mul_le_mul_of_nonneg_left hb4 (by positivity)
      nlinarith
    have hbE : b * ∫ y in U, u y ≤ b := mul_le_of_le_one_right hb0.le hEn'
    rw [h2] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add hvolb hbE) (by positivity : 0 ≤ k * C1)
    nlinarith
  have hX : ∫ y in annulus z a b, f y ≤ ∫ y in U, χ y * f y := by
    have hsub : annulus z a b ⊆ U := by
      intro y ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball] at h1 ⊢; linarith
      · intro h3; apply h2; rw [mem_closedBall] at h3 ⊢; linarith
    rw [setIntegral_congr_fun (show MeasurableSet (annulus z a b) from
      (isOpen_ball.sdiff isClosed_closedBall).measurableSet)
      (fun y hy => by show f y = χ y * f y; rw [hχ1 y hy, one_mul] : EqOn f (fun y => χ y * f y) (annulus z a b))]
    exact setIntegral_mono_set hIχf ((ae_restrict_iff' hUm).2
      (Eventually.of_forall fun y _ => mul_nonneg (hχ01 y).1 (hfnn y))) hsub.eventuallyLE
  have hIabs : |∫ y, χ y * frameSumSecondDeriv D.frame (fun y => ‖D.spinor y‖ ^ 2) y| ≤ CI * κ ^ 2 * C0 * b := by
    refine hIL1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hχI (by positivity : 0 ≤ CI * κ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ CI * κ ^ 2 * C0)
    nlinarith
  rw [hI] at hIabs
  have a1 := neg_abs_le (2 * (∫ y in U, χ y * f y) + 2 * ∫ y in U, χ y * g y)
  have a2 := le_abs_self (2 * (∫ y in U, χ y * f y) + 2 * ∫ y in U, χ y * g y)
  have a3 := neg_abs_le (∫ y in U, χ y * g y)
  have hA0 : 0 ≤ CI * κ ^ 2 * C0 * b := by positivity
  have hB0 : 0 ≤ k * C1 * (16 * vol * k ^ 3 + 16 * vol + 1) * b := by positivity
  show ∫ y in annulus z a b, f y ≤ _
  linarith

end SpinorAnnulusEnergy

theorem spinorAnnulusEnergyBound_of_fact [Fact IntegralCutoffFrameSecondDerivBound] [Fact CovariantDerivCommutatorIdentities] [Fact JetNormSqSecondDerivLowerBound] [Fact RepresentationBracketIdentities] :
    SpinorAnnulusEnergyBound :=
  SpinorAnnulusEnergy.spinorAnnulusEnergyBound_of_commutatorIdentities Fact.out Fact.out Fact.out Fact.out

instance instFactSpinorAnnulusEnergyBound
    [Fact IntegralCutoffFrameSecondDerivBound] [Fact CovariantDerivCommutatorIdentities] [Fact JetNormSqSecondDerivLowerBound] [Fact RepresentationBracketIdentities] : Fact SpinorAnnulusEnergyBound :=
  ⟨spinorAnnulusEnergyBound_of_fact⟩

end MonopoleEquations
