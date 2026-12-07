import MonopoleEquations.NeckSplicingLimits.BlowUpConfiguration
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFamily
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ} {z : RealFourSpace}
  {lam : ℝ} {pq : ℍ × ℍ}

theorem blowUpConfiguration_isSmooth (hBlow : LocalConfigurationBlowUpScaling) (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hc : JetDensityControl C K e A U j) (hinv : (e z).IsInvertible) (hlam : 0 < lam) (hu : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1) :
    (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).IsSmooth := by
  rw [blowUpConfiguration_eq_blowUp P]
  exact (hBlow r s V P τ hP _ z lam pq ⟨(hc.jetDensityInequalities 0).frame_isSmoothOn, hc.contDiffOn, contDiff_zero_fun.contDiffOn⟩ hinv hlam
    hu.1 hu.2).1

theorem integral_rescaled_jetDensity_le (hBlow : LocalConfigurationBlowUpScaling) (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hc : JetDensityControl C K e A U j) (hU : IsOpen U) (hinv : (e z).IsInvertible) (hlam : 0 < lam)
    (hu : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1) {Cv : ℝ} (hvol : e.volumeDensity z ≤ Cv) (hCv : 0 ≤ Cv) :
    ∀ S ⊆ rescalingMap e z lam pq ⁻¹' U, MeasurableSet S →
      IntegrableOn (fun y => lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y)) S ∧
      (∫ y in S, lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y)) ≤ Cv * K 0 := by
  intro S hS _
  have hB := hBlow r s V P τ hP (LocalConfiguration.mk U e A 0) z lam pq ⟨(hc.jetDensityInequalities 0).frame_isSmoothOn, hc.contDiffOn,
    contDiff_zero_fun.contDiffOn⟩ hinv hlam hu.1 hu.2
  have hT : MeasurableSet (rescalingMap e z lam pq ⁻¹' U) := (hU.preimage (continuous_rescalingMap _ _ _ _)).measurableSet
  have hI : IntegrableOn (fun y => lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y)) (rescalingMap e z lam pq ⁻¹' U) :=
    (hB.2.2.1 U (j 0)).2 hc.integrableOn_and_integral_le.1
  have hnn : ∀ x ∈ U, 0 ≤ j 0 x := (hc.jetDensityInequalities 0).nonneg 0
  refine ⟨hI.mono_set hS, ?_⟩
  calc (∫ y in S, lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y))
      ≤ ∫ y in rescalingMap e z lam pq ⁻¹' U, lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y) :=
        setIntegral_mono_set hI ((ae_restrict_iff' hT).2 (Eventually.of_forall fun y hy =>
          mul_nonneg (by positivity) (hnn _ hy))) hS.eventuallyLE
    _ = e.volumeDensity z * ∫ x in U, j 0 x := hB.2.1 U (j 0)
    _ ≤ Cv * K 0 := mul_le_mul hvol hc.integrableOn_and_integral_le.2 (setIntegral_nonneg hU.measurableSet hnn) hCv

theorem blowUpConfiguration_pointwise_scaling (hBlow : LocalConfigurationBlowUpScaling) (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hc : JetDensityControl C K e A U j) (hinv : (e z).IsInvertible) (hlam : 0 < lam) (hu : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1) :
    ∀ y ∈ rescalingMap e z lam pq ⁻¹' U,
      (∀ k, (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).jetNormSq P k y ≤ lam ^ (2 * k + 4) * j k (rescalingMap e z lam pq y)) ∧
      (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).fieldStrengthNormSq y ≤ lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y) ∧
      ‖selfDualFieldStrength (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).frame (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).potential y‖ ≤ lam ^ 2 * K 0 ∧
      antiSelfDualEnergyDensity (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).frame (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).potential y =
        lam ^ 4 * antiSelfDualEnergyDensity e A (rescalingMap e z lam pq y) ∧
      (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).fieldStrengthNormSq y =
        lam ^ 4 * (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq (rescalingMap e z lam pq y) := by
  intro y hy
  have hB := hBlow r s V P τ hP (LocalConfiguration.mk U e A 0) z lam pq ⟨(hc.jetDensityInequalities 0).frame_isSmoothOn, hc.contDiffOn,
    contDiff_zero_fun.contDiffOn⟩ hinv hlam hu.1 hu.2
  obtain ⟨hj, hF, -, hP', hM, -⟩ := hB.2.2.2 y hy
  have hdom : ∀ k, (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).jetNormSq P k (rescalingMap e z lam pq y) ≤ j k (rescalingMap e z lam pq y) :=
    fun k => by rw [jetNormSq_mk]; exact hc.iteratedDerivNormSq_fieldStrength_le k _ hy
  rw [blowUpConfiguration_eq_blowUp P]
  refine ⟨fun k => ?_, ?_, ?_, ?_, hF⟩
  · rw [hj k]; exact mul_le_mul_of_nonneg_left (hdom k) (by positivity)
  · rw [hF, fieldStrengthNormSq_mk_eq_jetNormSq_zero P]; exact mul_le_mul_of_nonneg_left (hdom 0) (by positivity)
  · rw [hP', norm_smul, norm_selfDualTensorMap_one hu.1, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hc.norm_selfDualCurvature_le _ hy) (by positivity)
  · simp only [antiSelfDualEnergyDensity]
    rw [hM, norm_smul, norm_selfDualTensorMap_one hu.2, Real.norm_of_nonneg (by positivity)]
    rw [show blowUpMap (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).frame z lam pq y = rescalingMap e z lam pq y from rfl]; ring

theorem integral_rescaled_density_sub_fieldStrengthNormSq_le (hBlow : LocalConfigurationBlowUpScaling) (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hc : JetDensityControl C K e A U j) (hinv : (e z).IsInvertible) (hlam : 0 < lam)
    (hu : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1) {Cv : ℝ} (hvol : e.volumeDensity z ≤ Cv) (hCv : 0 ≤ Cv) (ρ' : ℝ) (hρ : 0 < ρ')
    (hball : ball z (2 * ρ') ⊆ U) (R : ℝ) (hsub : ball (0 : RealFourSpace) R ⊆ rescalingMap e z lam pq ⁻¹' ball z ρ') :
    (∫ y in ball (0 : RealFourSpace) R, (lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y) -
      (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).fieldStrengthNormSq y)) ≤ Cv * (K 0 * ρ') := by
  have hB := hBlow r s V P τ hP (LocalConfiguration.mk U e A 0) z lam pq ⟨(hc.jetDensityInequalities 0).frame_isSmoothOn, hc.contDiffOn,
    contDiff_zero_fun.contDiffOn⟩ hinv hlam hu.1 hu.2
  have hbU : ball z ρ' ⊆ U := (ball_subset_ball (by linarith)).trans hball
  have hTU : rescalingMap e z lam pq ⁻¹' ball z ρ' ⊆ rescalingMap e z lam pq ⁻¹' U := preimage_mono hbU
  have hFle : ∀ x ∈ U, (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq x ≤ j 0 x := fun x hx => by
    rw [fieldStrengthNormSq_mk_eq_jetNormSq_zero P, jetNormSq_mk]; exact hc.iteratedDerivNormSq_fieldStrength_le 0 x hx
  have hFc : ContinuousOn (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq U := continuousOn_fieldStrengthNormSq (hc.jetDensityInequalities 0).frame_isSmoothOn hc.contDiffOn
  have hFi : IntegrableOn (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq (ball z ρ') :=
    Integrable.mono' (hc.integrableOn_and_integral_le.1.mono_set hbU) ((hFc.mono hbU).aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_of_nonneg (fieldStrengthNormSq_nonneg _ _)]; exact hFle x (hbU hx)))
  have hui : IntegrableOn (fun x => j 0 x - (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq x) (ball z ρ') :=
    (hc.integrableOn_and_integral_le.1.mono_set hbU).sub hFi
  have hgT := (hB.2.2.1 (ball z ρ') (fun x => j 0 x - (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq x)).2 hui
  have hTm : MeasurableSet (rescalingMap e z lam pq ⁻¹' ball z ρ') :=
    (isOpen_ball.preimage (continuous_rescalingMap _ _ _ _)).measurableSet
  have hpt := blowUpConfiguration_pointwise_scaling hBlow P τ hP hc hinv hlam hu
  calc (∫ y in ball (0 : RealFourSpace) R, (lam ^ (2 * 0 + 4) * j 0 (rescalingMap e z lam pq y) -
        (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V).fieldStrengthNormSq y))
      = ∫ y in ball (0 : RealFourSpace) R, lam ^ 4 * (j 0 (rescalingMap e z lam pq y) -
          (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq (rescalingMap e z lam pq y)) :=
        setIntegral_congr_fun measurableSet_ball fun y hy => by
          rw [(hpt y (hTU (hsub hy))).2.2.2.2]; ring
    _ ≤ ∫ y in rescalingMap e z lam pq ⁻¹' ball z ρ', lam ^ 4 * (j 0 (rescalingMap e z lam pq y) -
          (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq (rescalingMap e z lam pq y)) :=
        setIntegral_mono_set hgT ((ae_restrict_iff' hTm).2 (Eventually.of_forall fun y hy =>
          mul_nonneg (by positivity) (sub_nonneg.2 (hFle _ (hbU hy))))) hsub.eventuallyLE
    _ = e.volumeDensity z * ∫ x in ball z ρ', (j 0 x - (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq x) :=
        hB.2.1 (ball z ρ') (fun x => j 0 x - (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq x)
    _ ≤ Cv * (K 0 * ρ') := by
        refine mul_le_mul hvol ?_ (setIntegral_nonneg measurableSet_ball fun x hx =>
          sub_nonneg.2 (hFle x (hbU hx))) hCv
        have h := hc.integral_ball_sub_normSq_le z ρ' hρ hball
        have heq : (fun x => j 0 x - (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq x) =
            fun x => j 0 x - ‖fieldStrength e A x‖ ^ 2 := funext fun x => by rw [fieldStrengthNormSq_eq]
        rw [heq]; exact h

theorem jetDensityInequalities_rescaledFrame (hBF : BlowUpFrameTendstoFlat) (hc : JetDensityControl C K e A U j) (hinv : (e z).IsInvertible) (hlam : 0 < lam)
    (hu : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1) (N : ℕ) :
    JetDensityInequalities C N (rescaledFrame e z lam pq) (rescalingMap e z lam pq ⁻¹' U) (lam * K N)
      (fun k y => lam ^ (2 * k + 4) * j k (rescalingMap e z lam pq y)) := by
  have h1 : ‖star pq.1‖ = 1 := by rw [norm_star]; exact hu.1
  have h2 : ‖star pq.2‖ = 1 := by rw [norm_star]; exact hu.2
  have hL : (frameLeftRightMulConj e z pq).IsInvertible := hinv.comp (leftRightMulCLM_isInvertible h1 h2)
  exact hBF.2 C N e U (K N) j z lam (frameLeftRightMulConj e z pq) (leftRightMulCLM (star pq.1) (star pq.2)) hlam hL
    (norm_leftRightMulCLM h1 h2) (hc.jetDensityInequalities N)

end BlowUpFamily
end MonopoleEquations
