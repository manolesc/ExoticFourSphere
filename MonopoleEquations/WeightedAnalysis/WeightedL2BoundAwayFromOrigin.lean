import MonopoleEquations.WeightedAnalysis.PuncturedPlaneWeightMeasurability
open scoped Topology ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
namespace PuncturedPlaneJetWeights

theorem sq_iteratedFDerivNorm_le_four_pow_mul_scaledJetNormSq [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (k : ℕ)
    (z : ℂ) (hz : 1 / 2 ≤ ‖z‖) : iteratedFDerivNorm k f z ^ 2 ≤ 4 ^ k * scaledJetNormSq k f z := by
  have e1 := sq_lengthScale_pow_mul_le_scaledJetNormSq f z (le_refl k)
  have hD : 0 ≤ iteratedFDerivNorm k f z := norm_nonneg _
  have hh : ((1 : ℝ) / 2) ^ k ≤ lengthScale z ^ k := pow_le_pow_left₀ (by norm_num) (half_le_lengthScale_of_half_le_norm z hz) k
  have e2 : (((1 : ℝ) / 2) ^ k * iteratedFDerivNorm k f z) ^ 2 ≤ (lengthScale z ^ k * iteratedFDerivNorm k f z) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh hD) 2
  have e3 : (4 : ℝ) ^ k * (((1 : ℝ) / 2) ^ k * iteratedFDerivNorm k f z) ^ 2 = iteratedFDerivNorm k f z ^ 2 := by
    rw [mul_pow, ← mul_assoc, ← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
  rw [← e3]
  exact mul_le_mul_of_nonneg_left (e2.trans e1) (by positivity)

theorem exists_weightedL2BoundAwayFromOrigin_of_isRapidlyDecaying [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (k : ℕ) :
    ∀ f : ℂ → W, IsRapidlyDecaying (fun x => √(coshWeight x) • (1 - diskCutoff (2 * x)) • f x) → ContDiffOn ℝ ∞ f originComplement →
      ∃ C, WeightedL2BoundAwayFromOrigin 0 k C f := by
  intro f hR hf
  set h : ℂ → W := fun x => √(coshWeight x) • (1 - diskCutoff (2 * x)) • f x with hhdef
  have hT : IsScaledDerivBounded (-2) h := hR (-2)
  have hI : Integrable (weightedNormIntegrand 0 k h) :=
    (((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 (-2) h hT).2.2.2.2 0 k (by norm_num)
  obtain ⟨C1, hC1⟩ := ((Fact.out : ScaledJetCalculus) W W W k).2.2.2.2.2.2 _ isWeight_inv_sqrt_coshWeight
  set M := max C1 0
  have hM : 0 ≤ M := le_max_right _ _
  set S : Set ℂ := {z : ℂ | 1 / 2 ≤ ‖z‖}
  have hmeasS : MeasurableSet S := measurableSet_half_le_norm
  have hsph : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.sphere (0 : ℂ) (1 / 2) :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 (1 / 2))
  have hint : IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k f z ^ 2) S := by
    refine Integrable.mono' ((hI.integrableOn (s := S)).const_mul (4 ^ k * M)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ hmeasS
      have hW : Continuous coshWeight := by
        show Continuous fun z : ℂ => Real.cosh z.re * Real.cosh z.im
        fun_prop
      have hD : ContinuousOn (fun z => iteratedFDerivNorm k f z) S := (continuousOn_iteratedFDerivNorm hf k).mono half_le_norm_subset_puncturedPlane
      fun_prop
    · filter_upwards [ae_restrict_mem hmeasS, ae_restrict_of_ae hsph] with z hzS hzs
      have hz1 : 1 / 2 ≤ ‖z‖ := hzS
      have hz2 : ‖z‖ ≠ 1 / 2 := by simpa using hzs
      have hz3 : 1 / 2 < ‖z‖ := lt_of_le_of_ne hz1 (Ne.symm hz2)
      have hzO : z ∈ originComplement := half_le_norm_subset_puncturedPlane hz1
      have hWz := coshWeight_pos z
      have heq : f =ᶠ[𝓝 z] fun w => (√(coshWeight w))⁻¹ • h w := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz3] with w hw
        have hw' : 1 / 2 ≤ ‖w‖ := le_of_lt hw
        have hs : √(coshWeight w) ≠ 0 := (Real.sqrt_pos.mpr (coshWeight_pos w)).ne'
        simp only [hhdef, smul_smul, cutoff_two_mul_eq_zero_of_half_le_norm w hw', sub_zero, mul_one, inv_mul_cancel₀ hs, one_smul]
      have hjl : scaledJetNormSq k f z = scaledJetNormSq k (fun w => (√(coshWeight w))⁻¹ • h w) z :=
        ((Fact.out : ScaledJetCalculus) W W W k).2.1 f _ z heq
      have e1 := (hC1 h hT.contDiffOn z hzO).1
      have hm : ((√(coshWeight z))⁻¹) ^ 2 * coshWeight z = 1 := by
        rw [inv_pow, Real.sq_sqrt hWz.le, inv_mul_cancel₀ hWz.ne']
      have hjh : 0 ≤ scaledJetNormSq k h z := scaledJetNormSq_nonneg _ _ _
      have e2 : coshWeight z * scaledJetNormSq k f z ≤ M * scaledJetNormSq k h z := by
        rw [hjl]
        calc coshWeight z * scaledJetNormSq k (fun w => (√(coshWeight w))⁻¹ • h w) z ≤ coshWeight z * (C1 * ((√(coshWeight z))⁻¹) ^ 2 * scaledJetNormSq k h z) :=
              mul_le_mul_of_nonneg_left e1 hWz.le
          _ = C1 * (((√(coshWeight z))⁻¹) ^ 2 * coshWeight z) * scaledJetNormSq k h z := by ring
          _ = C1 * scaledJetNormSq k h z := by rw [hm, mul_one]
          _ ≤ M * scaledJetNormSq k h z := mul_le_mul_of_nonneg_right (le_max_left _ _) hjh
      have e3 : scaledJetNormSq k h z ≤ weightedNormIntegrand 0 k h z := by
        unfold weightedNormIntegrand
        rw [mul_zero, Real.rpow_zero, one_mul]
        have hl := lengthScale_pos z
        rw [le_div_iff₀ (by positivity)]
        have : lengthScale z ^ 2 ≤ 1 := pow_le_one₀ hl.le (lengthScale_le_one z)
        exact mul_le_of_le_one_right hjh this
      have e4 := sq_iteratedFDerivNorm_le_four_pow_mul_scaledJetNormSq f k z hz1
      have hF : 0 ≤ coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k f z ^ 2 := by positivity
      rw [Real.norm_of_nonneg hF, zero_mul, Real.exp_zero, mul_one]
      calc coshWeight z * iteratedFDerivNorm k f z ^ 2 ≤ coshWeight z * (4 ^ k * scaledJetNormSq k f z) := mul_le_mul_of_nonneg_left e4 hWz.le
        _ = 4 ^ k * (coshWeight z * scaledJetNormSq k f z) := by ring
        _ ≤ 4 ^ k * (M * scaledJetNormSq k h z) := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ ≤ 4 ^ k * (M * weightedNormIntegrand 0 k h z) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left e3 hM) (by positivity)
        _ = 4 ^ k * M * weightedNormIntegrand 0 k h z := by ring
  exact ⟨_, hint, le_rfl⟩

end PuncturedPlaneJetWeights
end MonopoleEquations
