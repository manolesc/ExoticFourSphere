import MonopoleEquations.WeightedAnalysis.WeightedL2BoundAwayFromOrigin
open scoped Topology ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
namespace PuncturedPlaneJetWeights

theorem integral_weightedNormIntegrand_away_from_origin_le_sum [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact WeightProperties] (W : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (k : ℕ) (p d : ℝ)
    (hpd : 0 < d ∨ (d = 0 ∧ p ≤ 0)) :
    ∃ C, ∀ (f : ℂ → W) (B : ℕ → ℝ), ContDiffOn ℝ ∞ f originComplement → (∀ j ≤ k, WeightedL2BoundAwayFromOrigin d j (B j) f) →
      IntegrableOn (weightedNormIntegrand p k fun x => √(coshWeight x) • f x) {z | 1 / 2 ≤ ‖z‖} ∧
      ∫ z in {z : ℂ | 1 / 2 ≤ ‖z‖}, weightedNormIntegrand p k (fun x => √(coshWeight x) • f x) z ≤
        C * ∑ j ∈ Finset.range (k + 1), B j := by
  obtain ⟨K, hK0, hK⟩ := exists_slowWeight_rpow_le_mul_exp p d hpd
  obtain ⟨C1, hC1⟩ := ((Fact.out : ScaledJetCalculus) W W W k).2.2.2.2.2.2 _ isWeight_sqrt_coshWeight
  set M := max C1 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨4 * K * M, fun f B hf hB => ?_⟩
  set S : Set ℂ := {z : ℂ | 1 / 2 ≤ ‖z‖}
  have hmeasS : MeasurableSet S := measurableSet_half_le_norm
  set g : ℂ → W := fun x => √(coshWeight x) • f x with hgdef
  have hg : ContDiffOn ℝ ∞ g originComplement := isWeight_sqrt_coshWeight.contDiffOn.smul hf
  set G : ℂ → ℝ := fun z => 4 * K * M * ∑ j ∈ Finset.range (k + 1), coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2
    with hGdef
  have hGi : IntegrableOn G S := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun j hj =>
      (hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1
  have hbd : ∀ z ∈ S, weightedNormIntegrand p k g z ≤ G z := by
    intro z hz
    have hz1 : 1 / 2 ≤ ‖z‖ := hz
    have hzO : z ∈ originComplement := half_le_norm_subset_puncturedPlane hz1
    have hWz := coshWeight_pos z
    have hl := lengthScale_pos z
    have hl2 : 1 / 4 ≤ lengthScale z ^ 2 := by nlinarith [half_le_lengthScale_of_half_le_norm z hz1]
    have hr0 : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (by linarith [one_le_slowWeight z]) _
    have hjg : 0 ≤ scaledJetNormSq k g z := scaledJetNormSq_nonneg _ _ _
    have e1 : scaledJetNormSq k g z ≤ M * coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j f z ^ 2 := by
      have a1 := (hC1 f hf z hzO).1
      rw [Real.sq_sqrt hWz.le] at a1
      have a2 := scaledJetNormSq_le_sum_sq_iteratedFDerivNorm k f z
      have hjf : 0 ≤ scaledJetNormSq k f z := scaledJetNormSq_nonneg _ _ _
      calc scaledJetNormSq k g z ≤ C1 * coshWeight z * scaledJetNormSq k f z := a1
        _ ≤ M * coshWeight z * scaledJetNormSq k f z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hWz.le) hjf
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
    have e2 : weightedNormIntegrand p k g z ≤ 4 * (slowWeight z ^ (2 * p) * scaledJetNormSq k g z) := by
      unfold weightedNormIntegrand
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hr0 hjg]
    have e3 : slowWeight z ^ (2 * p) * scaledJetNormSq k g z ≤
        (K * Real.exp (d * ‖z‖)) * (M * coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j f z ^ 2) :=
      mul_le_mul (hK z hz1) e1 hjg (by positivity)
    have e4 : 4 * ((K * Real.exp (d * ‖z‖)) * (M * coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j f z ^ 2)) = G z := by
      simp only [hGdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hmeas : AEStronglyMeasurable (weightedNormIntegrand p k g) (volume.restrict S) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hmeasS
    have hr : ContinuousOn slowWeight S := isWeight_slowWeight.contDiffOn.continuousOn.mono half_le_norm_subset_puncturedPlane
    have he : ContinuousOn lengthScale S := isWeight_lengthScale.contDiffOn.continuousOn.mono half_le_norm_subset_puncturedPlane
    have hj : ContinuousOn (scaledJetNormSq k g) S := (((Fact.out : ScaledJetCalculus) W W W k).1 g hg).1.mono half_le_norm_subset_puncturedPlane
    have hr' : ContinuousOn (fun z => slowWeight z ^ (2 * p)) S :=
      hr.rpow_const fun z _ => Or.inl (by linarith [one_le_slowWeight z])
    exact (hr'.mul hj).div (he.pow 2) fun z _ => (pow_pos (lengthScale_pos z) 2).ne'
  have hI : IntegrableOn (weightedNormIntegrand p k g) S := by
    refine Integrable.mono' hGi hmeas ?_
    filter_upwards [ae_restrict_mem hmeasS] with z hz
    have h0 : 0 ≤ weightedNormIntegrand p k g z := by
      unfold weightedNormIntegrand
      have := scaledJetNormSq_nonneg k g z
      have := Real.rpow_nonneg (by linarith [one_le_slowWeight z] : (0:ℝ) ≤ slowWeight z) (2 * p)
      have := lengthScale_pos z
      positivity
    rw [Real.norm_of_nonneg h0]; exact hbd z hz
  refine ⟨hI, ?_⟩
  calc ∫ z in S, weightedNormIntegrand p k g z ≤ ∫ z in S, G z := setIntegral_mono_on hI hGi hmeasS hbd
    _ = 4 * K * M * ∑ j ∈ Finset.range (k + 1), ∫ z in S, coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 := by
      rw [hGdef, integral_const_mul, integral_finsetSum]
      exact fun j hj => (hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1
    _ ≤ 4 * K * M * ∑ j ∈ Finset.range (k + 1), B j := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
      exact (hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2

end PuncturedPlaneJetWeights
end MonopoleEquations
