import MonopoleEquations.WeightedAnalysis.DerivativeWeight
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace WeightedMollifierBound
open WeightedPuncturedPlane

theorem weightedNormSq_smul_mollify_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hA : FlatConvolutionProperties) (m : ℂ → ℝ) (p : ℝ) (k : ℕ) (hm : IsWeight m) :
    ∃ C, ∀ (K : Set ℂ) (ε : ℝ), 0 < ε → IsCompact K → cthickening ε K ⊆ originComplement →
      (∀ z ∈ cthickening ε K, ε ≤ lengthScale z / 8) → ∀ f : ℂ → W, IsSmoothSupportedIn K f →
        weightedNormSq p k (fun z => m z • mollify ε f z) ≤ C * weightedNormSq p k fun z => m z • f z := by
  obtain ⟨C1, hC1⟩ := (hJ W W W k).2.2.2.2.2.2 m hm
  have hjl1 := (hJ W W W k).1
  obtain ⟨D, hD0, hD⟩ := exists_derivWeight_le_mul_of_norm_sub_le hW hm p k
  have hall := hW.2.2.1
  obtain ⟨-, -, -, -, -, hWl, hWr, -⟩ := id hW
  have hr : ContinuousOn (fun z => slowWeight z ^ (2 * p)) originComplement :=
    hWr.contDiffOn.continuousOn.rpow_const fun z _ => Or.inl (by linarith [(hall z).2.2.1])
  set C1' := max C1 1 with hC1'
  have hC1'0 : 0 ≤ C1' := le_trans zero_le_one (le_max_right _ _)
  refine ⟨C1' * D * C1', ?_⟩
  intro K ε hε hK hKO hε8 f hf
  obtain ⟨hA1, -, hker, hkc, hk1⟩ := hA W ε hε K
  obtain ⟨hcs, -, hjen, -⟩ := hA1 f hf
  have hKO' : K ⊆ originComplement := (self_subset_cthickening K).trans hKO
  have hjlnn : ∀ (h : ℂ → W) z, 0 ≤ scaledJetNormSq k h z := fun h z => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hrp : ∀ z, 0 ≤ slowWeight z ^ (2 * p) := fun z => Real.rpow_nonneg (by linarith [(hall z).2.2.1]) _
  set H : ℕ → ℂ → ℝ := fun j w => derivWeight m p j w * ‖iteratedFDeriv ℝ j f w‖ ^ 2 with hH
  have hHi : ∀ j, Integrable (H j) := by
    intro j
    refine integrable_of_continuousOn_of_eq_zero_off_compact ((continuousOn_derivWeight hW hm p j).mul
      ((hf.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2).continuousOn) hK hKO' ?_
    intro z hz
    have : iteratedFDeriv ℝ j f z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => hz (hf.2.2 (tsupport_iteratedFDeriv_subset j h'))
    simp [hH, this]
  have hki : Integrable (mollifierKernel ε) := Integrable.of_integral_ne_zero (by rw [hk1]; exact one_ne_zero)
  obtain ⟨C0, hC0⟩ := hkc.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ε) fun y hy =>
      (hker y).2.2 (by rw [mem_closedBall, dist_zero_right] at hy; linarith))
  set G : ℕ → ℂ → ℝ := fun j z => ∫ y, mollifierKernel ε y * H j (z - y) with hG
  have hGc : ∀ j, Integrable (G j) ∧ ∫ z, G j z = ∫ z, H j z := fun j => by
    obtain ⟨h1, h2⟩ := integrable_and_integral_convolution_eq_mul hki (hHi j)
    exact ⟨h1, by rw [hG]; simp only; rw [h2, hk1, one_mul]⟩
  have hpt : ∀ j ≤ k, ∀ z, derivWeight m p j z * ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 ≤ D * G j z := by
    intro j hj z
    have hint : Integrable (fun y => D * (mollifierKernel ε y * H j (z - y))) :=
      (((hHi j).comp_sub_left z).bdd_mul hkc.aestronglyMeasurable (ae_of_all _ hC0)).const_mul D
    calc derivWeight m p j z * ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2
        ≤ derivWeight m p j z * ∫ y, mollifierKernel ε y * ‖iteratedFDeriv ℝ j f (z - y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hjen j z) (derivWeight_nonneg hW m p j z)
      _ = ∫ y, derivWeight m p j z * (mollifierKernel ε y * ‖iteratedFDeriv ℝ j f (z - y)‖ ^ 2) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ y, D * (mollifierKernel ε y * H j (z - y)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hint (ae_of_all _ fun y => ?_)
          · have := (hker y).1; have := derivWeight_nonneg hW m p j z; positivity
          · by_cases hky : mollifierKernel ε y = 0
            · simp [hky]
            by_cases hd : iteratedFDeriv ℝ j f (z - y) = 0
            · simp [hH, hd]
            have hy : ‖y‖ < ε := by
              by_contra h; exact hky ((hker y).2.2 (not_lt.mp h))
            have hzyK : z - y ∈ K := hf.2.2 (tsupport_iteratedFDeriv_subset j (subset_tsupport _ hd))
            have hzc : z ∈ cthickening ε K :=
              mem_cthickening_of_dist_le z (z - y) ε K hzyK (by rw [dist_eq_norm]; simp; linarith)
            have hzO := hKO hzc
            have h8 := hε8 z hzc
            have hc := hD j hj z hzO (z - y) (by simp; linarith)
            have hk0 := (hker y).1
            calc derivWeight m p j z * (mollifierKernel ε y * ‖iteratedFDeriv ℝ j f (z - y)‖ ^ 2)
                ≤ (D * derivWeight m p j (z - y)) * (mollifierKernel ε y * ‖iteratedFDeriv ℝ j f (z - y)‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hc (by positivity)
              _ = D * (mollifierKernel ε y * H j (z - y)) := by simp only [hH]; ring
      _ = D * G j z := integral_const_mul _ _
  have hsmf : ContDiffOn ℝ ∞ (fun w => m w • f w) originComplement := hm.contDiffOn.smul hf.1.contDiffOn
  have hL : ∀ z ∈ originComplement, weightedNormIntegrand p k (fun w => m w • mollify ε f w) z ≤
      C1' * D * ∑ j ∈ Finset.range (k + 1), G j z := by
    intro z hz
    have h1 := (hC1 (mollify ε f) hcs.1.contDiffOn z hz).1
    have h2 : scaledJetNormSq k (fun w => m w • mollify ε f w) z ≤ C1' * (m z ^ 2 * scaledJetNormSq k (mollify ε f) z) := by
      rw [← mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sq_nonneg _)) (hjlnn _ _))
    have hlz := (hall z).1
    calc weightedNormIntegrand p k (fun w => m w • mollify ε f w) z
        = slowWeight z ^ (2 * p) * scaledJetNormSq k (fun w => m w • mollify ε f w) z / lengthScale z ^ 2 := rfl
      _ ≤ slowWeight z ^ (2 * p) * (C1' * (m z ^ 2 * scaledJetNormSq k (mollify ε f) z)) / lengthScale z ^ 2 := by
          have := hrp z; gcongr
      _ = C1' * (slowWeight z ^ (2 * p) * (m z ^ 2 * scaledJetNormSq k (mollify ε f) z) / lengthScale z ^ 2) := by ring
      _ = C1' * ∑ j ∈ Finset.range (k + 1), derivWeight m p j z * ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 := by
          rw [slowWeight_rpow_mul_scaledJetNormSq_div_eq_sum]
      _ ≤ C1' * ∑ j ∈ Finset.range (k + 1), D * G j z := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j hj => hpt j (by simp at hj; omega) z) hC1'0
      _ = C1' * D * ∑ j ∈ Finset.range (k + 1), G j z := by rw [← Finset.mul_sum]; ring
  have hR : ∀ z ∈ originComplement, ∑ j ∈ Finset.range (k + 1), H j z ≤ C1' * weightedNormIntegrand p k (fun w => m w • f w) z := by
    intro z hz
    have h1 := (hC1 f hf.1.contDiffOn z hz).2
    have h2 : m z ^ 2 * scaledJetNormSq k f z ≤ C1' * scaledJetNormSq k (fun w => m w • f w) z :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hjlnn _ _))
    have hlz := (hall z).1
    calc ∑ j ∈ Finset.range (k + 1), H j z = slowWeight z ^ (2 * p) * (m z ^ 2 * scaledJetNormSq k f z) / lengthScale z ^ 2 := by
          rw [slowWeight_rpow_mul_scaledJetNormSq_div_eq_sum]
      _ ≤ slowWeight z ^ (2 * p) * (C1' * scaledJetNormSq k (fun w => m w • f w) z) / lengthScale z ^ 2 := by
          have := hrp z; gcongr
      _ = C1' * weightedNormIntegrand p k (fun w => m w • f w) z := by unfold weightedNormIntegrand; ring
  have hwdi : Integrable (weightedNormIntegrand p k (fun w => m w • f w)) := by
    refine integrable_of_continuousOn_of_eq_zero_off_compact ?_ hK hKO' ?_
    · show ContinuousOn (fun z => slowWeight z ^ (2 * p) * scaledJetNormSq k (fun w => m w • f w) z / lengthScale z ^ 2) originComplement
      exact (hr.mul (hjl1 _ hsmf).1).div (hWl.contDiffOn.continuousOn.pow 2)
        fun z _ => pow_ne_zero _ (hall z).1.ne'
    · intro z hz
      simp only [weightedNormIntegrand]
      rw [scaledJetNormSq_eq_zero_of_not_mem_tsupport k _ z (fun h => hz (hf.2.2 (tsupport_smul_subset_right _ _ h)))]
      simp
  have hGs : Integrable (fun z => C1' * D * ∑ j ∈ Finset.range (k + 1), G j z) :=
    (integrable_finsetSum _ fun j _ => (hGc j).1).const_mul _
  unfold weightedNormSq
  calc ∫ z, weightedNormIntegrand p k (fun w => m w • mollify ε f w) z
      ≤ ∫ z, C1' * D * ∑ j ∈ Finset.range (k + 1), G j z := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hGs (ae_mem_puncturedPlane.mono hL)
        have := hrp z; have := hjlnn (fun w => m w • mollify ε f w) z
        unfold weightedNormIntegrand; positivity
    _ = C1' * D * ∑ j ∈ Finset.range (k + 1), ∫ z, H j z := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hGc j).1]
        simp only [(hGc _).2]
    _ = C1' * D * ∫ z, ∑ j ∈ Finset.range (k + 1), H j z := by
        rw [integral_finsetSum _ fun j _ => hHi j]
    _ ≤ C1' * D * ∫ z, C1' * weightedNormIntegrand p k (fun w => m w • f w) z := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_finsetSum _ fun j _ => hHi j)
          (hwdi.const_mul _) (ae_mem_puncturedPlane.mono hR)) (by positivity)
    _ = C1' * D * C1' * ∫ z, weightedNormIntegrand p k (fun w => m w • f w) z := by rw [integral_const_mul]; ring

end WeightedMollifierBound

theorem mollifierWeightedBound_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact FlatConvolutionProperties] : MollifierWeightedBound :=
  fun _ _ _ _ m p k hm => WeightedMollifierBound.weightedNormSq_smul_mollify_le Fact.out Fact.out Fact.out m p k hm

instance instFactUniformConvergence [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact FlatConvolutionProperties] :
    Fact MollifierWeightedBound := ⟨mollifierWeightedBound_holds⟩

end MonopoleEquations
