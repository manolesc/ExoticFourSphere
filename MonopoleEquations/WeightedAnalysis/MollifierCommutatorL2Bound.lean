import MonopoleEquations.WeightedAnalysis.MollifyCommutator
open scoped Topology ContDiff RealInnerProductSpace
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace PlanarMollifierCommutator
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem integral_mollify (hCv : FlatConvolutionProperties) {ε : ℝ} (hε : 0 < ε) (F : ℂ → ℝ) (hFs : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) : ∫ z, mollify ε F z = ∫ z, F z := by
  obtain ⟨hkc, hkcs, -, -, hk1⟩ := mollifierKernel_properties hCv hε
  have : mollify ε F = convolution (mollifierKernel ε) F (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext z; simp [mollify, convolution]
  rw [this, integral_convolution (f := mollifierKernel ε) (g := F) (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (ν := volume) (hkc.integrable_of_hasCompactSupport hkcs)
    (hFs.continuous.integrable_of_hasCompactSupport hFc)]
  simp [hk1]

theorem integral_sq_norm_mollifyCommutator_le (hCv : FlatConvolutionProperties) (A : ℂ → W →L[ℝ] W') (hAs : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A) :
    ∃ C, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ f : ℂ → W, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, ‖mollifyCommutator ε A f z‖ ^ 2 ≤ ε ^ 2 * C * ∫ z, ‖f z‖ ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_sub_le_mul_norm_sub A hAs hAc
  refine ⟨L ^ 2, sq_nonneg _, fun ε hε f hf hc => ?_⟩
  obtain ⟨hkc, hkcs, hk0, hkz, -⟩ := mollifierKernel_properties hCv hε
  set F : ℂ → ℝ := fun w => ‖f w‖ ^ 2 with hF
  have hFs : ContDiff ℝ ∞ F := by
    have : F = fun w => ⟪f w, f w⟫ := by funext w; simp [F, real_inner_self_eq_norm_sq]
    rw [this]; exact hf.inner ℝ hf
  have hFc : HasCompactSupport F := hc.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)
  have hcvF := contDiff_mollify_and_hasCompactSupport hCv hε F hFs hFc
  have ptw : ∀ z, ‖mollifyCommutator ε A f z‖ ^ 2 ≤ ε ^ 2 * L ^ 2 * mollify ε F z := by
    intro z
    rw [mollifyCommutator_eq_mollify_sub hCv hε A hAs f hf hc z]
    set Ψ : ℂ → W' := fun w => A z (f w) - A w (f w) with hΨ
    have hΨs : ContDiff ℝ ∞ Ψ := ((A z).contDiff.comp hf).sub (contDiff_apply_and_hasCompactSupport A hAs f hf hc).1
    have hΨc : HasCompactSupport Ψ :=
      (hc.comp_left (g := A z) (map_zero _)).sub (contDiff_apply_and_hasCompactSupport A hAs f hf hc).2
    have hit := ((hCv W' ε hε univ).1 Ψ (isSmoothSupportedIn_univ hΨs hΨc)).2.2.1 0 z
    simp only [norm_iteratedFDeriv_zero] at hit
    refine hit.trans ?_
    have hint : Integrable (fun y => mollifierKernel ε y * (ε ^ 2 * L ^ 2 * F (z - y))) := by
      refine (hkc.mul (continuous_const.mul (hFs.continuous.comp
        (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport ?_
      exact hkcs.mul_right
    have pt : ∀ y, mollifierKernel ε y * ‖Ψ (z - y)‖ ^ 2 ≤ mollifierKernel ε y * (ε ^ 2 * L ^ 2 * F (z - y)) := by
      intro y
      by_cases hy : ε ≤ ‖y‖
      · simp [hkz y hy]
      rw [not_le] at hy
      apply mul_le_mul_of_nonneg_left _ (hk0 y)
      have e : Ψ (z - y) = (A z - A (z - y)) (f (z - y)) := by simp [Ψ]
      have h1 : ‖Ψ (z - y)‖ ≤ L * ε * ‖f (z - y)‖ := by
        rw [e]
        calc _ ≤ ‖A z - A (z - y)‖ * ‖f (z - y)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (L * ε) * ‖f (z - y)‖ := by
            gcongr
            calc ‖A z - A (z - y)‖ ≤ L * ‖z - (z - y)‖ := hL _ _
              _ ≤ L * ε := by gcongr; simpa using hy.le
      have h0 := norm_nonneg (Ψ (z - y))
      calc ‖Ψ (z - y)‖ ^ 2 ≤ (L * ε * ‖f (z - y)‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = ε ^ 2 * L ^ 2 * F (z - y) := by simp only [F]; ring
    calc ∫ y, mollifierKernel ε y * ‖Ψ (z - y)‖ ^ 2 ≤ ∫ y, mollifierKernel ε y * (ε ^ 2 * L ^ 2 * F (z - y)) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hk0 y) (sq_nonneg _)) hint
            (ae_of_all _ pt)
      _ = ε ^ 2 * L ^ 2 * mollify ε F z := by
          rw [mollify, ← integral_const_mul]
          congr 1; funext y; rw [smul_eq_mul]; ring
  calc ∫ z, ‖mollifyCommutator ε A f z‖ ^ 2 ≤ ∫ z, ε ^ 2 * L ^ 2 * mollify ε F z :=
        integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
          ((hcvF.1.continuous.integrable_of_hasCompactSupport hcvF.2).const_mul _) (ae_of_all _ ptw)
    _ = ε ^ 2 * L ^ 2 * ∫ z, ‖f z‖ ^ 2 := by rw [integral_const_mul, integral_mollify hCv hε F hFs hFc]

theorem sumSqNormIteratedFDeriv_nonneg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℂ → V) (n : ℕ) : 0 ≤ sumSqNormIteratedFDeriv g n :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun z => sq_nonneg _

theorem sumSqNormIteratedFDeriv_mono {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℂ → V) {n n' : ℕ} (h : n ≤ n') :
    sumSqNormIteratedFDeriv g n ≤ sumSqNormIteratedFDeriv g n' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun i _ _ => integral_nonneg fun z => sq_nonneg _

theorem sumSqNormIteratedFDeriv_fderiv_apply_le (f : ℂ → W) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℂ) (hv : ‖v‖ = 1) (j : ℕ) :
    sumSqNormIteratedFDeriv (fun y => fderiv ℝ f y v) j ≤ sumSqNormIteratedFDeriv f (j + 1) := by
  unfold sumSqNormIteratedFDeriv
  rw [Finset.sum_range_succ' (fun i => ∫ z, ‖iteratedFDeriv ℝ i f z‖ ^ 2) (j + 1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_) (integral_nonneg fun z => sq_nonneg _)
  refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (integrable_sq_norm_iteratedFDeriv f hf hc (i + 1))
    (ae_of_all _ fun z => ?_)
  have := norm_iteratedFDeriv_fderiv_apply_le f hf i z v
  rw [hv, mul_one] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

end
end PlanarMollifierCommutator
end MonopoleEquations
