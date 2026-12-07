import MonopoleEquations.BubblingCompactness.FrameDerivativeIntegrationByParts
import MonopoleEquations.BubblingCompactness.FrameFormalAdjointDerivativeBound
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameIntegrationByParts

theorem abs_formalAdjointFrameDeriv_twice_le {e : Frame} {U : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn U) (hK : FrameBoundedOn e U 2 K)
    (i : Fin 4) {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U) {y : RealFourSpace}
    (hy : y ∈ U) :
    |formalAdjointFrameDeriv e i (formalAdjointFrameDeriv e i χ) y| ≤
      48 * (K ^ 2 + 1) * (|χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hK y hy).2 0 (by norm_num))
  have h1 := abs_formalAdjointFrameDeriv_le he hK i (contDiff_formalAdjointFrameDeriv he i hχ hχU) hy
  have h2 := abs_formalAdjointFrameDeriv_le he hK i hχ hy
  have h3 := norm_fderiv_formalAdjointFrameDeriv_le he hK i hχ hy
  have s0 := abs_nonneg (χ y)
  have s1 := norm_nonneg (fderiv ℝ χ y)
  have s2 := norm_nonneg (fderiv ℝ (fderiv ℝ χ) y)
  have h4 : 4 * K * (|formalAdjointFrameDeriv e i χ y| + ‖fderiv ℝ (formalAdjointFrameDeriv e i χ) y‖) ≤
      4 * K * (4 * K * (|χ y| + ‖fderiv ℝ χ y‖) +
        4 * K * (|χ y| + 2 * ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖)) :=
    mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)
  refine h1.trans (h4.trans ?_)
  nlinarith [mul_nonneg (sq_nonneg K) s0, mul_nonneg (sq_nonneg K) s1,
    mul_nonneg (sq_nonneg K) s2]

theorem eq_zero_of_not_mem_tsupport {χ : RealFourSpace → ℝ} {y : RealFourSpace} (hy : y ∉ tsupport χ) :
    |χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖ = 0 := by
  have h2 : y ∉ tsupport (fderiv ℝ χ) := fun h => hy (tsupport_fderiv_subset ℝ h)
  simp [image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy,
    fderiv_of_notMem_tsupport ℝ h2]

end FrameIntegrationByParts

open FrameIntegrationByParts in
theorem integralCutoffFrameSecondDerivBound : IntegralCutoffFrameSecondDerivBound := by
  intro K
  refine ⟨192 * (K ^ 2 + 1), by positivity, ?_⟩
  intro e U w χ M he hK hw hχ hχc hχU hM
  have hU := he.isOpen
  set S : RealFourSpace → ℝ := fun y => |χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖ with hS
  have hsplit : ∫ y, χ y * frameSumSecondDeriv e w y = ∑ i, ∫ y, formalAdjointFrameDeriv e i (formalAdjointFrameDeriv e i χ) y * w y := by
    have h : ∀ y, χ y * frameSumSecondDeriv e w y = ∑ i, χ y * e.directionalDeriv i (e.directionalDeriv i w) y := fun y => by
      simp [frameSumSecondDeriv, Finset.mul_sum]
    simp_rw [h]
    rw [integral_finsetSum _ (fun i _ =>
      show Integrable (fun y => χ y * e.directionalDeriv i (e.directionalDeriv i w) y) from integrable_of_continuousOn_of_tsupport_subset hU hχc hχU
      (hχ.continuous.continuousOn.mul (contDiffOn_directionalDeriv he i (contDiffOn_directionalDeriv he i hw)).continuousOn)
      fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_directionalDeriv_eq_integral_formalAdjoint_mul he i hχ hχc hχU (contDiffOn_directionalDeriv he i hw),
      integral_mul_directionalDeriv_eq_integral_formalAdjoint_mul he i (contDiff_formalAdjointFrameDeriv he i hχ hχU) (hχc.mono' ((subset_tsupport _).trans
        (tsupport_formalAdjointFrameDeriv_subset e i χ))) ((tsupport_formalAdjointFrameDeriv_subset e i χ).trans hχU) hw]
  rw [hsplit]
  have hSi : Integrable S := by
    have c2 : Continuous (fun y => fderiv ℝ (fderiv ℝ χ) y) :=
      (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hχ).2).2.continuous
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((continuous_abs.comp hχ.continuous).add
        (hχ.continuous_fderiv (by simp)).norm).add c2.norm
    · refine hχc.mono' fun y hy => ?_
      by_contra h
      exact hy (eq_zero_of_not_mem_tsupport h)
  have hpt : ∀ i y, ‖formalAdjointFrameDeriv e i (formalAdjointFrameDeriv e i χ) y * w y‖ ≤ 48 * (K ^ 2 + 1) * M * S y := by
    intro i y
    by_cases hy : y ∈ U
    · have hb := abs_formalAdjointFrameDeriv_twice_le he hK i hχ hχU hy
      have hw' := hM y hy
      have hS0 : 0 ≤ S y := by positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |formalAdjointFrameDeriv e i (formalAdjointFrameDeriv e i χ) y| * |w y| ≤ (48 * (K ^ 2 + 1) * S y) * M :=
            mul_le_mul hb hw' (abs_nonneg _) (by positivity)
        _ = 48 * (K ^ 2 + 1) * M * S y := by ring
    · have hy' : y ∉ tsupport χ := fun h => hy (hχU h)
      have h0 : formalAdjointFrameDeriv e i (formalAdjointFrameDeriv e i χ) y = 0 :=
        formalAdjointFrameDeriv_eq_zero_of_not_mem_tsupport e i fun h => hy' (tsupport_formalAdjointFrameDeriv_subset e i χ h)
      have hS0 : S y = 0 := eq_zero_of_not_mem_tsupport hy'
      simp [h0, hS0]
  calc |∑ i, ∫ y, formalAdjointFrameDeriv e i (formalAdjointFrameDeriv e i χ) y * w y| ≤ ∑ i, |∫ y, formalAdjointFrameDeriv e i (formalAdjointFrameDeriv e i χ) y * w y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∫ y, 48 * (K ^ 2 + 1) * M * S y := Finset.sum_le_sum fun i _ => by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hSi.const_mul _) (Eventually.of_forall (hpt i))
    _ = 192 * (K ^ 2 + 1) * M * ∫ y, S y := by
        rw [integral_const_mul]; simp; ring

instance instFactIntegralCutoffFrameSecondDerivBound : Fact IntegralCutoffFrameSecondDerivBound := ⟨integralCutoffFrameSecondDerivBound⟩

end MonopoleEquations
