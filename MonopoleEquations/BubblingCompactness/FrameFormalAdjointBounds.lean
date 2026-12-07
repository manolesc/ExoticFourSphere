import MonopoleEquations.BubblingCompactness.FrameFormalAdjointDerivative
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameIntegrationByParts

theorem norm_iteratedFDeriv_frameCoord_le {e : Frame} {U : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn U) (hK : FrameBoundedOn e U 2 K)
    (i a : Fin 4) {y : RealFourSpace} (hy : y ∈ U) {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j (frameCoord e i a) y‖ ≤ K := by
  rw [frameCoord_eq]
  have hc : ContDiffAt ℝ ∞ e y := he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hy)
  calc _ ≤ ‖applyBasisCoordCLM i a‖ * ‖iteratedFDeriv ℝ j e y‖ :=
        (applyBasisCoordCLM i a).norm_iteratedFDeriv_comp_left hc (by exact_mod_cast le_top)
    _ ≤ 1 * ‖iteratedFDeriv ℝ j e y‖ := by gcongr; exact norm_applyBasisCoordCLM_le i a
    _ ≤ K := by rw [one_mul]; exact (hK y hy).2 j hj

theorem norm_iteratedFDeriv_mul_le_of_contDiffOn {U : Set RealFourSpace} {f g : RealFourSpace → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {y : RealFourSpace} (hy : y ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) y‖ ≤ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ‖iteratedFDeriv ℝ k f y‖ * ‖iteratedFDeriv ℝ (n - k) g y‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hy (n := n)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n hU hy] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [iteratedFDerivWithin_of_isOpen k hU hy, iteratedFDerivWithin_of_isOpen (n - k) hU hy]

theorem norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv (f : RealFourSpace → ℝ) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ 2 f y‖ = ‖fderiv ℝ (fderiv ℝ f) y‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem norm_fderiv_mulFrameCoord_le {e : Frame} {U : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn U) (hK : FrameBoundedOn e U 2 K)
    (i a : Fin 4) {f : RealFourSpace → ℝ} (hf : ContDiff ℝ ∞ f) {y : RealFourSpace} (hy : y ∈ U) :
    ‖fderiv ℝ (mulFrameCoord e i a f) y‖ ≤ K * (|f y| + ‖fderiv ℝ f y‖) := by
  show ‖fderiv ℝ (fun z => f z * frameCoord e i a z) y‖ ≤ _
  have h := norm_iteratedFDeriv_mul_le_of_contDiffOn he.isOpen hf.contDiffOn (contDiffOn_frameCoord he i a) hy 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, zero_add,
    Nat.sub_zero, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
    Real.norm_eq_abs] at h
  have c0 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 0) (by norm_num)
  have c1 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 1) (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at c0
  rw [norm_iteratedFDeriv_one] at c1
  have := abs_nonneg (f y); have := norm_nonneg (fderiv ℝ f y)
  have c0' := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 1 - 1) (by norm_num)
  refine h.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left c1 (abs_nonneg (f y)),
    mul_le_mul_of_nonneg_left c0' (norm_nonneg (fderiv ℝ f y))]

theorem norm_iteratedFDeriv_two_mulFrameCoord_le {e : Frame} {U : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn U) (hK : FrameBoundedOn e U 2 K)
    (i a : Fin 4) {f : RealFourSpace → ℝ} (hf : ContDiff ℝ ∞ f) {y : RealFourSpace} (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ 2 (mulFrameCoord e i a f) y‖ ≤
      K * (|f y| + 2 * ‖fderiv ℝ f y‖ + ‖fderiv ℝ (fderiv ℝ f) y‖) := by
  have h := norm_iteratedFDeriv_mul_le_of_contDiffOn he.isOpen hf.contDiffOn (contDiffOn_frameCoord he i a) hy 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv] at h
  have c0 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 0) (by norm_num)
  have c1 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 1) (by norm_num)
  have c2 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 2) (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at c0
  rw [norm_iteratedFDeriv_one] at c1
  unfold mulFrameCoord
  rw [norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]
  have d0 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 2 - 2) (by norm_num)
  have d1 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 2 - 1) (by norm_num)
  have d2 := norm_iteratedFDeriv_frameCoord_le he hK i a hy (j := 2 - 0) (by norm_num)
  refine h.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left d2 (abs_nonneg (f y)),
    mul_le_mul_of_nonneg_left d1 (norm_nonneg (fderiv ℝ f y)),
    mul_le_mul_of_nonneg_left d0 (norm_nonneg (fderiv ℝ (fderiv ℝ f) y))]

theorem abs_formalAdjointFrameDeriv_le {e : Frame} {U : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn U) (hK : FrameBoundedOn e U 2 K)
    (i : Fin 4) {f : RealFourSpace → ℝ} (hf : ContDiff ℝ ∞ f) {y : RealFourSpace} (hy : y ∈ U) :
    |formalAdjointFrameDeriv e i f y| ≤ 4 * K * (|f y| + ‖fderiv ℝ f y‖) := by
  unfold formalAdjointFrameDeriv
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ a ∈ (Finset.univ : Finset (Fin 4)),
      |fderiv ℝ (mulFrameCoord e i a f) y (stdBasisVector a)| ≤ K * (|f y| + ‖fderiv ℝ f y‖) := fun a _ => by
    calc |fderiv ℝ (mulFrameCoord e i a f) y (stdBasisVector a)| ≤ ‖fderiv ℝ (mulFrameCoord e i a f) y‖ * ‖stdBasisVector a‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (mulFrameCoord e i a f) y‖ := by simp [stdBasisVector]
      _ ≤ _ := norm_fderiv_mulFrameCoord_le he hK i a hf hy
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp; ring

end FrameIntegrationByParts
end MonopoleEquations
