import MonopoleEquations.ExponentialDecay.NormalizedMetricFrameScales
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

theorem exists_bound_iteratedFDeriv_normalizedMetricFrameScales (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (z₀ : ℂ) (i : Fin 4) (y : RealFourSpace), |y 0 - z₀.re| ≤ 6 →
    |y 2 - z₀.im| ≤ 6 → ‖iteratedFDeriv ℝ j (normalizedMetricFrameScales z₀ i) y‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDeriv_cosh_div_cosh_coord j
  refine ⟨max 1 M, le_max_of_le_left zero_le_one, fun z₀ i y h0 h2 => ?_⟩
  have hconst : ‖iteratedFDeriv ℝ j (fun _ : RealFourSpace => (1 : ℝ)) y‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_const_of_ne hj.ne']; simp
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, normalizedMetricFrameScales_zero]; exact hconst.trans (le_max_left _ _)
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, normalizedMetricFrameScales_one]; exact (hM _ 0 y h0).trans (le_max_right _ _)
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, normalizedMetricFrameScales_two]; exact hconst.trans (le_max_left _ _)
  · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl, normalizedMetricFrameScales_three]; exact (hM _ 2 y h2).trans (le_max_right _ _)

theorem normalizedMetricFrameScales_inv_le (z₀ : ℂ) (i : Fin 4) (y : RealFourSpace) (h0 : |y 0 - z₀.re| ≤ 6) (h2 : |y 2 - z₀.im| ≤ 6) :
    |(normalizedMetricFrameScales z₀ i y)⁻¹| ≤ Real.exp 6 := by
  have h1 : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, normalizedMetricFrameScales_zero]; simpa using h1
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, normalizedMetricFrameScales_one]
    simp only [inv_div]
    rw [abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
    exact cosh_div_cosh_le_exp_six _ _ (by rwa [abs_sub_comm])
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, normalizedMetricFrameScales_two]; simpa using h1
  · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl, normalizedMetricFrameScales_three]
    simp only [inv_div]
    rw [abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
    exact cosh_div_cosh_le_exp_six _ _ (by rwa [abs_sub_comm])

theorem abs_coord_sub_le_of_mem_preimage_ball {z₀ : ℂ} {y : RealFourSpace} (hy : y ∈ planeComplexCoord ⁻¹' ball z₀ 5) :
    |y 0 - z₀.re| ≤ 6 ∧ |y 2 - z₀.im| ≤ 6 := by
  have hy' : ‖planeComplexCoord y - z₀‖ < 5 := by simpa [dist_eq_norm] using hy
  have a1 : |y 0 - z₀.re| ≤ ‖planeComplexCoord y - z₀‖ := Complex.abs_re_le_norm (planeComplexCoord y - z₀)
  have a2 : |y 2 - z₀.im| ≤ ‖planeComplexCoord y - z₀‖ := Complex.abs_im_le_norm (planeComplexCoord y - z₀)
  constructor <;> linarith

theorem exists_frameBoundedOn_normalized : ∃ Kf : ℝ, 1 ≤ Kf ∧ ∀ z₀ : ℂ, FrameBoundedOn (normalizedHyperbolicProductMetric z₀).orthonormalFrame (planeComplexCoord ⁻¹' ball z₀ 5) 6 Kf := by
  choose M hM0 hM using exists_bound_iteratedFDeriv_normalizedMetricFrameScales
  set Se := ∑ i : Fin 4, ‖diagonalCLM (Pi.single i 1)‖ with hSe
  set Sf := ∑ i : Fin 4, ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (diagonalCLM (Pi.single i 1))‖ with hSf
  set Ms := ∑ j ∈ Finset.range 7, M j with hMs
  have hSe0 : 0 ≤ Se := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSf0 : 0 ≤ Sf := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMs0 : 0 ≤ Ms := Finset.sum_nonneg fun j _ => hM0 j
  refine ⟨1 + Real.exp 6 * Se + Sf * Ms, by nlinarith [Real.exp_pos 6], fun z₀ y hy => ?_⟩
  obtain ⟨h0, h2⟩ := abs_coord_sub_le_of_mem_preimage_ball hy
  constructor
  · rw [coframe_orthonormalFrame_normalized_eq]
    refine (norm_diagonalCLM_le _).trans ?_
    have : ∑ i : Fin 4, |(normalizedMetricFrameScales z₀ i y)⁻¹| * ‖diagonalCLM (Pi.single i 1)‖ ≤ Real.exp 6 * Se := by
      rw [hSe, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (normalizedMetricFrameScales_inv_le z₀ i y h0 h2) (norm_nonneg _)
    nlinarith [mul_nonneg hSf0 hMs0]
  · intro j hj
    have hcd : ∀ i : Fin 4, ContDiffAt ℝ j (normalizedMetricFrameScales z₀ i) y := fun i =>
      ((contDiff_normalizedMetricFrameScales z₀ i).contDiffAt).of_le (by exact_mod_cast le_top)
    rw [orthonormalFrame_normalized_eq_sum, iteratedFDeriv_sum_apply (u := Finset.univ)
      (f := fun i y => normalizedMetricFrameScales z₀ i y • diagonalCLM (Pi.single i 1))
      (fun i _ => ((hcd i).smul contDiffAt_const :
        ContDiffAt ℝ j (fun y => normalizedMetricFrameScales z₀ i y • diagonalCLM (Pi.single i 1)) y))]
    refine (norm_sum_le _ _).trans ?_
    have hi : ∀ i : Fin 4, ‖iteratedFDeriv ℝ j (fun y => normalizedMetricFrameScales z₀ i y • diagonalCLM (Pi.single i 1)) y‖ ≤
        ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (diagonalCLM (Pi.single i 1))‖ * M j := fun i => by
      rw [iteratedFDeriv_smul_const_apply (hcd i)]
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM j z₀ i y h0 h2) (norm_nonneg _))
    have hj' : M j ≤ Ms := Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_range.mpr (by omega))
    calc ∑ i : Fin 4, ‖iteratedFDeriv ℝ j (fun y => normalizedMetricFrameScales z₀ i y • diagonalCLM (Pi.single i 1)) y‖
        ≤ ∑ i : Fin 4, ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (diagonalCLM (Pi.single i 1))‖ * M j :=
          Finset.sum_le_sum fun i _ => hi i
      _ = Sf * M j := by rw [hSf, Finset.sum_mul]
      _ ≤ Sf * Ms := mul_le_mul_of_nonneg_left hj' hSf0
      _ ≤ 1 + Real.exp 6 * Se + Sf * Ms := by nlinarith [Real.exp_pos 6]

end PolynomialPerturbationJets
end MonopoleEquations
