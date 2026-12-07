import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
import MonopoleEquations.ChartVolumeGradientBounds.StripHeightEstimates
import MonopoleEquations.ChartVolumeGradientBounds.StripHeightParameterInequalities
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace WeightChoice
open MonopoleEquations.StripHeightEstimates

theorem smoothTransition_nonneg_and_le_one (t : ℝ) : 0 ≤ Real.smoothTransition t ∧ Real.smoothTransition t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem schedule_le_foldValue (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (s t : ℝ) : a.schedule s t ≤ a.foldValue s := by
  have hd : 1 ≤ a.deformationTime := ok.baseGeometry.threshold_margin_bounds.1
  obtain ⟨⟨hσ1, hσ2⟩, -⟩ := ok.mem_Icc_and_periodScale_eq_inv
  have w1 := smoothTransition_nonneg_and_le_one (6 * s - 1 + 1)
  have w2 := smoothTransition_nonneg_and_le_one (6 * s - 2 + 1)
  have w5 := smoothTransition_nonneg_and_le_one (6 * s - 5 + 1)
  have hsst : 0 ≤ a.deformationSchedule s := by
    unfold DeformationData.deformationSchedule staggeredStep
    refine add_nonneg (add_nonneg (mul_nonneg (by linarith) w1.1) (mul_nonneg (by linarith) w2.1))
      (mul_nonneg (by linarith) w5.1)
  have hj : a.lowerScaleCutoff t ≤ 1 := (smoothTransition_nonneg_and_le_one _).2
  have hk : a.upperScaleCutoff t ≤ 1 := (smoothTransition_nonneg_and_le_one _).2
  have h1 : 0 ≤ a.deformationTime * (1 - staggeredStep 1 s) := mul_nonneg (by linarith) (by unfold staggeredStep; linarith [w1.2])
  calc a.schedule s t = a.deformationSchedule s * a.lowerScaleCutoff t + a.deformationTime * (1 - staggeredStep 1 s) * a.upperScaleCutoff t := rfl
    _ ≤ a.deformationSchedule s * 1 + a.deformationTime * (1 - staggeredStep 1 s) * 1 := by gcongr
    _ = a.foldValue s := by simp [DeformationData.foldValue]

theorem le_mul_max_of_baseMultiplicityBound (K : BubblingData) {CB σ m ℓ : ℝ} {z : ℂ} (hCB : 0 ≤ CB) (h : K.BaseMultiplicityBound CB σ z m) (hℓ : 0 < ℓ)
    (hle : K.baseData.deformationTime ≤ σ → ℓ ≤ K.baseData.periodScale σ) : m ≤ CB * max K.gluing.depth (π / ℓ) := by
  rcases h with ⟨h1, _⟩ | ⟨hd, j, k, _, h2⟩
  · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hCB)
  · have hl := hle hd
    have h3 : π / K.baseData.periodScale σ ≤ π / ℓ := div_le_div_of_nonneg_left Real.pi_pos.le hℓ hl
    calc m ≤ CB * (π / K.baseData.periodScale σ - |((K.baseData.baseData σ).coord (z + K.gluing.torusLattice j k)).re|) := h2
      _ ≤ CB * (π / ℓ) := by gcongr; linarith [abs_nonneg ((K.baseData.baseData σ).coord (z + K.gluing.torusLattice j k)).re]
      _ ≤ CB * max K.gluing.depth (π / ℓ) := by gcongr; exact le_max_right _ _

theorem le_initialTimeFunction_or_le_terminalTimeFunction (a : DeformationData) (s : ℝ) (x : RealFourSpace) (h : -2 ≤ a.timeFunction s x) : -2 ≤ a.initialTimeFunction x ∨ -2 ≤ a.terminalTimeFunction x := by
  have w := smoothTransition_nonneg_and_le_one (6 * s - 6 + 1)
  have hle : a.timeFunction s x ≤ max (a.initialTimeFunction x) (a.terminalTimeFunction x) := by
    unfold DeformationData.timeFunction staggeredStep
    have e1 := mul_le_mul_of_nonneg_left (le_max_left (a.initialTimeFunction x) (a.terminalTimeFunction x)) (by linarith [w.2] :
      (0:ℝ) ≤ 1 - Real.smoothTransition (6 * s - 6 + 1))
    have e2 := mul_le_mul_of_nonneg_left (le_max_right (a.initialTimeFunction x) (a.terminalTimeFunction x)) w.1
    linarith
  exact le_max_iff.mp (h.trans hle)

theorem mul_two_mul_le_one_of_le {W e L B n : ℝ} (hW : W = e / L ^ 4) (he : 0 ≤ e) (hn : n ≤ B)
    (h : 2 * e / L ^ 4 * B ≤ 1) : W * (2 * n) ≤ 1 := by
  rw [hW]
  have : 0 ≤ e / L ^ 4 := div_nonneg he (by positivity)
  calc e / L ^ 4 * (2 * n) ≤ e / L ^ 4 * (2 * B) := by gcongr
    _ = 2 * e / L ^ 4 * B := by ring
    _ ≤ 1 := h

end WeightChoice
end MonopoleEquations.BubbleGluing
