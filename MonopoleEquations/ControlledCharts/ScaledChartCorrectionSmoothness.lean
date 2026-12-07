import MonopoleEquations.ControlledCharts.ScaledTubeChartControlled
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma iteratedFDeriv_sub_const_of_ne_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {x : RealFourSpace}
    (hf : ContDiffAt ℝ ∞ f x) (a : F) {j : ℕ} (hj : j ≠ 0) :
    iteratedFDeriv ℝ j (fun y => f y - a) x = iteratedFDeriv ℝ j f x := by
  have hf' : ContDiffAt ℝ j f x := hf.of_le (by exact_mod_cast le_top)
  have e : (fun y => f y - a) = f - (fun _ => a) := rfl
  rw [e, iteratedFDeriv_sub_apply hf' contDiffAt_const, iteratedFDeriv_const_of_ne hj]; simp

section
variable [Fact OrthogonalComplexStructureFacts]

def complexPairToRealFourSpaceCLM : ComplexTwoSpace →L[ℝ] RealFourSpace := ((exists_continuousLinearEquiv_complexPairToRealFourSpace).choose : ComplexTwoSpace ≃L[ℝ] RealFourSpace)

lemma complexPairToRealFourSpaceCLM_apply (z : ComplexTwoSpace) : complexPairToRealFourSpaceCLM z = complexPairToRealFourSpace z := by
  show ((exists_continuousLinearEquiv_complexPairToRealFourSpace).choose : ComplexTwoSpace ≃L[ℝ] RealFourSpace) z = complexPairToRealFourSpace z
  rw [(exists_continuousLinearEquiv_complexPairToRealFourSpace).choose_spec.1]

def faceRescaleToRealFourSpaceCLM (D : TubeFace) (α β : ℝ) : (TubeFace → ℂ × ℂ) →L[ℝ] RealFourSpace := complexPairToRealFourSpaceCLM ∘L faceRescaleCLM D α β

lemma norm_faceRescaleToRealFourSpaceCLM_le (D : TubeFace) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : ‖faceRescaleToRealFourSpaceCLM D α β‖ ≤ 2 * (α⁻¹ + β⁻¹) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  show ‖complexPairToRealFourSpaceCLM (faceRescaleCLM D α β v)‖ ≤ _
  rw [complexPairToRealFourSpaceCLM_apply]
  calc _ ≤ 2 * ‖faceRescaleCLM D α β v‖ := norm_complexPairToRealFourSpace_le _
    _ ≤ 2 * ((α⁻¹ + β⁻¹) * ‖v‖) := by gcongr; exact norm_faceRescaleCLM_le D hα hβ v
    _ = _ := by ring

lemma scaledChartCorrection_sub_eq (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace) :
    complexPairToRealFourSpace (scaledChartCorrection k D p α β (realFourSpaceToComplexPair x)) - x =
      faceRescaleToRealFourSpaceCLM D α β ((tubeCoordChangeDeviation k ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) x) - faceRescaleToRealFourSpaceCLM D α β ((tubeCoordChangeDeviation k ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) 0) := by
  rw [← map_sub]
  show _ = complexPairToRealFourSpaceCLM (faceRescaleCLM D α β _)
  rw [complexPairToRealFourSpaceCLM_apply]
  simp only [Function.comp_apply, realFourSpaceToComplexPair_zero, scaledExpChart_zero]
  rw [← scaledChartCorrection_sub_self, complexPairToRealFourSpace_sub, complexPairToRealFourSpace_realFourSpaceToComplexPair]

lemma isSmoothWithDerivBound_scaledChartCorrection_sub (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hEB : IsSmoothWithDerivBound 20 (ball 0 2) (tubeCoordChangeDeviation k ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) η) :
    IsSmoothWithDerivBound 18 (ball 0 2) (fun x => complexPairToRealFourSpace (scaledChartCorrection k D p α β (realFourSpaceToComplexPair x)) - x) (4 * (α⁻¹ + β⁻¹) * η) := by
  set g := tubeCoordChangeDeviation k ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair
  have hL := norm_faceRescaleToRealFourSpaceCLM_le D hα hβ
  have hη : 0 ≤ η := by
    have := (hEB 0 (mem_ball_self (by norm_num))).2 0 (by norm_num)
    exact (norm_nonneg _).trans this
  have e : (fun x => complexPairToRealFourSpace (scaledChartCorrection k D p α β (realFourSpaceToComplexPair x)) - x) = fun x => faceRescaleToRealFourSpaceCLM D α β (g x) - faceRescaleToRealFourSpaceCLM D α β (g 0) := by
    funext x; exact scaledChartCorrection_sub_eq k D p α β x
  rw [e]
  intro x hx
  have hg : ContDiffAt ℝ ∞ g x := (hEB x hx).1.self_of_nhds
  refine ⟨?_, fun j hj => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact ((faceRescaleToRealFourSpaceCLM D α β).contDiff.contDiffAt.comp y (hEB y hy).1.self_of_nhds).sub contDiffAt_const
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [norm_iteratedFDeriv_zero, ← map_sub]
      have h1 := (hEB x hx).2 0 (by norm_num)
      have h2 := (hEB 0 (mem_ball_self (by norm_num))).2 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at h1 h2
      calc _ ≤ ‖faceRescaleToRealFourSpaceCLM D α β‖ * ‖g x - g 0‖ := (faceRescaleToRealFourSpaceCLM D α β).le_opNorm _
        _ ≤ (2 * (α⁻¹ + β⁻¹)) * (η + η) := by
          gcongr
          · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ = _ := by ring
    · have hc : ContDiffAt ℝ ∞ (fun y => faceRescaleToRealFourSpaceCLM D α β (g y)) x := (faceRescaleToRealFourSpaceCLM D α β).contDiff.contDiffAt.comp x hg
      rw [iteratedFDeriv_sub_const_of_ne_zero hc _ (by omega)]
      have h1 := (faceRescaleToRealFourSpaceCLM D α β).norm_iteratedFDeriv_comp_left hg (n := j) (by exact_mod_cast le_top)
      have h2 := (hEB x hx).2 j (by omega)
      calc _ ≤ ‖faceRescaleToRealFourSpaceCLM D α β‖ * ‖iteratedFDeriv ℝ j g x‖ := h1
        _ ≤ (2 * (α⁻¹ + β⁻¹)) * η := by gcongr
        _ ≤ _ := by nlinarith [show 0 ≤ α⁻¹ + β⁻¹ by positivity]

end

end MonopoleEquations.TubeChartEstimates
