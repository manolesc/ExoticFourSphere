import MonopoleEquations.NeckMetricEstimates.FrameFunctionCloseness
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace FrameFunctionCloseness

theorem uniformBoundsInvLogDetInvSqrt_of_fact [h : Fact UniformBoundsInvLogDetInvSqrt] : UniformBoundsInvLogDetInvSqrt := h.out

theorem norm_sub_le_norm_sub_left_add_norm_sub_left {V : Type} [SeminormedAddCommGroup V] (a b c : V) : ‖b - c‖ ≤ ‖a - c‖ + ‖a - b‖ := by
  calc ‖b - c‖ = ‖(a - c) - (a - b)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _

theorem exists_isApproxParallelComplexStructureAt_of_nonneg [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] {ι : Type} (x : ι → RealFourSpace) (w ε : ι → ℝ) (e e' : ι → Frame)
    (f f' : ι → RealFourSpace → ℝ) (c : ℝ) (hc : 0 < c) (he : HasUniformDerivBounds 2 (fun i => {x i}) 1 e)
    (he' : HasUniformDerivBounds 2 (fun i => {x i}) 1 e')
    (hlow : ∀ i v, c * ‖v‖ ≤ ‖e i (x i) v‖ ∧ c * ‖v‖ ≤ ‖e' i (x i) v‖)
    (hf : HasUniformDerivBounds 2 (fun i => {x i}) 1 f) (hf' : HasUniformDerivBounds 2 (fun i => {x i}) 1 f')
    (hde : HasUniformDerivBounds 2 (fun i => {x i}) w (fun i y => e i y - e' i y))
    (hdf : HasUniformDerivBounds 2 (fun i => {x i}) w (fun i y => f i y - f' i y))
    (hKV : ∀ i, (e i).IsApproxParallelComplexStructureAt (f i) (ε i) (x i)) (hw : ∀ i, 0 ≤ w i) :
    ∃ C, 0 ≤ C ∧ ∀ i, (e' i).IsApproxParallelComplexStructureAt (f' i) (ε i + C * w i) (x i) := by
  have l1 : ∀ i, ∀ y ∈ ({x i} : Set RealFourSpace), ∀ v, c * ‖v‖ ≤ ‖e i y v‖ := by
    rintro i y rfl v; exact (hlow i v).1
  have l2 : ∀ i, ∀ y ∈ ({x i} : Set RealFourSpace), ∀ v, c * ‖v‖ ≤ ‖e' i y v‖ := by
    rintro i y rfl v; exact (hlow i v).2
  obtain ⟨hinv, -, hd⟩ := (@uniformBoundsInvLogDetInvSqrt_of_fact _ ι RealFourSpace _ _ 2 (fun i => {x i}) w c e e' hc he).1 l1
  obtain ⟨hinv', -, -⟩ := (@uniformBoundsInvLogDetInvSqrt_of_fact _ ι RealFourSpace _ _ 2 (fun i => {x i}) w c e' e hc he').1 l2
  have H : FrameFunctionCloseness x w e e' f f' := ⟨hw, ⟨he, he', hde⟩, ⟨hf, hf', hdf⟩, ⟨hinv, hinv', (hd he' l2 hde).1⟩⟩
  obtain ⟨C1, hC1, b1⟩ := exists_norm_sub_le_of_isCloseBoundedPair (isCloseBoundedPair_mono (k' := 0) (isCloseBoundedFunctional_connectionFormJKPart H) (by norm_num))
  obtain ⟨C2, hC2, b2⟩ := exists_norm_sub_le_of_isCloseBoundedPair (isCloseBoundedFunctional_twistSelfDualCurvature H)
  obtain ⟨C3, hC3, b3⟩ := exists_norm_sub_le_of_isCloseBoundedPair (isCloseBoundedFunctional_twistAntiSelfDualCurvature H)
  refine ⟨C1 + C2 + C3, by positivity, fun i => ?_⟩
  have k1 := b1 i (x i) rfl
  have k2 := b2 i (x i) rfl
  have k3 := b3 i (x i) rfl
  beta_reduce at k1 k2 k3
  have m1 : C1 * w i ≤ (C1 + C2 + C3) * w i := mul_le_mul_of_nonneg_right (by linarith) (hw i)
  have m2 : C2 * w i ≤ (C1 + C2 + C3) * w i := mul_le_mul_of_nonneg_right (by linarith) (hw i)
  have m3 : C3 * w i ≤ (C1 + C2 + C3) * w i := mul_le_mul_of_nonneg_right (by linarith) (hw i)
  obtain ⟨h1, h2, h3⟩ := hKV i
  refine ⟨?_, ?_, ?_⟩
  · have := norm_sub_le_norm_sub_left_add_norm_sub_left ((e i).connectionFormJKPart (x i)) ((e' i).connectionFormJKPart (x i)) 0
    simp only [sub_zero] at this
    linarith
  · have := norm_sub_le_norm_sub_left_add_norm_sub_left ((e i).twistSelfDualCurvature ((e i).scaledComplexGradient (1 / 4) (f i)) (x i)) ((e' i).twistSelfDualCurvature ((e' i).scaledComplexGradient (1 / 4) (f' i)) (x i))
      unitSelfDualI
    linarith
  · have := norm_sub_le_norm_sub_left_add_norm_sub_left ((e i).twistAntiSelfDualCurvature ((e i).scaledComplexGradient (1 / 4) (f i)) (x i))
      ((e' i).twistAntiSelfDualCurvature ((e' i).scaledComplexGradient (1 / 4) (f' i)) (x i)) 0
    simp only [sub_zero] at this
    linarith

theorem hasUniformDerivBounds_zero_of_neg {ι A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (x : ι → RealFourSpace) (w : ι → ℝ)
    (g : ι → RealFourSpace → A) (i0 : ι) (hi0 : w i0 < 0) (h : HasUniformDerivBounds 2 (fun i => {x i}) w g) :
    HasUniformDerivBounds 2 (fun i => {x i}) (fun _ => 0) g := by
  obtain ⟨hs, C, hC, hb⟩ := h
  have h0 := hb i0 (x i0) rfl 0 (Nat.zero_le _)
  have hC0 : C = 0 := by
    have := norm_nonneg (iteratedFDeriv ℝ 0 (g i0) (x i0))
    nlinarith
  refine ⟨hs, 0, le_rfl, fun i y hy j hj => ?_⟩
  have := hb i y hy j hj
  rw [hC0, zero_mul] at this
  simpa using this

end FrameFunctionCloseness

open FrameFunctionCloseness in
theorem frameConditionStableUnderTwoJetPerturbation_of_bounds [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] : FrameConditionStableUnderTwoJetPerturbation := by
  intro ι x w ε e e' f f' c hc he he' hlow hf hf' hde hdf hKV
  by_cases hw : ∀ i, 0 ≤ w i
  · exact exists_isApproxParallelComplexStructureAt_of_nonneg x w ε e e' f f' c hc he he' hlow hf hf' hde hdf hKV hw
  · simp only [not_forall, not_le] at hw
    obtain ⟨i0, hi0⟩ := hw
    obtain ⟨C, -, hC⟩ := exists_isApproxParallelComplexStructureAt_of_nonneg x (fun _ => 0) ε e e' f f' c hc he he' hlow hf hf'
      (hasUniformDerivBounds_zero_of_neg x w _ i0 hi0 hde) (hasUniformDerivBounds_zero_of_neg x w _ i0 hi0 hdf) hKV (fun _ => le_rfl)
    refine ⟨0, le_rfl, fun i => ?_⟩
    simpa using hC i

instance instFactFrameConditionStableUnderTwoJetPerturbation [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] : Fact FrameConditionStableUnderTwoJetPerturbation := ⟨frameConditionStableUnderTwoJetPerturbation_of_bounds⟩

end MonopoleEquations
