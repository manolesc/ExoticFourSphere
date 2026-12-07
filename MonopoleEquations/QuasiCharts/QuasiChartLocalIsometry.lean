import MonopoleEquations.QuasiCharts.QuasiChartFrameLowerBound
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace QuasiChartConstruction
open TubeModelGeometry

theorem exists_frameBoundedOn_and_isSmoothOn_quasiChartFrame (hZ : IsRadialChange) (hM : IsModelMetric) (hAlg : UniformDerivBoundsClosedUnderAlgebra) (hComp : UniformDerivBoundsClosedUnderComp) (hFun : UniformDerivBoundsSpecialFunctions)
    (hFr : FrameBoundsOfUniformBounds) (K : ℝ) : ∃ C, 1 ≤ C ∧ ∀ z : ℂ, invTubeRadius / 4 ≤ ‖z‖ →
      FrameBoundedOn (quasiChartFrame K z) (ball 0 1) 12 C ∧ Frame.IsSmoothOn (quasiChartFrame K z) (ball 0 1) := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_norm_le_norm_quasiChartFrame_apply hZ hM K
  obtain ⟨⟨C, hC1, hC⟩, hsm, -⟩ := (hFr (ι := {z : ℂ // invTubeRadius / 4 ≤ ‖z‖}) 12 (fun _ => ball 0 1)).1
    (fun i => quasiChartFrame K i.1) c hc (hasUniformDerivBounds_quasiChartFrame hZ hM hAlg hComp hFun K)
    (fun i x hx v => hlow i.1 i.2 x (mem_ball_zero_iff.1 hx) v)
  exact ⟨C, hC1, fun z hz => ⟨hC ⟨z, hz⟩, hsm ⟨z, hz⟩ isOpen_ball⟩⟩

theorem quasiChartPlaneCoord_ne_zero (K : ℝ) {z : ℂ} (hz : invTubeRadius / 4 ≤ ‖z‖) {ξ : RealFourSpace} (hξ : ‖ξ‖ < 1) : quasiChartPlaneCoord K z ξ ≠ 0 := by
  intro h
  have := sub_quasiChartRadius_le_norm_quasiChartPlaneCoord K z hξ
  have hr := quasiChartRadius_le_invTubeRadius_div K
  rw [h, norm_zero] at this
  unfold invTubeRadius at *; linarith

theorem quasiChartPlaneCoord_div_mem_slitPlane (K : ℝ) {z : ℂ} (hz : invTubeRadius / 4 ≤ ‖z‖) {ξ : RealFourSpace} (hξ : ‖ξ‖ < 1) :
    quasiChartPlaneCoord K z ξ / z ∈ Complex.slitPlane := by
  have hz0 : 0 < ‖z‖ := by unfold invTubeRadius at hz; linarith
  have hz1 : z ≠ 0 := norm_pos_iff.1 hz0
  have h1 : quasiChartPlaneCoord K z ξ / z = 1 + (quasiChartPlaneCoord K z ξ - z) / z := by field_simp; ring
  have h2 : ‖(quasiChartPlaneCoord K z ξ - z) / z‖ < 1 := by
    rw [norm_div, div_lt_one hz0]
    have := norm_quasiChartPlaneCoord_sub_le K z ξ
    have hr := quasiChartRadius_le_invTubeRadius_div K
    have : quasiChartRadius K * ‖ξ‖ ≤ quasiChartRadius K := by nlinarith [quasiChartRadius_pos K, norm_nonneg ξ]
    unfold invTubeRadius at *; linarith
  rw [Complex.mem_slitPlane_iff]; left
  rw [h1, Complex.add_re, Complex.one_re]
  have := (abs_le.1 ((Complex.abs_re_le_norm ((quasiChartPlaneCoord K z ξ - z) / z)).trans h2.le)).1
  have h3 := Complex.abs_re_le_norm ((quasiChartPlaneCoord K z ξ - z) / z)
  have h4 := neg_abs_le ((quasiChartPlaneCoord K z ξ - z) / z).re
  linarith

theorem contDiffOn_quasiChart (hA : ArgumentFormProperties) (K : ℝ) (k : ℤ) (l ε : ℝ) {x : RealFourSpace} (hx : invTubeRadius / 4 ≤ ‖evenCoordsToComplex x‖) :
    ContDiffOn ℝ ∞ (quasiChart K k l ε x) (ball 0 1) := fun ξ hξ =>
  (contDiffAt_quasiChart_of_mem_slitPlane hA K k l ε x ξ (quasiChartPlaneCoord_div_mem_slitPlane K hx (mem_ball_zero_iff.1 hξ))).contDiffWithinAt

theorem mapsTo_quasiChart (K : ℝ) (k : ℤ) (l ε : ℝ) {x : RealFourSpace} (hx : invTubeRadius / 4 ≤ ‖evenCoordsToComplex x‖) :
    MapsTo (quasiChart K k l ε x) (ball 0 1) {y | evenCoordsToComplex y ≠ 0 ∧ ‖evenCoordsToComplex y - evenCoordsToComplex x‖ < invTubeRadius / 10} := by
  intro ξ hξ
  have hξ' := mem_ball_zero_iff.1 hξ
  refine ⟨by rw [evenCoordsToComplex_quasiChart]; exact quasiChartPlaneCoord_ne_zero K hx hξ', ?_⟩
  rw [evenCoordsToComplex_quasiChart]
  have := norm_quasiChartPlaneCoord_sub_le K (evenCoordsToComplex x) ξ
  have hr := quasiChartRadius_le_invTubeRadius_div K
  have : quasiChartRadius K * ‖ξ‖ ≤ quasiChartRadius K := by nlinarith [quasiChartRadius_pos K, norm_nonneg ξ]
  unfold invTubeRadius at *; linarith

theorem isLocalIsometry_quasiChart (hZ : IsRadialChange) (hM : IsModelMetric) (hA : ArgumentFormProperties) (hF : AdaptedChartFrameProperties) (K : ℝ) (k : ℤ) (l ε : ℝ)
    {x : RealFourSpace} (hl : 0 < l) (hε : 0 < ε) (hx : invTubeRadius / 4 ≤ ‖evenCoordsToComplex x‖) (hs : Frame.IsSmoothOn (quasiChartFrame K (evenCoordsToComplex x)) (ball 0 1)) :
    Frame.IsLocalIsometry (quasiChartFrame K (evenCoordsToComplex x)) (ball 0 1) (adaptedFrame k l ε) adaptedDomain (quasiChart K k l ε x) (fun _ => 1) where
  source_smoothOn := hs
  target_smoothOn := ((hF k).2.2.2.2.2 l ε hl hε).1
  contDiffOn := contDiffOn_quasiChart hA K k l ε hx
  mapsTo := fun ξ hξ => (mapsTo_quasiChart K k l ε hx hξ).1
  norm_frameChange_apply := fun _ _ v => by simp
  fderiv_comp_frame_eq := by
    intro ξ hξ
    have hξ' := mem_ball_zero_iff.1 hξ
    have h := frameChange_quasiChart_eq_one hZ hM hA hF K k l ε x ξ hl hε (quasiChartPlaneCoord_ne_zero K hx hξ') (quasiChartPlaneCoord_div_mem_slitPlane K hx hξ')
    have hi := ((hF k).2.2.2.2.2 l ε hl hε).1.isInvertible _ (mapsTo_quasiChart K k l ε hx hξ).1
    unfold frameChange Frame.coframe at h
    have := congrArg (fun T => adaptedFrame k l ε (quasiChart K k l ε x ξ) ∘L T) h
    simp only [← ContinuousLinearMap.comp_assoc, comp_inverse_eq_one_of_isInvertible hi] at this
    rw [← this]; ext v; simp

theorem quasiChartFrame_isApproxParallel_of_one_lt_norm (hZ : IsRadialChange) (hM : IsModelMetric) (hA : ArgumentFormProperties) (hF : AdaptedChartFrameProperties) (hFar : FarZonePotentialFrame) (hKI : CurvatureQuantitiesIsometryInvariant)
    (hLO : OrthogonalComplexStructureFacts) (K : ℝ) (k : ℤ) (l ε : ℝ) {x : RealFourSpace} (hl : 0 < l) (hε : 0 < ε) (hx : 1 < ‖evenCoordsToComplex x‖)
    (hs : Frame.IsSmoothOn (quasiChartFrame K (evenCoordsToComplex x)) (ball 0 1)) :
    Frame.IsApproxParallelComplexStructureAt (quasiChartFrame K (evenCoordsToComplex x)) ((0 : RealFourSpace → ℝ) ∘ quasiChart K k l ε x) 0 0 := by
  have hx' : invTubeRadius / 4 ≤ ‖evenCoordsToComplex x‖ := by unfold invTubeRadius; linarith
  have hI := isLocalIsometry_quasiChart hZ hM hA hF K k l ε hl hε hx' hs
  have hK := (hKI hI (f' := (0 : RealFourSpace → ℝ)) contDiffOn_const 0 (mem_ball_self one_pos)).2.2
    (Filter.Eventually.of_forall fun _ => hLO.isOrientedOrthogonalNormalizingIf_one True)
  have hk : (adaptedFrame k l ε).IsApproxParallelComplexStructureAt 0 0 x := ((hFar k l ε hl hε).2.2 x hx).2.1
  unfold Frame.IsApproxParallelComplexStructureAt at hk ⊢
  rw [quasiChart_zero] at hK
  rw [hK.1, hK.2.1, hK.2.2]
  exact hk

theorem hasUniformDerivBounds_mono (hAlg : UniformDerivBoundsClosedUnderAlgebra) {ι A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ι → RealFourSpace → A}
    {S S' : ι → Set RealFourSpace} {k k' : ℕ} (h : HasUniformDerivBounds k S 1 g) (hk : k' ≤ k) (hS : ∀ i, S' i ⊆ S i) :
    HasUniformDerivBounds k' S' 1 g :=
  (hAlg (ι := ι) (A := A) (B := A) (D := A) k S 1 1).2.2.1 g k' S' h hk hS
    ⟨1, zero_le_one, fun i _ => by simp⟩

theorem exists_bound_quasiChartFrame_isApproxParallel (hZ : IsRadialChange) (hM : IsModelMetric) (hA : ArgumentFormProperties) (hF : AdaptedChartFrameProperties) (hFar : FarZonePotentialFrame) (hKI : CurvatureQuantitiesIsometryInvariant)
    (hLO : OrthogonalComplexStructureFacts) (hAlg : UniformDerivBoundsClosedUnderAlgebra) (hComp : UniformDerivBoundsClosedUnderComp) (hFun : UniformDerivBoundsSpecialFunctions) (hFr : FrameBoundsOfUniformBounds) (hKL : FrameConditionStableUnderTwoJetPerturbation)
    (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ z : ℂ, invTubeRadius / 4 ≤ ‖z‖ → Frame.IsApproxParallelComplexStructureAt (quasiChartFrame K z) (fun _ => 0) C 0 := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_norm_le_norm_quasiChartFrame_apply hZ hM K
  obtain ⟨C0, -, hfr⟩ := exists_frameBoundedOn_and_isSmoothOn_quasiChartFrame hZ hM hAlg hComp hFun hFr K
  have h3 : invTubeRadius / 4 ≤ ‖(3 : ℂ)‖ := by simp; unfold invTubeRadius; norm_num
  have hU : HasUniformDerivBounds 2 (fun _ : {z : ℂ // invTubeRadius / 4 ≤ ‖z‖} => {(0 : RealFourSpace)}) 1 (fun i => quasiChartFrame K i.1) :=
    hasUniformDerivBounds_mono hAlg (hasUniformDerivBounds_quasiChartFrame hZ hM hAlg hComp hFun K) (by norm_num)
      (fun i => singleton_subset_iff.2 (mem_ball_self one_pos))
  have hU3 : HasUniformDerivBounds 2 (fun _ : {z : ℂ // invTubeRadius / 4 ≤ ‖z‖} => {(0 : RealFourSpace)}) 1 (fun _ => quasiChartFrame K 3) :=
    ⟨fun _ x hx => hU.1 ⟨3, h3⟩ x hx, by
      obtain ⟨C, hC, h⟩ := hU.2
      exact ⟨C, hC, fun _ x hx j hj => by simpa using h ⟨3, h3⟩ x hx j hj⟩⟩
  have hf0 : HasUniformDerivBounds 2 (fun _ : {z : ℂ // invTubeRadius / 4 ≤ ‖z‖} => {(0 : RealFourSpace)}) 1 (fun _ _ => (0 : ℝ)) :=
    hasUniformDerivBounds_const hAlg _ 0 (by simp)
  have hkv3 : Frame.IsApproxParallelComplexStructureAt (quasiChartFrame K 3) (fun _ => 0) 0 0 := by
    have := quasiChartFrame_isApproxParallel_of_one_lt_norm hZ hM hA hF hFar hKI hLO K 1 1 1 (x := complexToEvenCoordsCLM 3) one_pos one_pos
      (by rw [evenCoordsToComplex_complexToEvenCoordsCLM]; norm_num) (by rw [evenCoordsToComplex_complexToEvenCoordsCLM]; exact (hfr 3 h3).2)
    have e : ((0 : RealFourSpace → ℝ) ∘ quasiChart K 1 1 1 (complexToEvenCoordsCLM 3)) = fun _ => 0 := rfl
    rw [evenCoordsToComplex_complexToEvenCoordsCLM, e] at this; exact this
  obtain ⟨C, hC, h⟩ := hKL (fun _ : {z : ℂ // invTubeRadius / 4 ≤ ‖z‖} => (0 : RealFourSpace)) 1 0 (fun _ => quasiChartFrame K 3)
    (fun i => quasiChartFrame K i.1) (fun _ _ => 0) (fun _ _ => 0) c hc hU3 hU
    (fun i v => ⟨hlow 3 h3 0 (by simp) v, hlow i.1 i.2 0 (by simp) v⟩) hf0 hf0
    (hasUniformDerivBounds_sub hAlg hU3 hU) (hasUniformDerivBounds_sub hAlg hf0 hf0) (fun _ => hkv3)
  exact ⟨C, hC, fun z hz => by simpa using h ⟨z, hz⟩⟩

end QuasiChartConstruction
end MonopoleEquations
