import MonopoleEquations.GeometricFamilyAssembly.ConstantCutoffChartBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace AssemblyChartBounds
open BubbleGluing

variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ}

theorem hasBoundedChartAt_centralPiece [Fact SameImageCriteria] [Fact FrameCarryingLaws] [Fact CurvatureConditionIsLocal] [Fact MultiplicityCalculus] (𝔞 : AssemblyData c C₁ C₀ C R η)
    (hUM : ModelFrameRegionProperties c 𝔞.gluingData) (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ) (hS : 𝔞.IsChartFrameSystem F)
    (hF : 𝔞.IsGluedFunctions f τ ζ ρ) (hC₁ : 1 ≤ C₁) (hC₀ : 1600 * C₁ * c.lengthOffset ^ 6 ≤ C₀) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (R' : ℝ) (u : RealFourSpace) (hu : u ∈ 𝔞.chartCenters .centralPiece) :
    HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) C₁ R' (𝔞.collarGeometry.weight s) (Real.exp (-(errorZoneDepth 𝔞.gluingData.depth / 10))) (𝔞.chartMap .centralPiece u) ∧
      ∃ (ψ : RealFourSpace → 𝔞.filledSpace) (e : Frame) (n : ℕ), F.IsAdaptedLocalIsometry 𝔞.complementImageClosedBall s (ball 0 1) ψ e ∧ FrameBoundedOn e (ball 0 1) 0 C₁ ∧
        MultiplicityLe ψ (ball 0 1) n ∧ (n : ℝ) ≤ 16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D (realFourSpaceToComplexPair u))) := by
  have hu' : realFourSpaceToComplexPair u ∈ 𝔞.gluingData.middlePieceAwayFromCorners ∩ modelFrameRegion c 𝔞.gluingData (3 / 2) (9 / 20) := hu
  obtain ⟨φ, e', hφ0, hφs, hφm, he', hlin, hfb, hfub, hkv, ⟨n, hmul, hn⟩, hΛ⟩ :=
    𝔞.gluedFrameData.isQuasiChart_of_isShallow (realFourSpaceToComplexPair u) hu'.1 hu'.2.2.1
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hφ0
  have hmaps : MapsTo φ (ball 0 1) (𝔞.chartDomain .centralPiece) := by
    intro x hx
    show realFourSpaceToComplexPair (φ x) ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)
    refine hUM.mem_of_log_depth_close (realFourSpaceToComplexPair u) hu'.2 _ (hφm hx).1 fun D => ?_
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := logDepth c D ∘ φ)
      (fun y hy => ((hΛ D).1.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy))
      (fun y hy => (hΛ D).2.2 y hy) (convex_ball 0 1) zero_mem_ball_one hx
    have hx1 : ‖x‖ < 1 := by simpa using hx
    simp only [Function.comp, hφ0, logDepth, sub_zero, Real.norm_eq_abs] at hmv
    linarith
  have hmt : realFourSpaceToComplexPair u ∈ 𝔞.gluingData.middleDomain := hu'.2.1
  obtain ⟨hW0, -, -, -, hWle, -⟩ := 𝔞.collarGeometry.weight_bounds s hs
  have hm16 : MultiplicityLe (𝔞.chartMap .centralPiece) (𝔞.chartDomain .centralPiece) 16 :=
    multiplicityLe_sixteen_piecePoint 𝔞 hUM .middle (modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) (fun v hv => hv.1) (fun _ v hv => hv)
  obtain ⟨hch, hAd, hM⟩ := hasBoundedChartAt_of_const_cutoffs 𝔞 F f τ ζ ρ hS hF .centralPiece s R' (𝔞.collarGeometry.weight s) _ C₁ (𝔞.collarGeometry.modelChartLevel s) φ e' 𝔞.scalarFunction n hφs
    hmaps he' hlin hfb hfub hkv hC₁ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    hmul hm16 (fun h2 => weight_mul_mul_sixteen_le_one hW0 (hWle h2) hn (hUM.prod_depth_le _ hmt) hC₁ hC₀)
  rw [hφ0] at hch
  refine ⟨hch, _, e', n * 16, hAd, frameBoundedOn_zero_of_twelve hfb, hM, ?_⟩
  push_cast; linarith

theorem hasBoundedChartAt_sidePiece [Fact SameImageCriteria] [Fact FrameCarryingLaws] [Fact CurvatureConditionIsLocal] [Fact MultiplicityCalculus] (𝔞 : AssemblyData c C₁ C₀ C R η)
    (hUM : ModelFrameRegionProperties c 𝔞.gluingData) (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ) (hS : 𝔞.IsChartFrameSystem F)
    (hF : 𝔞.IsGluedFunctions f τ ζ ρ) (hC₁ : 1 ≤ C₁) (hA : 1 ≤ c.lengthOffset) (hC₀ : 1600 * C₁ * c.lengthOffset ^ 6 ≤ C₀) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (R' : ℝ) (i : ChartKind) (hi : i = .firstSidePiece ∨ i = .secondSidePiece) (u : RealFourSpace) (hu : u ∈ 𝔞.chartCenters i) :
    HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) C₁ R' (𝔞.collarGeometry.weight s) 0 (𝔞.chartMap i u) := by
  have hu' : (realFourSpaceToComplexPair u).1 ≠ 0 ∧ (realFourSpaceToComplexPair u).2 ≠ 0 ∧ 𝔞.gluingData.scaledLogNormRadius (realFourSpaceToComplexPair u) ≤ 35 := by
    rcases hi with rfl | rfl <;> exact hu
  obtain ⟨φ, e', hφ0, hφs, hφm, he', hlin, hfb, hfub, hkv, ⟨n, hmul, hn⟩, -⟩ :=
    𝔞.gluedFrameData.isQuasiChart_cell (realFourSpaceToComplexPair u) hu'.1 hu'.2.1 hu'.2.2
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hφ0
  obtain ⟨hW0, -, -, -, hWle, -⟩ := 𝔞.collarGeometry.weight_bounds s hs
  have hP : 𝔞.gluingData.depth ^ 2 ≤ 100 * c.lengthOffset ^ 6 * 𝔞.gluingData.depth ^ 2 := by
    have : 1 ≤ c.lengthOffset ^ 6 := one_le_pow₀ hA
    nlinarith [sq_nonneg 𝔞.gluingData.depth]
  have hW := fun h2 => weight_mul_mul_sixteen_le_one hW0 (hWle h2) hn hP hC₁ hC₀
  rcases hi with rfl | rfl
  · have hm16 : MultiplicityLe (𝔞.chartMap .firstSidePiece) (𝔞.chartDomain .firstSidePiece) 16 :=
      multiplicityLe_sixteen_piecePoint 𝔞 hUM .firstEnd 𝔞.gluingData.endDomain (fun v hv => hv) (fun h => by cases h)
    have := (hasBoundedChartAt_of_const_cutoffs 𝔞 F f τ ζ ρ hS hF .firstSidePiece s R' (𝔞.collarGeometry.weight s) 0 C₁ (𝔞.collarGeometry.modelChartLevel s) φ e' _ n hφs hφm he' hlin hfb
      hfub hkv hC₁ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmul hm16 hW).1
    rwa [hφ0] at this
  · have hm16 : MultiplicityLe (𝔞.chartMap .secondSidePiece) (𝔞.chartDomain .secondSidePiece) 16 :=
      multiplicityLe_sixteen_piecePoint 𝔞 hUM .secondEnd 𝔞.gluingData.endDomain (fun v hv => hv) (fun h => by cases h)
    have := (hasBoundedChartAt_of_const_cutoffs 𝔞 F f τ ζ ρ hS hF .secondSidePiece s R' (𝔞.collarGeometry.weight s) 0 C₁ (𝔞.collarGeometry.modelChartLevel s) φ e' _ n hφs hφm he' hlin hfb
      hfub hkv hC₁ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmul hm16 hW).1
    rwa [hφ0] at this

end AssemblyChartBounds

namespace BubbleGluing

theorem hasBoundedChartAt_pieces [Fact SameImageCriteria] [Fact FrameCarryingLaws] [Fact CurvatureConditionIsLocal] [Fact MultiplicityCalculus] : PieceChartBounds := by
  intro c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hS _ hF hC₁ hA _ hC₀ s hs R'
  exact ⟨fun u hu => AssemblyChartBounds.hasBoundedChartAt_centralPiece 𝔞 hUM F f τ ζ ρ hS hF hC₁ hC₀ s hs R' u hu,
    fun i hi u hu => AssemblyChartBounds.hasBoundedChartAt_sidePiece 𝔞 hUM F f τ ζ ρ hS hF hC₁ hA hC₀ s hs R' i hi u hu⟩

instance instFactPieceChartBounds
    [Fact SameImageCriteria] [Fact FrameCarryingLaws] [Fact CurvatureConditionIsLocal] [Fact MultiplicityCalculus] : Fact PieceChartBounds := ⟨hasBoundedChartAt_pieces⟩

end BubbleGluing
end MonopoleEquations
