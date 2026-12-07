import MonopoleEquations.CollarDepthCharts.WidthLengthScale
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DepthChartInverse
open MonopoleEquations.BubbleGluing

theorem firstCoordOfTransform_eq_of_piecewiseDepth_eq (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z z' : ℂ)
    (h1 : piecewiseDepth c g z' = piecewiseDepth c g z) (h2 : be z' = be z) (s : ℝ) :
    firstCoordOfTransform c g be S cW y z' s = firstCoordOfTransform c g be S cW y z s := by
  unfold firstCoordOfTransform heightExcess; rw [h1, h2]

theorem geometricChart_eq_add_of_isDeckRelated (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x x' : RealFourSpace)
    (hper : ∀ j k, piecewiseDepth c g (secondComplexCoordinate x + g.torusLattice j k) = piecewiseDepth c g (secondComplexCoordinate x) ∧ be (secondComplexCoordinate x + g.torusLattice j k) = be (secondComplexCoordinate x))
    (hd : IsDeckRelated g x x') : geometricChart c g be S cW y x' = geometricChart c g be S cW y x + (x' - x) := by
  obtain ⟨j, k, m, he⟩ := hd
  have hz : secondComplexCoordinate x' = secondComplexCoordinate x + g.torusLattice j k := congrArg Prod.snd he
  have h0' : x' 0 = x 0 := by
    have := congrArg (fun p : ℂ × ℂ => p.1.re) he
    simpa [realFourSpaceToComplexPair] using this
  apply PiLp.ext; intro i
  simp only [PiLp.add_apply, PiLp.sub_apply]
  rw [geometricChart_apply, geometricChart_apply]
  split_ifs with hi
  · subst hi; rw [hz, h0', firstCoordOfTransform_eq_of_piecewiseDepth_eq c g be S cW y _ _ (hper j k).1 (hper j k).2]; ring
  · ring

end DepthChartInverse

namespace BubbleGluing
open DepthChartInverse

theorem geometricChartSpec_holds [Fact BaseHeightSpec] [Fact DepthFunctionProperties] [Fact ExistsSmoothParametricInverse] : GeometricChartSpec := by
  have hH : BaseHeightSpec := Fact.out
  have hB : DepthFunctionProperties := Fact.out
  unfold GeometricChartSpec EventuallyForAllGluings
  filter_upwards [hH, hB] with c hc hb
  obtain ⟨C, hC1, hLe⟩ := hc
  have hA : 1 ≤ c.lengthOffset := hb.2.2.1
  refine ⟨C, hC1, ?_⟩
  filter_upwards [hLe, eventually_ge_atTop (10 ^ 14 * (c.lengthOffset + C) ^ 2)] with L hL hLbig
  intro g hk hgL be hbe
  obtain ⟨-, -, h0s, hz⟩ := hL g hk hgL be hbe
  subst hgL
  intro S cW hcW1 hcW2
  obtain ⟨n1, n2⟩ := mul_add_le_and_add_le_sqrt_of_mul_sq_le c.lengthOffset C g.depth hA hC1 hLbig
  have hL0 : 0 < g.depth := by nlinarith
  obtain ⟨hcw, hcL⟩ := pos_and_sqrt_le_mul_of_one_le_mul_sqrt cW g.depth hL0 hcW1
  have hML : 0 < lengthScale c g.depth := by unfold lengthScale; linarith
  have hdepth : DepthSmoothnessConditions c g be cW :=
    { contDiffOn_piecewiseDepth := h0s, contDiffOn_depthShift := hbe.contDiffOn
      denominator_add_ne_zero := fun z hz' => by have := (hz z hz').2.2.2.1; linarith
      lengthOffset_add_ne_zero := fun z hz' => by have := (hz z hz').2.1; linarith
      mul_depth_ne_zero := by positivity }
  have hGood : ∀ y, 0 ≤ y → ∀ z ∈ g.cuspComplement, SliceInequalities c g be cW y z := fun y hy z hz' =>
    { depth_pos := hL0, heightExcess_add_pos := by have := (hz z hz').2.2.2.1; linarith, lengthScale_pos := hML
      lengthScale_le_widthScale := lengthScale_le_widthScale c g.depth cW y _ hML hy }
  refine ⟨isOpen_chartCuspComplement g hbe.isOpen_cuspComplement, contDiffOn_geometricChart c g be S cW hdepth, fun y hy => ⟨?_, fun x hx => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := contDiffOn_firstCoordSliceInv_and_inverse c g be S cW y hdepth hbe.isOpen_cuspComplement (hGood y hy)
    exact ⟨_, h1, h2⟩
  · have hzx : secondComplexCoordinate x ∈ g.cuspComplement := hx
    obtain ⟨hper, hb0, hb2, hDge, hDle, hD0⟩ := hz (secondComplexCoordinate x) hzx
    obtain ⟨hinv, hdet⟩ := det_fderiv_geometricChart_pos c g be S cW y hdepth hbe.isOpen_cuspComplement x hx (hGood y hy _ hzx)
    refine ⟨rfl, hinv, hdet, fun x' hx' => ?_, fun x' hd => ?_, lengthScale_le_widthScale c g.depth cW y _ hML hy,
      fun hyp => geometricDepth_eq_logConformalFactor c g be S cW y C x hA hC1 hLbig hcW1 hcW2 hb0 hDge hD0 hyp,
      fun hx0 => add_geometricDepth_add_half_eq_widthScale_mul c g be S cW y C x hA hC1 hLbig hDge hDle hx0⟩
    · rw [geometricChart_apply_zero, geometricChart_apply_zero, hx']
      exact ((strictMono_surjective_firstCoordOfTransform c g be S cW y _ (hGood y hy _ hzx)).1.lt_iff_lt).symm
    · exact geometricChart_eq_add_of_isDeckRelated c g be S cW y x x' (fun j k => ⟨hper j k, ((hbe.add_torusLattice j k) (secondComplexCoordinate x) hzx).2⟩) hd

instance instFactDepthProperties [Fact BaseHeightSpec] [Fact DepthFunctionProperties]
    [Fact ExistsSmoothParametricInverse] : Fact GeometricChartSpec := ⟨geometricChartSpec_holds⟩

end MonopoleEquations.BubbleGluing
