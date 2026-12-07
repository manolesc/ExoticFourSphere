import MonopoleEquations.CollarDepthCharts.DepthConformalFactor
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.DepthFunction
open MonopoleEquations.BubbleGluing

theorem secondComplexCoord_eq : secondComplexCoordinate = fun x : RealFourSpace => (x 2 : ℂ) + (x 3 : ℂ) * I := by
  funext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]

theorem continuous_secondComplexCoord : Continuous secondComplexCoordinate := by
  rw [secondComplexCoord_eq]; fun_prop

theorem isOpen_domainWithoutTube (c : ConstantChoice) (g : GluingData) (hZB : IsOpen g.cuspComplement) (hsm : ContDiffOn ℝ ∞ (piecewiseDepth c g) g.cuspComplement) :
    IsOpen (domainWithoutTube c g) := by
  have hs : IsOpen (secondComplexCoordinate ⁻¹' g.cuspComplement) := hZB.preimage continuous_secondComplexCoord
  have h0c : Continuous fun x : RealFourSpace => x 0 := by fun_prop
  have hf : ContinuousOn (fun x : RealFourSpace => piecewiseDepth c g (secondComplexCoordinate x) - x 0) (secondComplexCoordinate ⁻¹' g.cuspComplement) :=
    (hsm.continuousOn.comp continuous_secondComplexCoord.continuousOn (fun x hx => hx)).sub h0c.continuousOn
  have h1 := hf.isOpen_inter_preimage hs (isOpen_Ioi (a := sixteenthRoot g.depth))
  have h2 : IsOpen {x : RealFourSpace | -collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < x 0} := isOpen_lt continuous_const h0c
  convert h1.inter h2 using 1
  ext x; simp only [domainWithoutTube, logConformalFactor, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioi]; tauto

theorem expChart_mem_extendedCoverDomain (c : ConstantChoice) (g : GluingData) (hs : 0 ≤ c.initialDepth) (hadm : g.IsAdmissible) (hZX : ExtendedCoverCoordsPropertiesHold) (hL : 0 < g.depth)
    (h0_23 : ∀ j, ∀ z ∈ g.sheetRegion j, piecewiseDepth c g z = horizontalPosDepth c g (exp (z - j * g.depth)))
    (h0_13 : ∀ j k, ∀ z ∈ g.latticeDiskRegion j k, piecewiseDepth c g z = horizontalNegDepth c g (z - g.torusLattice j k))
    (hK : (c.initialDepth + 1) / 2 - (tubeRadialLength - g.params.neckLength) < sixteenthRoot g.depth / 2) :
    ∀ x : RealFourSpace, secondComplexCoordinate x ∈ g.cuspComplement → -1 < g.scaledLogNorm (expChart x).1 → sixteenthRoot g.depth / 2 < logConformalFactor c g x → expChart x ∈ g.extendedCoverDomain := by
  intro x hz hlr hlam
  unfold logConformalFactor at hlam
  refine (hZX g hadm).mem_extendedCoverDomain_of_bounds (expChart x) (Complex.exp_ne_zero _) hlr hz ?_ ?_
  · intro j hj her
    have hyz : (expChart x).2 = secondComplexCoordinate x := rfl
    rw [hyz] at hj her ⊢
    by_cases hw1 : exp (secondComplexCoordinate x - j * g.depth) = 1
    · rw [hw1]
      have hp1 : cutoffOneSubAtThreePoints 1 = 0 := by simp [cutoffOneSubAtThreePoints]
      simp only [relativeNormalSize, GluingData.fromNormalized, hp1, div_zero, norm_zero, zero_mul]
      exact Real.exp_pos _
    · simp only [GluingData.neighborOffset, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at her
      have a2 := neg_mul_lt_logNorm_of_neg_one_lt_scaledLogNorm_add g hL _ _ her
      have hB : secondComplexCoordinate x ∈ g.sheetRegion j := ⟨by rw [abs_le] at hj; rw [abs_lt]; constructor <;> linarith [hj.1, hj.2],
        by nlinarith, hw1⟩
      apply relativeNormalSize_horizontalDeck_lt_tubeRadius c g hs
      rw [← h0_23 j _ hB, logNorm_expChart_fst]; linarith
  · intro j k hn hor
    have hB := mem_latticeDiskRegion_of_neighborOffset_le_neg_one g hL (secondComplexCoordinate x) j k hz hn hor
    apply relativeNormalSize_horizontalNeg_lt_tubeRadius c g hs (expChart x) (secondComplexCoordinate x - g.torusLattice j k)
    rw [← h0_13 j k _ hB, logNorm_expChart_fst]; linarith

end MonopoleEquations.DepthFunction

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.DepthFunction

theorem depthCompatibilitySpec_holds [Fact BaseHeightSpec] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact MemMiddleDomainIffTubeCoords] [Fact ExtendedCoverCoordsPropertiesHold] : DepthCompatibilitySpec := by
  have hH0 : BaseHeightSpec := Fact.out
  have hDB : DepthFunctionProperties := Fact.out
  have hLA : TubeDepthProperties := Fact.out
  have hX : MemMiddleDomainIffTubeCoords := Fact.out
  have hZX : ExtendedCoverCoordsPropertiesHold := Fact.out
  have hs : ∀ᶠ c in constantChoiceFilter, 0 ≤ c.initialDepth := eventually_constantChoiceFilter_iff.mpr (Eventually.of_forall fun _ =>
    (eventually_ge_atTop 0).mono fun _ h => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => h)
  unfold DepthCompatibilitySpec EventuallyForAllGluings
  unfold BaseHeightSpec EventuallyForAllGluings at hH0
  filter_upwards [hH0, hDB, tubeDepthProperties_iff_eventually.mp hLA, hs] with c hc hdb hlam hs1
  obtain ⟨C, hC, hCL⟩ := hc
  refine ⟨C, hC, ?_⟩
  have hT : Tendsto sixteenthRoot atTop atTop := tendsto_rpow_atTop (by norm_num)
  set K := max (max (2 * ((c.initialDepth + 1) / 2 - (tubeRadialLength - c.parameters.neckLength)) + 1) (3 * (c.initialDepth + 1) + 2)) (4 * (2 * c.initialDepth + 3))
  filter_upwards [hCL, hT.eventually_ge_atTop K, eventually_ge_atTop (1000 * c.parameters.neckLength), eventually_gt_atTop 0]
    with L hHL haM hLT hL0
  intro g hk hgL be hbe
  obtain ⟨h23e, h13e, hsm, -⟩ := hHL g hk hgL be hbe
  have hadm : g.IsAdmissible := ⟨hk ▸ hdb.1, by rw [hk, hgL]; exact hLT⟩
  rw [← hgL] at haM hL0
  have hK1 : 3 * (c.initialDepth + 1) / 2 + 1 ≤ sixteenthRoot g.depth / 2 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haM; linarith
  have hK2 : 2 * (2 * c.initialDepth + 3) ≤ sixteenthRoot g.depth / 2 := by
    have := le_trans (le_max_right _ _) haM; linarith
  have hK3 : (c.initialDepth + 1) / 2 - (tubeRadialLength - g.params.neckLength) < sixteenthRoot g.depth / 2 := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) haM; rw [hk]; linarith
  have hdom : ∀ (D : TubeFace) (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
      p ∈ tubeDomain c.parameters D := fun D p h1 h2 h3 h4 => ((hdb.2.2.2.2.2.2.2.2.2 D).2.1 p h1 h2 h3 h4).1
  refine ⟨isOpen_domainWithoutTube c g hbe.isOpen_cuspComplement hsm, expChart_mem_extendedCoverDomain c g hs1 hadm hZX hL0 h23e h13e hK3, ?_⟩
  intro x a hZ hbig hz
  rcases hZ with ⟨hMt, ⟨ha1, p, hp, j, htub, hw, hy⟩ | ⟨ha1, p, hp, j, k, htub, hn, hw, hy⟩⟩
  · exact depth_add_eq_logConformalFactor_of_horizontalDeck c g be hs1 hk hdb.1 hdom hlam hadm hX hL0 hbe h23e hK1 hK2 x a hMt ha1 p hp j htub hw hy hbig
  · exact depth_add_eq_logConformalFactor_of_horizontalNeg c g be hs1 hk hdb.1 hdom hlam hadm hX hL0 hbe h13e hK1 hK2 x a hMt ha1 p hp j k htub hn hw hy hz
      hbig

instance instFactDepthCompatibilitySpec
    [Fact BaseHeightSpec] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact MemMiddleDomainIffTubeCoords] [Fact ExtendedCoverCoordsPropertiesHold] : Fact DepthCompatibilitySpec :=
  ⟨depthCompatibilitySpec_holds⟩

end MonopoleEquations.BubbleGluing
