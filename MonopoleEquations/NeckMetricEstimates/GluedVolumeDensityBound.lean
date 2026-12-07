import MonopoleEquations.NeckMetricEstimates.VolumeChangeDeterminant
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace BubbleGluing
open VolumeChangeDeterminant

theorem volumeDensityBound [Fact ChartMapScalarBounds] [Fact ChartMetricMatrixBounds] [Fact CovariantUnderBaseDataChange] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] : VolumeDensityBound := by
  intro κ A CB c
  by_cases hCB : 1 ≤ CB
  swap
  · exact ⟨1, 0, le_rfl, fun K D hH => absurd hH.2.2.2.1 hCB⟩
  have hev := (((Fact.out : ChartMapScalarBounds) κ A CB hCB).and ((Fact.out : ChartMetricMatrixBounds) κ A CB hCB)).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨r, ⟨hS, hHm⟩, hr0⟩ := hev.exists
  have hr0 : 0 < r := hr0
  obtain ⟨-, C1, hC1, hb⟩ := hHm.1
  refine ⟨max 1 (√(24 * C1 ^ 4) / r ^ 4 * Real.exp CB), max 1 ((10 * CB / r) ^ 20), le_max_left _ _, ?_⟩
  intro K D hHyp hAL hκ hA hL p σ hσ x hx hah hXX
  have hNum : K.NumericalHypotheses := hHyp.1
  have hglue := hHyp.2.2.2.2.2.2.2
  have hZB : (realFourSpaceToComplexPair x).2 ∈ K.gluing.cuspComplement := hx.1
  obtain ⟨m, ψ, Zh, ph, Uh, bh, κ', hch, -⟩ := hglue.exists_chart σ hσ (realFourSpaceToComplexPair x).2 hx
  have hmem : σ ∈ (if σ ≤ K.baseData.deformationTime then Icc (σ - 1) (min (σ + 1) K.baseData.deformationTime) else {σ} : Set ℝ) := by
    split_ifs with h
    · exact ⟨by linarith, le_min (by linarith) h⟩
    · exact mem_singleton σ
  have hL1 : 1 ≤ K.gluing.depth := le_trans (le_max_left _ _) hL
  have hLpos : 0 < K.gluing.depth := by linarith
  have hbig : 10 * CB / r ≤ K.gluing.depth ^ (1 / 20 : ℝ) := by
    have h1 : 10 * CB / r = ((10 * CB / r) ^ 20) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hL) (by norm_num)
  have hHA := ((Fact.out : StandingHypothesesConsequences) K D CB hHyp).1
  let I : ScaledChart := ⟨K, σ, (if σ ≤ K.baseData.deformationTime then Icc (σ - 1) (min (σ + 1) K.baseData.deformationTime) else {σ} : Set ℝ),
    m, ψ, Zh, ph, Uh, bh, κ', p, x, r⟩
  have hGood : I.IsAdmissible κ A CB r :=
    { numericalHypotheses_and_params_eq := ⟨hNum, hκ, hA, rfl⟩
      baseChart := hch
      time_mem_window := hmem
      depth_bounds_and_isOpen := ⟨fun z hz => ⟨(hHA z hz).1, (hHA z hz).2.1, (hHA z hz).2.2.1⟩, hglue.isOpen_cuspComplement⟩
      height_ge_and_shiftedHeight_le := ⟨hah, hXX⟩
      constant_div_radius_le := hbig }
  let Ig : AdmissibleChart κ A CB r := ⟨I, hGood⟩
  have hPtl : (I.baseChartData σ).IsRegularPoint p 0 (I.localChart 0) :=
    ((hS.1 Ig).2.2.2.2 0 (mem_ball_self one_pos)).2.2.2.1 σ hmem
  have hu : I.localChart 0 = complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1, 0) := by
    show complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1 + r * BubblingData.height x * (realFourSpaceToComplexPair (0 : RealFourSpace)).1 -
      (ph (σ, r * (realFourSpaceToComplexPair (0 : RealFourSpace)).2) - ph (σ, 0)) -
      ((κ' (r * (realFourSpaceToComplexPair (0 : RealFourSpace)).2) - κ' 0 : ℝ) : ℂ) * Complex.I, r * (realFourSpaceToComplexPair (0 : RealFourSpace)).2) = _
    rw [realFourSpaceToComplexPair_zero]; simp
  have hu2 : (realFourSpaceToComplexPair (I.localChart 0)).2 = 0 := by rw [hu, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hlift : BubblingData.baseMapLift ψ (I.localChart 0) = x := by
    rw [hu]; simp [BubblingData.baseMapLift, hch.map_zero]
  have hMM : 0 < K.widthAt p x := by
    have := hNum.1
    unfold BubblingData.widthAt BubblingData.widthOfDepth BubblingData.fullWidth; positivity
  have hLr : 0 < K.gluing.depth ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hUG : x ∈ K.gluingRegion p := ⟨hZB, by linarith, by linarith⟩
  obtain ⟨hPt, hLow⟩ := hAL.2 p σ x hUG
  have hcar0 := hch.carriesHolomorphicallyAt σ hmem 0 (mem_ball_self one_pos)
  have hcov := (Fact.out : CovariantUnderBaseDataChange) K (chartBaseData Zh ph Uh κ' σ) (K.baseData.baseData σ) (K.baseData.depth ∘ ψ) K.baseData.depth ψ p (I.localChart 0) 0 c
    hNum hPtl (by rw [hlift]; exact hPt) (by rw [hu2]; exact hcar0) (Eventually.of_forall fun _ => rfl)
  have hΦ : (fun y => BubblingData.baseMapLift ψ y + complexPairToRealFourSpace (((0 : ℝ) : ℂ) * Complex.I, 0)) = BubblingData.baseMapLift ψ := by
    funext y; simp [complexPairToRealFourSpace_zero]
  simp only [Complex.ofReal_zero, zero_mul, complexPairToRealFourSpace_zero, add_zero] at hcov
  obtain ⟨-, hiff, hcarP⟩ := hcov
  have hLowl : (I.baseChartData σ).IsUniformlyPositive p 0 (I.localChart 0) c := hiff.mpr (by rw [hlift]; exact hLow)
  have hLinO := (hcarP hLowl).1
  obtain ⟨G, h, hGa, hG0, -, hψsm, hevG⟩ := hcar0
  have hψd : DifferentiableAt ℝ ψ 0 := hψsm.self_of_nhds.differentiableAt (by simp)
  have hthx := (Fact.out : CoframeSpec) K p σ x hNum hPt
  have hinv := frameOfMetricCalculus_holds.isInvertible_frameOfMetric (θ := K.widthShiftedCoframe p σ) (H := K.blendedMetricMatrix p σ) (x := x) hthx.2.1 hLow.1.1
  have hvc : (K.frame p σ).volumeDensity x * |(fderiv ℝ ψ 0).det| =
      ((K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).frame p 0).volumeDensity (I.localChart 0) := by
    have := volumeDensity_mul_abs_det_fderiv hLinO (by rw [hlift]; exact hinv.1)
    rw [hlift, det_fderiv_baseMapLift (by rw [hu2]; exact hψd), hu2] at this
    exact this
  have hthl := (Fact.out : CoframeSpec) (K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)) p 0 (I.localChart 0) hNum hPtl
  have hvl := (frameOfMetricCalculus_holds.isInvertible_frameOfMetric hthl.2.1 hLowl.1.1).2.2
  have hidZ : (fun y => Zh (σ, y)) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with y hy
    exact hch.coord_base_eq y hy
  have hdetη : ((K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).widthShiftedCoframe p 0 (I.localChart 0)).det = 1 := by
    rw [hthl.2.2.1, hu2]
    show (fderiv ℝ (fun y => Zh (σ, y)) 0).det = 1
    rw [hidZ.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  rw [hdetη, abs_one, mul_one] at hvl
  have ha0 : 0 < BubblingData.height x := by linarith
  have hbd : ‖I.scaledBlendedMetricMatrix (σ, 0)‖ ≤ C1 := by
    have := hb Ig (σ, 0) ⟨hmem, mem_ball_self one_pos⟩ 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  have hdetSc : I.scaling.det = (r * BubblingData.height x * r) ^ 2 := by
    rw [ScaledChart.scaling, (multiplicityCalculus.realMatrixActionCLM_spec _ 1).2.1, Matrix.det_fin_two_of]
    show (r * BubblingData.height x * r - 0 * 0) ^ 2 = _
    ring
  have hdetI : (I.scaledBlendedMetricMatrix (σ, 0)).det =
      ((r * BubblingData.height x * r) ^ 2) ^ 2 * ((K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).blendedMetricMatrix p 0 (I.localChart 0)).det := by
    show (I.scaling ∘L (I.baseChartData σ).blendedMetricMatrix I.exponent 0 (I.localChart 0) ∘L I.scaling).det = _
    rw [det_comp, det_comp, hdetSc]
    show _ = _ * ((I.baseChartData σ).blendedMetricMatrix I.exponent 0 (I.localChart 0)).det
    ring
  have hM : (I.scaledBlendedMetricMatrix (σ, 0)).det ≤ 24 * C1 ^ 4 :=
    (le_abs_self _).trans ((abs_det_le_mul_norm_pow_four _).trans (by gcongr))
  have hs : 0 < (r * BubblingData.height x * r) ^ 2 := by positivity
  have hdH : ((K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).blendedMetricMatrix p 0 (I.localChart 0)).det ≤
      24 * C1 ^ 4 / ((r * BubblingData.height x * r) ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← hdetI]; exact hM
  have hvlb : ((K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).frame p 0).volumeDensity (I.localChart 0) ≤
      √(24 * C1 ^ 4) / (r ^ 4 * BubblingData.height x ^ 2) := by
    refine (le_of_eq hvl).trans ?_
    calc _ ≤ √(24 * C1 ^ 4 / ((r * BubblingData.height x * r) ^ 2) ^ 2) := Real.sqrt_le_sqrt hdH
      _ = √(24 * C1 ^ 4) / (r ^ 4 * BubblingData.height x ^ 2) := by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le]; ring
  have hψ0 : ψ 0 = (realFourSpaceToComplexPair x).2 := hch.map_zero
  have hZd : DifferentiableAt ℝ (K.baseData.baseData σ).coord (ψ 0) := by
    rw [hψ0]; exact hPt.1.1.self_of_nhds.differentiableAt (by simp)
  have hk := det_fderiv_of_eventually_comp_eq_analytic (Zh := fun y => Zh (σ, y)) (Z := (K.baseData.baseData σ).coord) hidZ hGa hψd hZd
    (hevG.mono fun y hy => hy.1)
  have hUrel : (K.baseData.baseData σ).logDensity (ψ 0) + 2 * logNorm (deriv G (Zh (σ, 0))) = Uh (σ, 0) := hevG.self_of_nhds.2.1
  have hexp := exp_mul_norm_sq_eq_exp_of_add_logNorm hG0 hUrel
  rw [hψ0] at hk hexp
  have hUh : |Uh (σ, 0)| ≤ CB := by
    have := (hch.jetBound.2.2.1 (σ, 0) ⟨hmem, mem_ball_self one_pos⟩).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this
  refine le_max_one_mul_div_of_bounds hvc hk (by have := norm_pos_iff.mpr hG0; positivity) (abs_nonneg _) (abs_nonneg _) hexp
    (Real.exp_pos _) ?_ hvlb (inv_nonneg.mpr (abs_nonneg _)) (by positivity) (by positivity)
    (Real.sqrt_nonneg _) (Real.exp_pos _)
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith [neg_abs_le (Uh (σ, 0))])

instance instFactGluedVolume [Fact ChartMapScalarBounds] [Fact ChartMetricMatrixBounds] [Fact CovariantUnderBaseDataChange]
    [Fact CoframeSpec] [Fact StandingHypothesesConsequences] : Fact VolumeDensityBound := ⟨volumeDensityBound⟩
end BubbleGluing
end MonopoleEquations
