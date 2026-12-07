import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.TimeFunctionSmoothness
open MonopoleEquations.BubbleGluing

theorem contDiff_secondComplexCoord : ContDiff ℝ ∞ (fun x : RealFourSpace => secondComplexCoordinate x) := by
  have e : (fun x : RealFourSpace => secondComplexCoordinate x) = fun x => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
  rw [e]
  have h2 : ContDiff ℝ ∞ (fun x : RealFourSpace => x 2) := by fun_prop
  have h3 : ContDiff ℝ ∞ (fun x : RealFourSpace => x 3) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h2).add ((Complex.ofRealCLM.contDiff.comp h3).mul contDiff_const)

theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff

theorem mem_domainWithoutTube_of_mem {a : DeformationData} {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := hx.1

theorem domainAwayFromTube_mem_nhds {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : a.domainAwayFromTube ∈ 𝓝 x :=
  (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1.mem_nhds hx

theorem logConformalFactor_pos {a : DeformationData} (hL : 1 ≤ a.depth) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : 0 < logConformalFactor a.constantData.constants a.constantData.gluing x := by
  have h1 : sixteenthRoot a.constantData.gluing.depth < logConformalFactor a.constantData.constants a.constantData.gluing x := (mem_domainWithoutTube_of_mem hx).2.2
  have h2 : 0 ≤ sixteenthRoot a.constantData.gluing.depth := Real.rpow_nonneg (by change 0 ≤ a.depth; linarith) _
  linarith

theorem depth_secondComplexCoord_nonneg {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : 0 ≤ a.constantData.baseData.depth (secondComplexCoordinate x) :=
  (ok.lowest_order_estimate.2.2.2 _ (mem_domainWithoutTube_of_mem hx).1).2.1

theorem contDiffAt_logConformalFactor {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) :
    ContDiffAt ℝ ∞ (logConformalFactor a.constantData.constants a.constantData.gluing) x := by
  have h1 : ContDiffAt ℝ ∞ (piecewiseDepth a.constantData.constants a.constantData.gluing) (secondComplexCoordinate x) :=
    ok.lowest_order_estimate.2.2.1.contDiffAt (ok.baseGeometry.isOpen_cuspComplement.mem_nhds (mem_domainWithoutTube_of_mem hx).1)
  have h2 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate y)) x := h1.comp x contDiff_secondComplexCoord.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => y 0) x := by fun_prop
  exact h2.sub h3

theorem contDiffAt_depth_secondComplexCoord {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) :
    ContDiffAt ℝ ∞ (fun y => a.constantData.baseData.depth (secondComplexCoordinate y)) x :=
  (ok.baseGeometry.contDiffOn_depth_contDiff_length_coeff.1.contDiffAt (ok.baseGeometry.isOpen_cuspComplement.mem_nhds (mem_domainWithoutTube_of_mem hx).1)).comp x contDiff_secondComplexCoord.contDiffAt

theorem contDiffAt_initialTimeFunction {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hL : 1 ≤ a.depth) (hRm : CutoffFunctionProperties) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) :
    ContDiffAt ℝ ∞ a.initialTimeFunction x := by
  obtain ⟨hCB, -, hC, -, -, -, -, hA, -, -⟩ := ok.constant_bounds
  have hl := contDiffAt_logConformalFactor ok hx
  have hlp := logConformalFactor_pos hL hx
  have hb := contDiffAt_depth_secondComplexCoord ok hx
  have hbp := depth_secondComplexCoord_nonneg ok hx
  have hL4 : 0 < a.depth ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hL10 : 0 < a.depth ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hB2 : 0 < a.depthThreshold := by unfold DeformationData.depthThreshold; linarith
  have hAl : ContDiffAt ℝ ∞ (fun y => a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y) x := contDiffAt_const.add hl
  have f1 : ContDiffAt ℝ ∞ (fun y => ramp (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y) / a.depth ^ (1 / 4 : ℝ)))) x :=
    hRm.contDiff_ramp.contDiffAt.comp x ((hAl.div_const _).log (div_pos (by linarith) hL4).ne')
  have f2 : ContDiffAt ℝ ∞ (fun y => ramp (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y)))) x :=
    hRm.contDiff_ramp.contDiffAt.comp x ((contDiffAt_const.div hAl (by linarith)).log (div_pos hL10 (by linarith)).ne')
  have f3 : ContDiffAt ℝ ∞ (fun y => ramp (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate y)) / a.depthThreshold))) x :=
    hRm.contDiff_ramp.contDiffAt.comp x (((contDiffAt_const.add hb).div_const _).log (div_pos (by linarith) hB2).ne')
  have hD : ContDiffAt ℝ ∞ a.rampedLogDistance x := ((f1.add f2).add f3).div_const _
  exact contDiffAt_const.sub ((hRm.cap_properties a.capRadius).1.contDiffAt.comp x hD)

theorem contDiffAt_terminalTimeFunction {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hR1 : 5 * a.constant + 20 ≤ a.radiusOffset) (hRm : CutoffFunctionProperties)
    (hS : RadiusCutoffStripFormula a) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : ContDiffAt ℝ ∞ a.terminalTimeFunction x := by
  obtain ⟨-, -, hC, -, hR, -, -, -, -, -⟩ := ok.constant_bounds
  obtain ⟨hTs, -, -, -, hTv⟩ := hRm.timeProfile_properties a hC hR
  have hU := domainAwayFromTube_mem_nhds ok hx
  by_cases hI : ∃ j k : ℤ, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)
  · obtain ⟨j, k, hjk⟩ := hI
    obtain ⟨-, hsm, hev, -⟩ := (hS x (mem_domainWithoutTube_of_mem hx)).1 j k hjk
    have hEq : ∀ᶠ y in 𝓝 x, a.radius y = ‖a.stripHeightPoint j k y‖ := by
      filter_upwards [hev, hU] with y hy hyU
      exact ((hS y (mem_domainWithoutTube_of_mem hyU)).1 j k hy).2.2.2.1
    have hnc : ContDiffAt ℝ ∞ (a.stripHeightPoint j k) x := hsm.self_of_nhds
    by_cases hs : ‖a.stripHeightPoint j k x‖ < a.radiusOffset - 5 * a.constant
    · have hev2 : ∀ᶠ y in 𝓝 x, ‖a.stripHeightPoint j k y‖ < a.radiusOffset - 5 * a.constant :=
        hnc.continuousAt.norm.eventually (eventually_lt_nhds hs)
      refine (contDiffAt_const (c := (-9 / 2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hEq, hev2] with y h1 h2
      show a.timeOfRadius (a.radius y) = -9 / 2
      rw [h1]; exact (hTv _).2.2.2.1 h2.le
    · push Not at hs
      have hne : a.stripHeightPoint j k x ≠ 0 := by
        intro h; rw [h, norm_zero] at hs; linarith
      have h1 : ContDiffAt ℝ ∞ (fun y => a.timeOfRadius ‖a.stripHeightPoint j k y‖) x :=
        hTs.contDiffAt.comp x ((contDiffAt_norm ℝ hne).comp x hnc)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hEq] with y hy
      show a.timeOfRadius (a.radius y) = _
      rw [hy]
  · push Not at hI
    have h2 := (hS x (mem_domainWithoutTube_of_mem hx)).2.1 hI
    refine (contDiffAt_const (c := a.capRadius + 2)).congr_of_eventuallyEq ?_
    filter_upwards [h2] with y hy
    show a.timeOfRadius (a.radius y) = a.capRadius + 2
    exact (hTv _).2.2.2.2.1 (by linarith [hy.1])

theorem contDiffAt_prongCutoff {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hCut : TubeModelGeometry.CutoffCoordinateBounds)
    (hS : RadiusCutoffStripFormula a) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : ContDiffAt ℝ ∞ a.prongCutoff x := by
  obtain ⟨⟨K, -, hz, -⟩, -⟩ := hCut
  have hU := domainAwayFromTube_mem_nhds ok hx
  by_cases hI : ∃ j k : ℤ, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)
  · obtain ⟨j, k, hjk⟩ := hI
    obtain ⟨-, hsm, hev, -⟩ := (hS x (mem_domainWithoutTube_of_mem hx)).1 j k hjk
    have h1 : ContDiffAt ℝ ∞ (fun y => TubeModelGeometry.outerCutoff (a.stripHeightPoint j k y)) x :=
      hz.1.contDiffAt.comp x hsm.self_of_nhds
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev, hU] with y hy hyU
    exact ((hS y (mem_domainWithoutTube_of_mem hyU)).1 j k hy).2.2.2.2.1
  · push Not at hI
    have h2 := (hS x (mem_domainWithoutTube_of_mem hx)).2.1 hI
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h2] with y hy
    exact hy.2

end MonopoleEquations.TimeFunctionSmoothness
