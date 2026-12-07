import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.FrameCarryingCoords
open BubbleGluing

theorem continuous_coord (i : Fin 4) : Continuous fun x : RealFourSpace => x i := by fun_prop
theorem contDiff_coord (i : Fin 4) : ContDiff ℝ ∞ fun x : RealFourSpace => x i := by fun_prop

theorem secondComplexCoord_eq (x : RealFourSpace) : secondComplexCoordinate x = (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
theorem evenCoordsToComplex_eq (x : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex x = (x 0 : ℂ) + (x 2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex]
theorem continuous_secondComplexCoord : Continuous secondComplexCoordinate := by
  have : secondComplexCoordinate = fun x : RealFourSpace => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := funext secondComplexCoord_eq
  rw [this]; fun_prop
theorem continuous_evenCoordsToComplex : Continuous TubeModelGeometry.evenCoordsToComplex := by
  have : TubeModelGeometry.evenCoordsToComplex = fun x : RealFourSpace => (x 0 : ℂ) + (x 2 : ℂ) * Complex.I := funext evenCoordsToComplex_eq
  rw [this]; fun_prop

theorem geometricChart_apply_one (a : DeformationData) (s : ℝ) (x : RealFourSpace) : a.pathGeometricChart s x 1 = x 1 := by simp [DeformationData.pathGeometricChart, geometricChart]
theorem snd_realFourSpaceToComplexPair_geometricChart (a : DeformationData) (s : ℝ) (x : RealFourSpace) : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = (realFourSpaceToComplexPair x).2 := by
  simp [DeformationData.pathGeometricChart, geometricChart, realFourSpaceToComplexPair]

theorem carriesFrameFunctionAt_of_imp {e e' : Frame} {f f' g g' : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {sg : ℝ} {x : RealFourSpace}
    (h : CarriesFrameFunctionAt e e' f f' φ sg x) (hg : ∀ y, f y = f' (φ y) → g y = g' (φ y)) :
    CarriesFrameFunctionAt e e' g g' φ sg x :=
  ⟨h.1, h.2.mono fun y hy => ⟨hy.1, hy.2.1, hg y hy.2.2⟩⟩

theorem frameChangeDerivative_pullbackFrame_comp {E E' : Frame} {Θ T : RealFourSpace → RealFourSpace} {y : RealFourSpace} (hΘ : DifferentiableAt ℝ Θ y)
    (hT : DifferentiableAt ℝ T (Θ y)) (hinv : (fderiv ℝ Θ y).IsInvertible) :
    frameChangeDerivative (pullbackFrame E Θ) E' (T ∘ Θ) y = frameChangeDerivative E E' T (Θ y) := by
  simp only [frameChangeDerivative, pullbackFrame, Function.comp_apply]
  rw [fderiv_comp y hT hΘ]
  ext v : 1
  simp [ContinuousLinearMap.comp_apply, hinv.self_apply_inverse]

theorem carriesFrameFunctionAt_productCoord_geometricChart (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hTh : DepthMapProperties a) (hS : ScheduleProperties a) (s : ℝ) (x0 : RealFourSpace)
    (hx0 : x0 ∈ a.domainAwayFromTube) (hsg : ∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s x0)), a.schedule s t = a.foldValue s)
    (hbig : 2 * a.constantData.kappa * a.depth < BubblingData.height (a.pathGeometricChart s x0) ∨ DeformationData.widthParameter s ≤ 0) (hIn : a.InStrip (a.foldValue s) 0 0 (secondComplexCoordinate x0)) :
    CarriesFrameFunctionAt (a.pulledBackFrame s) (potentialFrame (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s))) (a.pulledBackLogVolumeRatio s)
      (fun w => potentialLogVolume (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s)) w + a.productOffsetAlongPath s) (a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s) ∘ a.pathGeometricChart s) 1 x0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hS'⟩ := hS
  have hd : a.constantData.baseData.deformationTime ≤ a.foldValue s := (hS' s).2.1.1
  have hopen : IsOpen a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1
  have hΘc : ContinuousAt (a.pathGeometricChart s) x0 := ((hTh s).1 x0 hx0).2.1.self_of_nhds.continuousAt
  have hah : Tendsto (fun y => BubblingData.height (a.pathGeometricChart s y)) (𝓝 x0) (𝓝 (BubblingData.height (a.pathGeometricChart s x0))) := by
    have : ContinuousAt (fun y => BubblingData.height (a.pathGeometricChart s y)) x0 :=
      ((continuous_coord 0).neg.continuousAt).comp hΘc
    exact this
  have hz0 : secondComplexCoordinate x0 ∈ a.constantData.gluing.cuspComplement := hx0.1.1
  have hZ : ContinuousAt (fun z => (a.constantData.baseData.baseData (a.foldValue s)).coord z) (secondComplexCoordinate x0) := by
    have h1 : ContinuousOn (fun z => (a.constantData.baseData.baseData (a.foldValue s)).coord z) a.constantData.gluing.cuspComplement :=
      ok.baseGeometry.contDiffOn_coord.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨mem_univ _, hz⟩)
    exact h1.continuousAt (ok.baseGeometry.isOpen_cuspComplement.mem_nhds hz0)
  have hZt : Tendsto (fun y => |((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate y)).re|) (𝓝 x0)
      (𝓝 |((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x0)).re|) :=
    ((Complex.continuous_re.continuousAt.comp (hZ.comp continuous_secondComplexCoord.continuousAt))).abs
  have hIn' : |((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x0)).re| < π / a.constantData.baseData.periodScale (a.foldValue s) - a.constantData.baseData.stripMargin := by
    simpa [DeformationData.InStrip, GluingData.torusLattice] using hIn
  have ev : ∀ᶠ y in 𝓝 x0, y ∈ a.domainAwayFromTube ∧
      |((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate y)).re| < π / a.constantData.baseData.periodScale (a.foldValue s) - a.constantData.baseData.stripMargin ∧
      (2 * a.constantData.kappa * a.constantData.gluing.depth < BubblingData.height (a.pathGeometricChart s y) ∨ DeformationData.widthParameter s ≤ 0) ∧ a.schedule s (BubblingData.height (a.pathGeometricChart s y)) = a.foldValue s := by
    have e3 : ∀ᶠ y in 𝓝 x0, 2 * a.constantData.kappa * a.constantData.gluing.depth < BubblingData.height (a.pathGeometricChart s y) ∨ DeformationData.widthParameter s ≤ 0 := by
      rcases hbig with h | h
      · exact (hah.eventually (eventually_gt_nhds h)).mono fun y hy => Or.inl hy
      · exact Eventually.of_forall fun _ => Or.inr h
    exact (show ∀ᶠ y in 𝓝 x0, y ∈ a.domainAwayFromTube from hopen.mem_nhds hx0).and
      ((hZt.eventually (eventually_lt_nhds hIn')).and (e3.and (hah.eventually hsg)))
  have pt : ∀ y, (y ∈ a.domainAwayFromTube ∧
      |((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate y)).re| < π / a.constantData.baseData.periodScale (a.foldValue s) - a.constantData.baseData.stripMargin ∧
      (2 * a.constantData.kappa * a.constantData.gluing.depth < BubblingData.height (a.pathGeometricChart s y) ∨ DeformationData.widthParameter s ≤ 0) ∧ a.schedule s (BubblingData.height (a.pathGeometricChart s y)) = a.foldValue s) →
      ContDiffAt ℝ ∞ (a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s) ∘ a.pathGeometricChart s) y ∧
      CarriesFrameFunctionAtPoint (a.pulledBackFrame s) (potentialFrame (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s))) (a.pulledBackLogVolumeRatio s)
        (fun w => potentialLogVolume (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s)) w + a.productOffsetAlongPath s) (a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s) ∘ a.pathGeometricChart s) 1 y := by
    intro y hy
    have hU := (hTh s).1 y hy.1
    have hpr := ok.geometricChartProperties.exactStrip_of_abs_re_lt (DeformationData.widthParameter s) (a.foldValue s) hd (a.pathGeometricChart s y) hU.1
      (by rw [snd_realFourSpaceToComplexPair_geometricChart]; exact hy.2.1) hy.2.2.1
    have cT : ContDiffAt ℝ ∞ (a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s)) (a.pathGeometricChart s y) := hpr.1.self_of_nhds
    have cΘ : ContDiffAt ℝ ∞ (a.pathGeometricChart s) y := hU.2.1.self_of_nhds
    refine ⟨cT.comp y cΘ, ?_⟩
    have heS : a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s y) = a.constantData.frame (DeformationData.widthParameter s) (a.foldValue s) (a.pathGeometricChart s y) := by
      simp only [BubblingData.frameOfSchedule, hy.2.2.2]
    have hfS : a.pulledBackLogVolumeRatio s y = a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.foldValue s) (a.pathGeometricChart s y) := by
      simp only [DeformationData.pulledBackLogVolumeRatio, BubblingData.logVolumeRatioOfSchedule, Function.comp_apply, hy.2.2.2]
    have hchg : frameChangeDerivative (a.pulledBackFrame s) (potentialFrame (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s))) (a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s) ∘ a.pathGeometricChart s) y =
        frameChangeDerivative (a.constantData.frame (DeformationData.widthParameter s) (a.foldValue s)) (potentialFrame (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s))) (a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s))
          (a.pathGeometricChart s y) := by
      rw [DeformationData.pulledBackFrame, frameChangeDerivative_pullbackFrame_comp (cΘ.differentiableAt (by simp)) (cT.differentiableAt (by simp)) hU.2.2.1]
      simp only [frameChangeDerivative, heS]
    obtain ⟨c1, c2, c3⟩ := hpr.2
    refine ⟨hchg ▸ c1, hchg ▸ c2, ?_⟩
    rw [hfS, c3]; rfl
  exact ⟨ev.mono fun y hy => (pt y hy).1, ev.mono fun y hy => (pt y hy).2⟩

def angleFunctionNegOne (y : RealFourSpace) : ℝ := 2 * ((-1 : ℤ) : ℝ) / 3 * TubeModelGeometry.argStep (y 0)

theorem angleFunctionNegOne_eventuallyEq_const (arg : TubeModelGeometry.ArgumentFormProperties) (y : RealFourSpace) (hy : 1 < |y 0|) : angleFunctionNegOne =ᶠ[𝓝 y] fun _ => angleFunctionNegOne y := by
  rcases lt_abs.mp hy with h | h
  · filter_upwards [((continuous_coord 0).continuousAt (x := y)).eventually (eventually_gt_nhds h)] with y' hy'
    simp only [angleFunctionNegOne, (arg.angleStep_values _).1 hy'.le, (arg.angleStep_values _).1 h.le]
  · have h' : y 0 < -1 := by linarith
    filter_upwards [((continuous_coord 0).continuousAt (x := y)).eventually (eventually_lt_nhds h')] with y' hy'
    simp only [angleFunctionNegOne, (arg.angleStep_values _).2.1 hy'.le, (arg.angleStep_values _).2.1 h'.le]

theorem carriesFrameFunctionAt_holomorphicCoord (far : TubeModelGeometry.FarZonePotentialFrame) (arg : TubeModelGeometry.ArgumentFormProperties) (l ep : ℝ) (hl : 0 < l) (hep : 0 < ep) (y : RealFourSpace)
    (hr : 3 < evenCoordsNorm y) (h2 : -(TubeModelGeometry.invTubeRadius / 2) < y 2) :
    CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) l ep) (potentialFrame (TubeModelGeometry.logCosPotential l ep)) 0 (potentialLogVolume (TubeModelGeometry.logCosPotential l ep)) (TubeModelGeometry.holomorphicCoord l ep angleFunctionNegOne) 1 y := by
  obtain ⟨-, -, F⟩ := far (-1) l ep hl hep
  have hr' : 3 < ‖TubeModelGeometry.evenCoordsToComplex y‖ := hr
  obtain ⟨-, -, gen, F3⟩ := F y (by linarith)
  by_cases hy2 : 0 < y 2
  · exact (F3 hr').1 hy2
  · have h0 : 1 < |y 0| := by
      have hn := Complex.norm_le_abs_re_add_abs_im (TubeModelGeometry.evenCoordsToComplex y)
      have hre : (TubeModelGeometry.evenCoordsToComplex y).re = y 0 := rfl
      have him : (TubeModelGeometry.evenCoordsToComplex y).im = y 2 := rfl
      rw [hre, him] at hn
      have : |y 2| < 1 := by
        rw [abs_lt]; constructor <;> simp [TubeModelGeometry.invTubeRadius] at h2 ⊢ <;> linarith
      linarith
    apply gen angleFunctionNegOne
    · exact Eventually.of_forall fun _ =>
        (contDiff_const.mul (arg.contDiff.2.comp (contDiff_coord 0))).contDiffAt
    · have o1 : ∀ᶠ y' in 𝓝 y, 1 < |y' 0| :=
        (((continuous_coord 0).abs).continuousAt (x := y)).eventually (eventually_gt_nhds h0)
      have o2 : ∀ᶠ y' in 𝓝 y, 3 < ‖TubeModelGeometry.evenCoordsToComplex y'‖ :=
        ((continuous_evenCoordsToComplex.norm).continuousAt (x := y)).eventually (eventually_gt_nhds hr')
      filter_upwards [o1, o2] with y' h1 h3
      rw [(angleFunctionNegOne_eventuallyEq_const arg y' h1).fderiv_eq, (arg.form_eq_fderiv_step_of_three_lt_norm y' h3).2.2 h1]
      simp

theorem productCoord_comp_eq_holomorphicCoord (a : DeformationData) (s : ℝ) (ψ : RealFourSpace → RealFourSpace) (y' : RealFourSpace) (h1 : ψ y' 1 = y' 3)
    (hZ : (a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate (ψ y')) =
      2 * ((TubeModelGeometry.arctanSinh (y' 0) / a.periodScale s : ℝ) + (y' 1 + 2 / 3 * TubeModelGeometry.argStep (y' 0) : ℝ) * Complex.I))
    (hah : BubblingData.height (a.pathGeometricChart s (ψ y')) = a.constantData.widthOfDepth (DeformationData.widthParameter s) 0 * (1 / 2 - TubeModelGeometry.arctanSinh (y' 2) / π)) :
    ((a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s) ∘ a.pathGeometricChart s) ∘ ψ) y' = TubeModelGeometry.holomorphicCoord (a.periodScale s) (a.angularPeriod s) angleFunctionNegOne y' := by
  have hz : (realFourSpaceToComplexPair (a.pathGeometricChart s (ψ y'))).2 = secondComplexCoordinate (ψ y') := snd_realFourSpaceToComplexPair_geometricChart a s (ψ y')
  simp only [Function.comp_apply, BubblingData.productCoord, hz, hZ, hah, geometricChart_apply_one, h1]
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace, TubeModelGeometry.holomorphicCoord, angleFunctionNegOne, DeformationData.angularPeriod] <;> (try simp only [div_div_eq_mul_div]) <;> ring

theorem exactCoordsCarryFrame (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hTh : DepthMapProperties a) (hS : ScheduleProperties a) (hsmooth : SmoothnessCondition a)
    (far : TubeModelGeometry.FarZonePotentialFrame) (arg : TubeModelGeometry.ArgumentFormProperties) (ca : CarriesFrameFunctionProperties) (cc : CarriesFrameFunctionCancelRight) : ExactCoordsCarryFrame a := by
  intro s ψ y hψ hr h2 hU hsg hbig hev
  have hS0 := hS
  obtain ⟨-, -, -, -, -, -, -, -, -, hS'⟩ := hS0
  have hl : 0 < a.periodScale s := (ok.baseGeometry.length_bounds_and_period (a.foldValue s) (hS' s).2.1.1).1
  have hep : 0 < a.angularPeriod s := (hS' s).2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := carriesFrameFunctionAt_holomorphicCoord far arg (a.periodScale s) (a.angularPeriod s) hl hep y hr h2
  have h1' : CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (a.periodScale s) (a.angularPeriod s)) (potentialFrame (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s))) (fun _ => a.productOffsetAlongPath s)
      (fun w => potentialLogVolume (TubeModelGeometry.logCosPotential (a.periodScale s) (a.angularPeriod s)) w + a.productOffsetAlongPath s)
      ((a.constantData.productCoord (DeformationData.widthParameter s) (a.foldValue s) ∘ a.pathGeometricChart s) ∘ ψ) 1 y := by
    refine carriesFrameFunctionAt_of_imp (ca.congr h1 ?_) fun y' hy' => ?_
    · filter_upwards [hev] with y' hy'
      exact productCoord_comp_eq_holomorphicCoord a s ψ y' hy'.1 hy'.2.2.1 hy'.2.2.2
    · simp only [Pi.zero_apply] at hy'
      rw [← hy']; ring
  have h2' := carriesFrameFunctionAt_productCoord_geometricChart a C₁ ok hTh hS s (ψ y) hU hsg hbig hev.self_of_nhds.2.1
  have hinv : ∀ᶠ y' in 𝓝 (ψ y), (a.pulledBackFrame s y').IsInvertible :=
    (show ∀ᶠ y' in 𝓝 (ψ y), y' ∈ a.domainAwayFromTube from (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1.mem_nhds hU).mono
      fun y' h => hsmooth.2.1 s y' h
  exact cc h1' h2' hψ hinv

end MonopoleEquations.FrameCarryingCoords

namespace MonopoleEquations.BubbleGluing
theorem exactCoordsCarryFrameForAdmissible [Fact GeometricChartPropertiesHold] [Fact SchedulePropertiesHold] [Fact SmoothnessConditionHolds] [Fact TubeModelGeometry.FarZonePotentialFrame] [Fact TubeModelGeometry.ArgumentFormProperties]
    [Fact CarriesFrameFunctionProperties] [Fact CarriesFrameFunctionCancelRight] : ExactCoordsCarryFrameForAdmissible := by
  have h := ((Fact.out : GeometricChartPropertiesHold).and_const (Fact.out : SchedulePropertiesHold)).and_const (Fact.out : SmoothnessConditionHolds)
  exact HoldsForAdmissibleData.mono h fun a _ C₁ _ ok hP =>
    FrameCarryingCoords.exactCoordsCarryFrame a C₁ ok hP.1.1 hP.1.2 hP.2 (@Fact.out TubeModelGeometry.FarZonePotentialFrame _) (@Fact.out TubeModelGeometry.ArgumentFormProperties _)
      (@Fact.out CarriesFrameFunctionProperties _) (@Fact.out CarriesFrameFunctionCancelRight _)

instance instFactExactCoordsCarryFrameForAdmissible
    [Fact GeometricChartPropertiesHold] [Fact SchedulePropertiesHold] [Fact SmoothnessConditionHolds] [Fact TubeModelGeometry.FarZonePotentialFrame] [Fact TubeModelGeometry.ArgumentFormProperties]
    [Fact CarriesFrameFunctionProperties] [Fact CarriesFrameFunctionCancelRight] : Fact ExactCoordsCarryFrameForAdmissible := ⟨exactCoordsCarryFrameForAdmissible⟩
end MonopoleEquations.BubbleGluing
