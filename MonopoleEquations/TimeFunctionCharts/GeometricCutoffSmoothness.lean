import MonopoleEquations.TimeFunctionCharts.TimeFunctionPieceSmoothness
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.TimeFunctionSmoothness
open MonopoleEquations.BubbleGluing

theorem contDiffAt_geometricCutoff_comp_geometricChart {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hL : 1 ≤ a.depth) (hG : GeometricProperties a) (hT : DepthMapProperties a) (s : ℝ)
    {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : ContDiffAt ℝ ∞ (fun y => a.geometricCutoff s (a.pathGeometricChart s y)) x := by
  obtain ⟨-, -, -, -, -, -, -, hA, hκ, -⟩ := ok.constant_bounds
  have hΘ : ContDiffAt ℝ ∞ (a.pathGeometricChart s) x := ((hT s).1 x hx).2.1.self_of_nhds
  obtain ⟨gz, -, gbe, -, gMM, -, gt, -⟩ := hG.2.2.2.2.2.2.1 s x (mem_domainWithoutTube_of_mem hx).1
  have hah : ContDiffAt ℝ ∞ (fun y => BubblingData.height (a.pathGeometricChart s y)) x :=
    ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.contDiffAt.comp x hΘ).neg
  have hahp : 0 < BubblingData.height (a.pathGeometricChart s x) := by
    have := (gt 0 (div_nonneg (by linarith) (by norm_num))).1 (logConformalFactor_pos hL hx); linarith
  have hbe : ContDiffAt ℝ ∞ (fun y => a.constantData.baseDepth (a.pathGeometricChart s y)) x := by
    have h1 : ContDiffAt ℝ ∞ a.constantData.baseData.depth (secondComplexCoordinate (a.pathGeometricChart s x)) :=
      ok.baseGeometry.contDiffOn_depth_contDiff_length_coeff.1.contDiffAt (ok.baseGeometry.isOpen_cuspComplement.mem_nhds (by rw [gz]; exact (mem_domainWithoutTube_of_mem hx).1))
    exact h1.comp x (contDiff_secondComplexCoord.contDiffAt.comp x hΘ)
  have hbep : 0 < a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s x) := by
    have := depth_secondComplexCoord_nonneg ok hx
    have e : a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) := gbe
    rw [e]; linarith
  have hMMp : 0 < a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by
    have : (0 : ℝ) < a.depth := by linarith
    change 2 * a.depth ≤ _ at gMM
    linarith
  have hLp : (0 : ℝ) < a.depth := by linarith
  have hAb : ContDiffAt ℝ ∞ (fun y => a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y)) x := contDiffAt_const.add hbe
  have hq : ContDiffAt ℝ ∞ (fun y => Real.log (a.constantData.kappa * a.depth / (a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y)))) x :=
    (contDiffAt_const.div hAb hbep.ne').log (div_pos (mul_pos hκ hLp) hbep).ne'
  have hMM : ContDiffAt ℝ ∞ (fun y => a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s y)) x := by
    have : ContDiffAt ℝ ∞ (fun y => a.constantData.fullWidth * Real.exp (a.constantData.widthExponent (DeformationData.widthParameter s) * Real.smoothTransition
        (Real.log (a.constantData.kappa * a.depth / (a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y))) / (Real.log a.depth / 2)))) x :=
      contDiffAt_const.mul (contDiffAt_const.mul (contDiff_smoothTransition.contDiffAt.comp x (hq.div_const _))).exp
    exact this
  have hlah : ContDiffAt ℝ ∞ (fun y => Real.log (BubblingData.height (a.pathGeometricChart s y))) x := hah.log hahp.ne'
  have hlbe : ContDiffAt ℝ ∞ (fun y => Real.log (a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y))) x := hAb.log hbep.ne'
  have hwS : ContDiffAt ℝ ∞ (fun y => a.seamCutoff (a.pathGeometricChart s y)) x := by
    have : ContDiffAt ℝ ∞ (fun y => Real.smoothTransition (Real.log (BubblingData.height (a.pathGeometricChart s y)) - 3 * Real.log a.depth + 2) *
        Real.smoothTransition (7 / 2 * Real.log a.depth + 2 - Real.log (BubblingData.height (a.pathGeometricChart s y))) *
        Real.smoothTransition (Real.log a.depthThreshold + 2 - Real.log (a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y)))) x :=
      ((contDiff_smoothTransition.contDiffAt.comp x ((hlah.sub contDiffAt_const).add contDiffAt_const)).mul
        (contDiff_smoothTransition.contDiffAt.comp x (contDiffAt_const.sub hlah))).mul
        (contDiff_smoothTransition.contDiffAt.comp x (contDiffAt_const.sub hlbe))
    exact this
  have hq2 : ContDiffAt ℝ ∞ (fun y => Real.log ((a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y)) / (a.constantData.kappa * √a.depth))) x :=
    (hAb.div_const _).log (div_pos hbep (mul_pos hκ (Real.sqrt_pos.2 hLp))).ne'
  have hr1 : ContDiffAt ℝ ∞ (fun y => BubblingData.height (a.pathGeometricChart s y) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s y)) x :=
    hah.div hMM hMMp.ne'
  have hr2 : ContDiffAt ℝ ∞ (fun y => a.constantData.oppositeHeight (DeformationData.widthParameter s) (a.pathGeometricChart s y) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s y)) x := by
    have : ContDiffAt ℝ ∞ (fun y => (a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s y) - a.constantData.baseDepth (a.pathGeometricChart s y) - BubblingData.height (a.pathGeometricChart s y)) /
        a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s y)) x := ((hMM.sub hbe).sub hah).div hMM hMMp.ne'
    exact this
  have hwK : ContDiffAt ℝ ∞ (fun y => a.dislocationCutoff (DeformationData.widthParameter s) (a.pathGeometricChart s y)) x := by
    have : ContDiffAt ℝ ∞ (fun y =>
        Real.smoothTransition (Real.log ((a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y)) / (a.constantData.kappa * √a.depth)) + 3) *
        Real.smoothTransition (Real.log (a.constantData.kappa * a.depth / (a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s y))) + 3) *
        Real.smoothTransition (4 * (BubblingData.height (a.pathGeometricChart s y) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s y)) / a.constantData.kappa - 2) *
        Real.smoothTransition (4 * (a.constantData.oppositeHeight (DeformationData.widthParameter s) (a.pathGeometricChart s y) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s y)) / a.constantData.kappa - 2)) x :=
      (((contDiff_smoothTransition.contDiffAt.comp x (hq2.add contDiffAt_const)).mul
        (contDiff_smoothTransition.contDiffAt.comp x (hq.add contDiffAt_const))).mul
        (contDiff_smoothTransition.contDiffAt.comp x (((contDiffAt_const.mul hr1).div_const _).sub contDiffAt_const))).mul
        (contDiff_smoothTransition.contDiffAt.comp x (((contDiffAt_const.mul hr2).div_const _).sub contDiffAt_const))
    exact this
  show ContDiffAt ℝ ∞ (fun y => (if s ≤ 1 / 6 then 1 - a.seamCutoff (a.pathGeometricChart s y) else 1) *
    (if s ≤ 4 / 6 then 1 - a.dislocationCutoff (DeformationData.widthParameter s) (a.pathGeometricChart s y) else 1)) x
  apply ContDiffAt.mul
  · by_cases h : s ≤ 1 / 6
    · simp only [h, ↓reduceIte]; exact contDiffAt_const.sub hwS
    · simp only [h, ↓reduceIte]; exact contDiffAt_const
  · by_cases h : s ≤ 4 / 6
    · simp only [h, ↓reduceIte]; exact contDiffAt_const.sub hwK
    · simp only [h, ↓reduceIte]; exact contDiffAt_const

theorem timeFunctionSmooth_of_largeParameters {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (hG : GeometricProperties a) (hRm : CutoffFunctionProperties) (hS : RadiusCutoffStripFormula a)
    (hT : DepthMapProperties a) (hCut : TubeModelGeometry.CutoffCoordinateBounds) : TimeFunctionSmooth a := by
  have ok := hB.1
  have hL := hB.2.2.2.1
  have hR1 := hB.2.1
  have hst : ContDiff ℝ ∞ (fun s : ℝ => staggeredStep 6 s) := by
    unfold staggeredStep; exact contDiff_smoothTransition.comp (by fun_prop)
  refine ⟨fun x hx => (contDiffAt_initialTimeFunction ok hL hRm hx).contDiffWithinAt,
    fun x hx => (contDiffAt_terminalTimeFunction ok hR1 hRm hS hx).contDiffWithinAt,
    fun x hx => (contDiffAt_prongCutoff ok hCut hS hx).contDiffWithinAt, ?_, fun s x hx => ?_⟩
  · rintro ⟨s, x⟩ ⟨-, hx⟩
    have hs : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => staggeredStep 6 z.1) (s, x) :=
      hst.contDiffAt.comp (s, x) contDiffAt_fst
    have hb : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => a.initialTimeFunction z.2) (s, x) :=
      (contDiffAt_initialTimeFunction ok hL hRm hx).comp (s, x) contDiffAt_snd
    have ht : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => a.terminalTimeFunction z.2) (s, x) :=
      (contDiffAt_terminalTimeFunction ok hR1 hRm hS hx).comp (s, x) contDiffAt_snd
    exact (((contDiffAt_const.sub hs).mul hb).add (hs.mul ht)).contDiffWithinAt
  · exact ((contDiffAt_prongCutoff ok hCut hS hx).mul (contDiffAt_geometricCutoff_comp_geometricChart ok hL hG hT s hx)).contDiffWithinAt

end MonopoleEquations.TimeFunctionSmoothness
