import MonopoleEquations.CollarDepthCharts.SliceMonotonicity
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DepthChartInverse
open MonopoleEquations.BubbleGluing

structure DepthSmoothnessConditions (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (cW : ℝ) : Prop where
  contDiffOn_piecewiseDepth : ContDiffOn ℝ ∞ (piecewiseDepth c g) g.cuspComplement
  contDiffOn_depthShift : ContDiffOn ℝ ∞ be g.cuspComplement
  denominator_add_ne_zero : ∀ z ∈ g.cuspComplement, heightExcess c g be z + g.depth / 10 ^ 6 ≠ 0
  lengthOffset_add_ne_zero : ∀ z ∈ g.cuspComplement, c.lengthOffset + be z ≠ 0
  mul_depth_ne_zero : cW * g.depth ≠ 0

theorem contDiffOn_firstCoordOfTransform (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW : ℝ) (h : DepthSmoothnessConditions c g be cW) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => firstCoordOfTransform c g be S cW q.1 q.2.1 q.2.2) (univ ×ˢ (g.cuspComplement ×ˢ univ)) := by
  set T : Set (ℝ × ℂ × ℝ) := univ ×ˢ (g.cuspComplement ×ˢ univ)
  have hmz : MapsTo (fun q : ℝ × ℂ × ℝ => q.2.1) T g.cuspComplement := fun q hq => hq.2.1
  have fz : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => piecewiseDepth c g q.2.1) T :=
    h.contDiffOn_piecewiseDepth.comp (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => q.2.1)).contDiffOn hmz
  have fb : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => be q.2.1) T :=
    h.contDiffOn_depthShift.comp (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => q.2.1)).contDiffOn hmz
  have fs : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => q.2.2) T := by fun_prop
  have fy : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => q.1) T := by fun_prop
  have fD : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => heightExcess c g be q.2.1) T :=
    (fz.add (fb.div_const 2)).sub contDiffOn_const
  have fp : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => c.lengthOffset + (piecewiseDepth c g q.2.1 - q.2.2) + be q.2.1 / 2) T :=
    (contDiffOn_const.add (fz.sub fs)).add (fb.div_const 2)
  have fu : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => (c.lengthOffset + (piecewiseDepth c g q.2.1 - q.2.2) + be q.2.1 / 2 - g.depth / 10 ^ 6) /
      ((1 + 1 / 10 ^ 6) * (heightExcess c g be q.2.1 + g.depth / 10 ^ 6))) T :=
    (fp.sub contDiffOn_const).div (contDiffOn_const.mul (fD.add contDiffOn_const))
      (fun q hq => mul_ne_zero (by norm_num) (h.denominator_add_ne_zero _ hq.2.1))
  have fP : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ =>
      firstStepDepth S (heightExcess c g be q.2.1) (g.depth / 10 ^ 6) (c.lengthOffset + (piecewiseDepth c g q.2.1 - q.2.2) + be q.2.1 / 2)) T :=
    fp.sub (fD.mul (S.contDiff_nearIsometricStep.comp_contDiffOn fu))
  have fl : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => Real.log (cW * g.depth / (c.lengthOffset + be q.2.1))) T :=
    (contDiffOn_const.div (contDiffOn_const.add fb) (fun q hq => h.lengthOffset_add_ne_zero _ hq.2.1)).log
      (fun q hq => div_ne_zero h.mul_depth_ne_zero (h.lengthOffset_add_ne_zero _ hq.2.1))
  have fM : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => widthScale c g.depth cW q.1 (be q.2.1)) T :=
    contDiffOn_const.mul (fy.mul (Real.smoothTransition.contDiff.comp_contDiffOn
      (fl.div_const (Real.log g.depth / 2)))).exp
  have fQ : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℝ => secondStepDepth S (widthScale c g.depth cW q.1 (be q.2.1)) (lengthScale c g.depth)
      (firstStepDepth S (heightExcess c g be q.2.1) (g.depth / 10 ^ 6) (c.lengthOffset + (piecewiseDepth c g q.2.1 - q.2.2) + be q.2.1 / 2))) T :=
    fP.add ((fM.sub contDiffOn_const).mul (S.contDiff_symmetricStep.comp_contDiffOn (fP.div_const _)))
  exact (contDiffOn_const.add ((fQ.sub contDiffOn_const).sub (fb.div_const 2))).neg

theorem contDiff_secondComplexCoord : ContDiff ℝ ∞ (fun x : RealFourSpace => secondComplexCoordinate x) := by
  have e : (fun x : RealFourSpace => secondComplexCoordinate x) = fun x => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
  rw [e]
  have h2 : ContDiff ℝ ∞ (fun x : RealFourSpace => x 2) := by fun_prop
  have h3 : ContDiff ℝ ∞ (fun x : RealFourSpace => x 3) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h2).add
    ((Complex.ofRealCLM.contDiff.comp h3).mul contDiff_const)

theorem geometricChart_apply (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) (i : Fin 4) :
    geometricChart c g be S cW y x i = if i = 0 then firstCoordOfTransform c g be S cW y (secondComplexCoordinate x) (x 0) else x i := by
  fin_cases i
  · exact geometricChart_apply_zero c g be S cW y x
  · rfl
  · rfl
  · rfl

theorem contDiffOn_geometricChart (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW : ℝ) (h : DepthSmoothnessConditions c g be cW) :
    ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => geometricChart c g be S cW p.1 p.2) (univ ×ˢ chartCuspComplement g) := by
  apply contDiffOn_piLp'
  intro i
  simp only [geometricChart_apply]
  split_ifs with hi
  · have hm : ContDiff ℝ ∞ (fun p : ℝ × RealFourSpace => (p.1, secondComplexCoordinate p.2, p.2 0)) := by
      have h0' : ContDiff ℝ ∞ (fun p : ℝ × RealFourSpace => p.2 0) := by fun_prop
      exact contDiff_fst.prodMk ((contDiff_secondComplexCoord.comp contDiff_snd).prodMk h0')
    have hmp : MapsTo (fun p : ℝ × RealFourSpace => (p.1, secondComplexCoordinate p.2, p.2 0)) (univ ×ˢ chartCuspComplement g) (univ ×ˢ (g.cuspComplement ×ˢ univ)) := by
      intro p hp
      exact ⟨mem_univ _, hp.2, mem_univ _⟩
    have key := (contDiffOn_firstCoordOfTransform c g be S cW h).comp hm.contDiffOn hmp
    exact key
  · exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × RealFourSpace => p.2 i)).contDiffOn
