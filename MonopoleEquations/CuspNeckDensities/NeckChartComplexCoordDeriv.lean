import MonopoleEquations.CuspNeckDensities.NeckRescaledDensityTraceBound
open scoped ContDiff Topology Real
open Set Metric Filter Complex
noncomputable section
namespace MonopoleEquations.ChartComplexCoordDeriv
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.NeckCollarCharts

theorem hasFDerivAt_chartComplexCoord {G Gi : ℝ → ℝ} (q : ChartPointData) (f' : ℝ)
    (hf : HasDerivAt (neckRescale G Gi q.modulus (modulusAtTime q q.pointTime)) f' (pointDepth q)) (hε : q.side * q.side = 1) (hr : chartRadius q ≠ 0) :
    HasFDerivAt (fun y => chartComplexCoord G Gi q (q.pointTime, y))
      (ofRealCLM.comp (f' • reCLM) + imCLM.smulRight I) q.pointCoord := by
  have hu : HasFDerivAt (fun y : ℂ => depthCoord q y) ((q.side * chartRadius q) • reCLM) q.pointCoord := by
    have := (reCLM.hasFDerivAt (x := q.pointCoord)).const_mul (q.side * chartRadius q) |>.const_add q.depth
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [depthCoord, reCLM_apply]
  have hc := (hf.comp_hasFDerivAt q.pointCoord hu).sub_const
    (neckRescale G Gi q.modulus (modulusAtTime q q.pointTime) q.depth) |>.const_mul (q.side / chartRadius q)
  have hφ : HasFDerivAt (fun y : ℂ => normalizedDepthOffset G Gi q (q.pointTime, y)) (f' • reCLM) q.pointCoord := by
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp only [normalizedDepthOffset, rescaledDepth, rescaledCentreDepth, Function.comp_apply]; field_simp
    · ext v
      simp only [smul_apply, smul_eq_mul, reCLM_apply]
      field_simp
      rw [sq, hε, one_mul]
  have hre := ofRealCLM.hasFDerivAt.comp q.pointCoord hφ
  have him := (imCLM.smulRight I).hasFDerivAt (x := q.pointCoord)
  refine (hre.add him).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [chartComplexCoord, Function.comp_def, ContinuousLinearMap.smulRight_apply]

end MonopoleEquations.ChartComplexCoordDeriv

namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem exists_norm_le_mul_norm_fderiv_chartComplexCoord [Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) : ∃ C > 0, ∀ {A : ℝ} (i : AdmissibleChartPoint A) (v : ℂ),
    ‖v‖ ≤ C * ‖fderiv ℝ (fun y => chartComplexCoord G Gi i.1 (i.1.pointTime, y)) i.1.pointCoord v‖ := by
  obtain ⟨c, hc, h⟩ := exists_pos_lower_bounds_rescaledDepth_point hG
  refine ⟨1 + 1 / c, by positivity, fun {A} i v => ?_⟩
  set f' := deriv (neckRescale G Gi i.1.modulus (modulusAtTime i.1 i.1.pointTime)) (pointDepth i.1)
  have hf' : c ≤ f' := (h i).2.2.1
  have hf'0 : 0 < f' := lt_of_lt_of_le hc hf'
  have hdiff : DifferentiableAt ℝ (neckRescale G Gi i.1.modulus (modulusAtTime i.1 i.1.pointTime)) (pointDepth i.1) :=
    differentiableAt_of_deriv_ne_zero hf'0.ne'
  have hε : i.1.side * i.1.side = 1 := by rcases i.2.2.2.2.2.2.1 with e | e <;> rw [e] <;> norm_num
  have hd := MonopoleEquations.ChartComplexCoordDeriv.hasFDerivAt_chartComplexCoord (G := G) (Gi := Gi) i.1 f' hdiff.hasDerivAt hε (chartRadius_pos i).ne'
  rw [hd.fderiv]
  set w := (ofRealCLM.comp (f' • reCLM) + imCLM.smulRight I) v with hw
  have hwre : w.re = f' * v.re := by simp [hw, ContinuousLinearMap.smulRight_apply]
  have hwim : w.im = v.im := by simp [hw, ContinuousLinearMap.smulRight_apply]
  have h1 : |v.re| ≤ ‖w‖ / c := by
    rw [le_div_iff₀ hc]
    calc |v.re| * c ≤ |v.re| * f' := by gcongr
      _ = |w.re| := by rw [hwre, abs_mul, abs_of_pos hf'0, mul_comm]
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h2 : |v.im| ≤ ‖w‖ := hwim ▸ Complex.abs_im_le_norm w
  calc ‖v‖ ≤ |v.re| + |v.im| := Complex.norm_le_abs_re_add_abs_im v
    _ ≤ ‖w‖ / c + ‖w‖ := add_le_add h1 h2
    _ = (1 + 1 / c) * ‖w‖ := by ring

end MonopoleEquations.NeckCollarCharts
