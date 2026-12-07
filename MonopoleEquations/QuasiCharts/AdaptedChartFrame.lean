import MonopoleEquations.QuasiCharts.ModelCoordinateSymmetry
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ModelFrameChange
open TubeModelGeometry

section
variable [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties]

theorem adaptedFrame_isInvertible (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    (adaptedFrame k l ε x).IsInvertible := by
  rw [adaptedFrame_eq]; exact (isInvertible_inverse (modelCoordDeriv_isInvertible k hx)).comp (blockDiagonalMetric_isInvertible hl hε _)

theorem contDiffAt_fillingFrame_uncurry {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (x : RealFourSpace) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => fillingFrame z.1.1 z.1.2 z.2) ((l, ε), x) := by
  have he : (fun z : (ℝ × ℝ) × RealFourSpace => fillingFrame z.1.1 z.1.2 z.2) =
      fun z => diagonalCLM (2 / 3) (z.1.1)⁻¹ (2 / 3) (z.1.2)⁻¹ := rfl
  rw [he]
  have h1 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => (z.1.1)⁻¹) ((l, ε), x) :=
    ((contDiff_fst.comp contDiff_fst).contDiffAt).inv hl.ne'
  have h3 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => (z.1.2)⁻¹) ((l, ε), x) :=
    ((contDiff_snd.comp contDiff_fst).contDiffAt).inv hε.ne'
  simp_rw [diagonalCLM_eq_sum]
  refine ((ContDiffAt.add ?_ (h1.smul contDiffAt_const)).add ?_).add (h3.smul contDiffAt_const)
  · exact contDiffAt_const
  · exact contDiffAt_const

theorem contDiffAt_adaptedFrame (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    ContDiffAt ℝ ∞ (adaptedFrame k l ε) x := by
  have := (contDiffAt_adaptedFrame_uncurry k hl hε hx).comp x ((contDiffAt_const (c := (l, ε))).prodMk contDiffAt_id)
  exact this

theorem contDiffAt_evenCoordsToComplex (x : RealFourSpace) : ContDiffAt ℝ ∞ evenCoordsToComplex x := by
  rw [evenCoordsToComplex_eq_coe]; exact evenCoordsToComplexCLM.contDiff.contDiffAt

theorem contDiffAt_scaledModelFrame {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    ContDiffAt ℝ ∞ (scaledModelFrame l ε) x := by
  have := (contDiffAt_blockDiagonalMetric hl hε hx).comp x ((contDiffAt_const (c := (l, ε))).prodMk (contDiffAt_evenCoordsToComplex x))
  exact this

theorem volumeDensity_fillingFrame {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (y : RealFourSpace) : (fillingFrame l ε).volumeDensity y = 9 / 4 * l * ε := by
  show |(diagonalCLM (2 / 3) l⁻¹ (2 / 3) ε⁻¹).det|⁻¹ = _
  rw [det_diagonalCLM, abs_of_pos (by positivity)]
  field_simp; ring

theorem volumeDensity_adaptedFrame (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    (adaptedFrame k l ε).volumeDensity x = l * ε * volumeDensity (evenCoordsToComplex x) := by
  show |(adaptedFrame k l ε x).det|⁻¹ = _
  have hD := det_fderiv_modelCoordinate_pos hx
  have hP := coshReWeight_pos (modelCoordinate (evenCoordsToComplex x))
  have hQ := coshImWeight_pos (modelCoordinate (evenCoordsToComplex x))
  rw [adaptedFrame_eq, det_comp, det_inverse (modelCoordDeriv_isInvertible k hx), det_modelCoordDeriv k hx, det_blockDiagonalMetric]
  unfold volumeDensity
  rw [abs_of_pos (by positivity), abs_of_pos hD, Real.exp_neg]
  have he : Real.exp (2 * logConformalFactor (modelCoordinate (evenCoordsToComplex x))) = Real.exp (logConformalFactor (modelCoordinate (evenCoordsToComplex x))) * Real.exp (logConformalFactor (modelCoordinate (evenCoordsToComplex x))) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  field_simp

theorem frameChangeDerivative_modelCoord_eq_id (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {z₀ : ℂ} {y : RealFourSpace}
    (hy : evenCoordsToComplex y / z₀ ∈ Complex.slitPlane) :
    frameChangeDerivative (adaptedFrame k l ε) (scaledModelFrame l ε) (modelCoord k z₀) y = ContinuousLinearMap.id ℝ RealFourSpace := by
  refine frameChange_eq_of_comp_eq (L := modelCoordDeriv k y) (hasFDerivAt_modelCoord k hy).fderiv (by rw [scaledModelFrame_eq]; exact blockDiagonalMetric_isInvertible hl hε _) ?_
  rw [ContinuousLinearMap.comp_id, adaptedFrame_eq, scaledModelFrame_eq, evenCoordsToComplex_modelCoord, ← ContinuousLinearMap.comp_assoc,
    (modelCoordDeriv_isInvertible k (ne_zero_of_div_mem_slitPlane hy)).self_comp_inverse, ContinuousLinearMap.id_comp]

theorem evenCoordReflection_comp_blockDiagonalMetric (l ε : ℝ) (w : ℂ) : evenCoordReflection ∘L blockDiagonalMetric l ε w = blockDiagonalMetric l ε w ∘L evenCoordReflection := evenCoordReflection_comp_diagonalCLM _ _ _ _

theorem adaptedFrame_negPlaneInvolution_comp (k : ℤ) (l ε : ℝ) {y : RealFourSpace} (hy : evenCoordsToComplex y ≠ 0) :
    adaptedFrame k l ε (negPlaneInvolution y) ∘L evenCoordReflection = evenCoordReflection ∘L adaptedFrame k l ε y := by
  have hy' : evenCoordsToComplex (negPlaneInvolution y) ≠ 0 := by rw [evenCoordsToComplex_negPlaneInvolution]; exact neg_ne_zero.2 hy
  have hi := inverse_comp_eq_comp_inverse (modelCoordDeriv_isInvertible k hy) (modelCoordDeriv_isInvertible k hy') (modelCoordDeriv_negPlaneInvolution_comp k y)
  rw [adaptedFrame_eq, adaptedFrame_eq, evenCoordsToComplex_negPlaneInvolution, modelCoordinate_neg, blockDiagonalMetric_neg]
  refine ContinuousLinearMap.ext fun v => ?_
  have c1 := DFunLike.congr_fun (evenCoordReflection_comp_blockDiagonalMetric l ε (modelCoordinate (evenCoordsToComplex y))) v
  have c2 := DFunLike.congr_fun hi (blockDiagonalMetric l ε (modelCoordinate (evenCoordsToComplex y)) v)
  simp only [ContinuousLinearMap.comp_apply] at c1 c2 ⊢
  rw [← c1, c2]

theorem negPlaneInvolution_eq_evenCoordReflectionEquiv : negPlaneInvolution = ⇑evenCoordReflectionEquiv := funext fun v => (evenCoordReflectionEquiv_apply v).symm

theorem frameChangeDerivative_negPlaneInvolution (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {y : RealFourSpace} (hy : evenCoordsToComplex y ≠ 0) :
    frameChangeDerivative (adaptedFrame k l ε) (adaptedFrame k l ε) negPlaneInvolution y = evenCoordReflection := by
  have hy' : evenCoordsToComplex (negPlaneInvolution y) ≠ 0 := by rw [evenCoordsToComplex_negPlaneInvolution]; exact neg_ne_zero.2 hy
  refine frameChange_eq_of_comp_eq (L := evenCoordReflection) ?_ (adaptedFrame_isInvertible k hl hε hy') (adaptedFrame_negPlaneInvolution_comp k l ε hy)
  rw [negPlaneInvolution_eq_evenCoordReflectionEquiv, evenCoordReflectionEquiv.fderiv, coe_evenCoordReflectionEquiv]

theorem adaptedFrame_angleShift (k : ℤ) (l ε a b : ℝ) (y : RealFourSpace) : adaptedFrame k l ε (angleShift a b y) = adaptedFrame k l ε y := by
  rw [adaptedFrame_eq, adaptedFrame_eq, modelCoordDeriv_angleShift, evenCoordsToComplex_angleShift]

theorem frameChangeDerivative_angleShift (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (a b : ℝ) {y : RealFourSpace} (hy : evenCoordsToComplex y ≠ 0) :
    frameChangeDerivative (adaptedFrame k l ε) (adaptedFrame k l ε) (angleShift a b) y = ContinuousLinearMap.id ℝ RealFourSpace := by
  have hd : fderiv ℝ (angleShift a b) y = ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [funext (angleShift_eq_add_shiftVector a b), fderiv_add_const, fderiv_fun_id]
  refine frameChange_eq_of_comp_eq hd (by rw [adaptedFrame_angleShift]; exact adaptedFrame_isInvertible k hl hε hy) ?_
  rw [adaptedFrame_angleShift, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

end
end ModelFrameChange

namespace TubeModelGeometry
open ModelFrameChange

theorem adaptedChartFrameProperties [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties] : AdaptedChartFrameProperties := by
  intro k
  refine ⟨fun x hx => ⟨modelCoordDeriv_isInvertible k hx, det_modelCoordDeriv k hx, fun z₀ hs => ⟨isSmoothNear_modelCoord k hs, (hasFDerivAt_modelCoord k hs).fderiv⟩⟩,
    ?_, ?_, isOpen_adaptedDomain, isOpen_fillingDomain, fun l ε hl hε => ⟨?_, ?_, ?_, volumeDensity_fillingFrame hl hε, fun x hx => ⟨volumeDensity_adaptedFrame k hl hε hx,
      fun z₀ hs => ⟨?_, ?_⟩, ?_, fun a b => ?_⟩⟩⟩
  · rintro ⟨⟨l, ε⟩, x⟩ ⟨⟨hl, hε⟩, hx⟩
    exact (contDiffAt_adaptedFrame_uncurry k hl hε hx).contDiffWithinAt
  · rintro ⟨⟨l, ε⟩, x⟩ ⟨⟨hl, hε⟩, -⟩
    exact (contDiffAt_fillingFrame_uncurry hl hε x).contDiffWithinAt
  · exact ⟨isOpen_adaptedDomain, fun x hx => (contDiffAt_adaptedFrame k hl hε hx).contDiffWithinAt, fun x hx => adaptedFrame_isInvertible k hl hε hx⟩
  · refine ⟨isOpen_univ, contDiffOn_const, fun x _ => ?_⟩
    exact diagonalCLM_isInvertible (by norm_num) (inv_ne_zero hl.ne') (by norm_num) (inv_ne_zero hε.ne')
  · exact ⟨isOpen_adaptedDomain, fun x hx => (contDiffAt_scaledModelFrame hl hε hx).contDiffWithinAt, fun x _ => blockDiagonalMetric_isInvertible hl hε _⟩
  · refine ⟨isSmoothNear_modelCoord k hs, ?_⟩
    filter_upwards [eventually_div_mem_slitPlane hs] with y hy
    rw [frameChangeDerivative_modelCoord_eq_id k hl hε hy]
    exact ⟨isOrientedOrthogonalNormalizingIf_id, complexStructureSign_id, rfl⟩
  · exact frameChangeDerivative_modelCoord_eq_id k hl hε hs
  · refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · rw [negPlaneInvolution_eq_evenCoordReflectionEquiv]; exact evenCoordReflectionEquiv.contDiff.contDiffAt
    · filter_upwards [isOpen_adaptedDomain.mem_nhds hx] with y hy
      rw [frameChangeDerivative_negPlaneInvolution k hl hε hy]
      exact ⟨isOrientedOrthogonalNormalizingIf_evenCoordReflection, complexStructureSign_evenCoordReflection, rfl⟩
  · refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · rw [funext (angleShift_eq_add_shiftVector a b)]; exact (contDiff_id.add contDiff_const).contDiffAt
    · filter_upwards [isOpen_adaptedDomain.mem_nhds hx] with y hy
      rw [frameChangeDerivative_angleShift k hl hε a b hy]
      exact ⟨isOrientedOrthogonalNormalizingIf_id, complexStructureSign_id, rfl⟩

instance instFactAdaptedChartFrameProperties [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties] :
    Fact AdaptedChartFrameProperties := ⟨adaptedChartFrameProperties⟩

end TubeModelGeometry
end MonopoleEquations
