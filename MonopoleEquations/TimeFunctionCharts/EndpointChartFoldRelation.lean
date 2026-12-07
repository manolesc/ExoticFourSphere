import MonopoleEquations.TimeFunctionCharts.EndpointChartDeckRelation
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndpointChartDeckInjectivity
open MonopoleEquations.BubbleGluing

variable {a : DeformationData} {C₁ : ℝ} {ψ : RealFourSpace → RealFourSpace}

theorem baseData_deformationTime_le (a : DeformationData) : a.constantData.baseData.deformationTime ≤ a.deformationTime + 1 := by simp only [DeformationData.deformationTime]; linarith

theorem shiftedHeight_geometricChart_one_eq (H : EndpointChartHypotheses a C₁ ψ) {y : RealFourSpace} (hy : y ∈ truncatedSlab a.defaultRadius) :
    a.constantData.shiftedHeight (a.pathGeometricChart 1 (ψ y)) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) ∧
      a.constantData.widthAt (DeformationData.widthParameter 1) (a.pathGeometricChart 1 (ψ y)) = a.constantData.fullWidth := by
  obtain ⟨-, hx, -, hxS, -, hxah, -⟩ := H.endpointChartCoords.2 y hy
  obtain ⟨-, -, hbe, -⟩ := H.geometricProperties.2.2.2.2.2.2.1 1 (ψ y) hx.1
  have hb0 := ((H.radiusCutoffStripFormula (ψ y) hx).1 0 0 hxS).1
  refine ⟨?_, ?_⟩
  · simp only [BubblingData.shiftedHeight]; rw [hbe, hb0, hxah]; ring
  · simp only [BubblingData.widthAt]; rw [widthParameter_one H]; exact H.geometricProperties.2.2.2.2.2.2.2.2.1 _ _ (by norm_num)

theorem coord_zero_lt_collarHeight_iff (H : EndpointChartHypotheses a C₁ ψ) {y : RealFourSpace} (hy : y ∈ truncatedSlab a.defaultRadius) {h : ℝ} (hh : |h| ≤ 11) :
    (ψ y 0 < collarHeight a.constantData.constants a.depth h ↔ a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh h / π) < a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π)) ∧
    (ψ y 0 = collarHeight a.constantData.constants a.depth h ↔ a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh h / π)) := by
  obtain ⟨-, hx, -⟩ := H.endpointChartCoords.2 y hy
  obtain ⟨-, -, -, -, -, hmid, -⟩ := H.geometricProperties.2.2.2.2.2.2.1 1 (ψ y) hx.1
  obtain ⟨h1, h2⟩ := shiftedHeight_geometricChart_one_eq H hy
  have := hmid h hh
  rw [h1, h2] at this
  exact this

theorem coord_zero_eq_collarHeight (H : EndpointChartHypotheses a C₁ ψ) {y : RealFourSpace} (hy : y ∈ truncatedSlab a.defaultRadius) (h11 : |y 2| ≤ 11) :
    ψ y 0 = collarHeight a.constantData.constants a.depth (y 2) := (coord_zero_lt_collarHeight_iff H hy h11).2.mpr rfl

theorem lt_of_coord_zero_lt_collarHeight (H : EndpointChartHypotheses a C₁ ψ) {y : RealFourSpace} (hy : y ∈ truncatedSlab a.defaultRadius) {h : ℝ} (hh : |h| ≤ 11)
    (hlt : ψ y 0 < collarHeight a.constantData.constants a.depth h) : y 2 < h := lt_of_fullWidth_mul_sub_arctanSinh_lt H ((coord_zero_lt_collarHeight_iff H hy hh).1.mp hlt)

theorem collarHeight_neg (H : EndpointChartHypotheses a C₁ ψ) (c : ConstantChoice) (L h : ℝ) : collarHeight c L (-h) = -collarHeight c L h := by
  unfold collarHeight; rw [arctanSinh_neg H]; ring

theorem neg_conj_add_mul_I_eq (u v c : ℝ) : -conj (2 * ((u : ℂ) + (v : ℂ) * Complex.I)) + (c : ℂ) * Complex.I =
    2 * (((-u : ℝ) : ℂ) + ((v + c / 2 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp <;> ring

theorem neg_conj_sub_mul_I_eq (u v c : ℝ) : -conj (2 * ((u : ℂ) + (v : ℂ) * Complex.I)) - (c : ℂ) * Complex.I =
    2 * (((-u : ℝ) : ℂ) + ((v - c / 2 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp <;> ring

theorem two_mul_add_mul_I_congr {u v u' v' : ℝ} (hu : u = u') (hv : v = v') :
    2 * ((u : ℂ) + (v : ℂ) * Complex.I) = 2 * ((u' : ℂ) + (v' : ℂ) * Complex.I) := by rw [hu, hv]

theorem isReflection_secondComplexCoord_negPlaneInvolution (H : EndpointChartHypotheses a C₁ ψ) {y : RealFourSpace} (hy : y ∈ truncatedSlab a.defaultRadius) (hty : TubeModelGeometry.negPlaneInvolution y ∈ truncatedSlab a.defaultRadius) :
    a.constantData.gluing.IsReflection (secondComplexCoordinate (ψ y)) (secondComplexCoordinate (ψ (TubeModelGeometry.negPlaneInvolution y))) := by
  obtain ⟨-, hx, -, hxS, hxZ, -, -⟩ := H.endpointChartCoords.2 y hy
  obtain ⟨-, hx', -, -, hxZ', -, -⟩ := H.endpointChartCoords.2 _ hty
  simp only [negPlaneInvolution_apply_zero, negPlaneInvolution_apply_one] at hxZ'
  rw [periodScale_one H] at hxZ hxZ'
  have hσ := baseData_deformationTime_le a
  have hlp := periodScale_deformationTime_add_one_pos H
  by_cases hn : |y 0| < 12
  · have coll := (H.isAdmissible.baseGeometry.coord_collar_eq (a.deformationTime + 1) hσ).1
    have hn' : |-y 0| < 12 := by rwa [abs_neg]
    have e1 : secondComplexCoordinate (ψ y) = a.collar.collarMap (y 1, y 0) :=
      H.isAdmissible.baseGeometry.injOn_coord_cuspComplement (a.deformationTime + 1) hx.1 (H.isAdmissible.baseGeometry.collar.mem_cuspComplementBoundedLog _ _ hn).1 (hxZ.trans (coll _ _ hn).symm)
    have e2 : secondComplexCoordinate (ψ (TubeModelGeometry.negPlaneInvolution y)) = a.collar.collarMap (y 1, -y 0) :=
      H.isAdmissible.baseGeometry.injOn_coord_cuspComplement (a.deformationTime + 1) hx'.1 (H.isAdmissible.baseGeometry.collar.mem_cuspComplementBoundedLog _ _ hn').1 (hxZ'.trans (coll _ _ hn').symm)
    rw [e1, e2]; exact H.isAdmissible.baseGeometry.collar.isReflection_neg _ _ hn
  · push Not at hn
    obtain ⟨w, hw, -⟩ := H.geometricProperties.2.1 (secondComplexCoordinate (ψ y))
    have hfS := H.isAdmissible.baseGeometry.coord_of_isReflection_of_mem_strip (a.deformationTime + 1) hσ (secondComplexCoordinate (ψ y)) hx.1 w hw (le_of_lt (of_inStrip_deformationTime_add_one hxS))
    have hwZB := (H.isAdmissible.baseGeometry.depth_eq_of_isReflection (secondComplexCoordinate (ψ y)) hx.1 w hw).1
    have hstep := H.argumentFormProperties.angleStep_values
    suffices hZ : (a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ (TubeModelGeometry.negPlaneInvolution y))) = (a.constantData.baseData.baseData (a.deformationTime + 1)).coord w by
      rw [H.isAdmissible.baseGeometry.injOn_coord_cuspComplement (a.deformationTime + 1) hx'.1 hwZB hZ]; exact hw
    have hre : ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y))).re = 2 * (TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale (a.deformationTime + 1)) := by
      rw [hxZ, re_two_mul_ofReal_add_ofReal_mul_I]
    rcases le_abs'.mp hn with hneg | hpos
    · have hg : TubeModelGeometry.arctanSinh (y 0) ≤ -TubeModelGeometry.arctanSinh 1 := by
        rw [← arctanSinh_neg H]; exact (strictMono_arctanSinh H).monotone (by linarith)
      have hle : ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y))).re ≤ -(2 * TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1)) := by
        rw [hre]
        have : TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale (a.deformationTime + 1) ≤ -TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1) :=
          div_le_div_of_nonneg_right hg hlp.le
        have e : -(2 * TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1)) = 2 * (-TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1)) := by ring
        rw [e]; linarith
      rw [hfS.2 hle, hxZ', hxZ, neg_conj_sub_mul_I_eq, arctanSinh_neg H, (hstep (y 0)).2.1 (by linarith),
        (hstep (-y 0)).1 (by linarith)]
      apply two_mul_add_mul_I_congr <;> ring
    · have hg : TubeModelGeometry.arctanSinh 1 ≤ TubeModelGeometry.arctanSinh (y 0) := (strictMono_arctanSinh H).monotone (by linarith)
      have hle : 2 * TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1) ≤ ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y))).re := by
        rw [hre]
        have : TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1) ≤ TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale (a.deformationTime + 1) :=
          div_le_div_of_nonneg_right hg hlp.le
        have e : 2 * TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1) = 2 * (TubeModelGeometry.arctanSinh 1 / a.constantData.baseData.periodScale (a.deformationTime + 1)) := by ring
        rw [e]; linarith
      rw [hfS.1 hle, hxZ', hxZ, neg_conj_add_mul_I_eq, arctanSinh_neg H, (hstep (y 0)).1 (by linarith),
        (hstep (-y 0)).2.1 (by linarith)]
      apply two_mul_add_mul_I_congr <;> ring

theorem isFoldRelated_negPlaneInvolution (H : EndpointChartHypotheses a C₁ ψ) {y : RealFourSpace} (hy : y ∈ truncatedSlab a.defaultRadius) (hty : TubeModelGeometry.negPlaneInvolution y ∈ truncatedSlab a.defaultRadius) :
    IsFoldRelated a.constantData.gluing (ψ y) (ψ (TubeModelGeometry.negPlaneInvolution y)) := by
  refine ⟨?_, isReflection_secondComplexCoord_negPlaneInvolution H hy hty⟩
  obtain ⟨-, -, hx1, -⟩ := H.endpointChartCoords.2 y hy
  obtain ⟨-, -, hx1', -⟩ := H.endpointChartCoords.2 _ hty
  have h2 : |y 2| ≤ 11 := by
    have a1 := hy.2.1; have a2 := hty.2.1
    simp only [negPlaneInvolution_apply_two] at a2
    rw [abs_le]; constructor <;> norm_num [TubeModelGeometry.invTubeRadius] at a1 a2 ⊢ <;> linarith
  have h2' : |TubeModelGeometry.negPlaneInvolution y 2| ≤ 11 := by rw [negPlaneInvolution_apply_two, abs_neg]; exact h2
  have e0 : ψ (TubeModelGeometry.negPlaneInvolution y) 0 = -ψ y 0 := by
    rw [coord_zero_eq_collarHeight H hty h2', coord_zero_eq_collarHeight H hy h2, negPlaneInvolution_apply_two, collarHeight_neg H]
  apply Complex.ext
  · simp [realFourSpaceToComplexPair, e0]
  · simp [realFourSpaceToComplexPair, hx1, hx1']

end MonopoleEquations.EndpointChartDeckInjectivity
