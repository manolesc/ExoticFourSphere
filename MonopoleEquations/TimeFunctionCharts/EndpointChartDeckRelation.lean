import MonopoleEquations.TimeFunctionCharts.EndpointChartSymmetryFormulas
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndpointChartDeckInjectivity
open MonopoleEquations.BubbleGluing

structure EndpointChartHypotheses (a : DeformationData) (C₁ : ℝ) (ψ : RealFourSpace → RealFourSpace) : Prop where
  isAdmissible : a.IsAdmissible C₁
  one_le_kappa_mul_sqrt_depth : 1 ≤ a.constantData.kappa * √a.depth
  one_le_depth : 1 ≤ a.depth
  twelve_le_N : 12 ≤ a.defaultRadius
  scheduleProperties : ScheduleProperties a
  geometricProperties : GeometricProperties a
  radiusCutoffStripFormula : RadiusCutoffStripFormula a
  cutoffFunctionProperties : CutoffFunctionProperties
  arctanSinhProperties : ArctanSinhProperties
  argumentFormProperties : TubeModelGeometry.ArgumentFormProperties
  endpointChartCoords : EndpointChartCoords a ψ

variable {a : DeformationData} {C₁ : ℝ} {ψ : RealFourSpace → RealFourSpace}

theorem re_two_mul_ofReal_add_ofReal_mul_I (u v : ℝ) : (2 * ((u : ℂ) + (v : ℂ) * Complex.I)).re = 2 * u := by simp
theorem im_two_mul_ofReal_add_ofReal_mul_I (u v : ℝ) : (2 * ((u : ℂ) + (v : ℂ) * Complex.I)).im = 2 * v := by simp

theorem widthParameter_one (H : EndpointChartHypotheses a C₁ ψ) : DeformationData.widthParameter 1 = -1 := ((H.scheduleProperties.2.2.2.2.2.2.2.2.2 1).2.2.2.2.1 (by norm_num)).1
theorem foldValue_one (H : EndpointChartHypotheses a C₁ ψ) : a.foldValue 1 = a.deformationTime + 1 := ((H.scheduleProperties.2.2.2.2.2.2.2.2.2 1).2.2.2.2.2.1 (by norm_num)).1
theorem periodScale_one (H : EndpointChartHypotheses a C₁ ψ) : a.periodScale 1 = a.constantData.baseData.periodScale (a.deformationTime + 1) := by
  show a.constantData.baseData.periodScale (a.foldValue 1) = _; rw [foldValue_one H]
theorem widthExponent_widthParameter_one_nonneg (H : EndpointChartHypotheses a C₁ ψ) : 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter 1) := (H.scheduleProperties.2.2.2.2.2.2.2.2.2 1).1
theorem periodScale_deformationTime_add_one_pos (H : EndpointChartHypotheses a C₁ ψ) : 0 < a.constantData.baseData.periodScale (a.deformationTime + 1) :=
  (H.isAdmissible.baseGeometry.length_bounds_and_period (a.deformationTime + 1) (by simp only [DeformationData.deformationTime]; linarith)).1
theorem fullWidth_pos (H : EndpointChartHypotheses a C₁ ψ) : 0 < a.constantData.fullWidth := by
  have h1 := H.one_le_depth; have h2 := H.isAdmissible.constant_bounds.2.2.2.2.2.2.2.1
  simp only [BubblingData.fullWidth]; simp only [DeformationData.depth, DeformationData.lengthOffset] at h1 h2; linarith

theorem strictMono_arctanSinh (H : EndpointChartHypotheses a C₁ ψ) : StrictMono TubeModelGeometry.arctanSinh := H.arctanSinhProperties.2.1
theorem arctanSinh_neg (H : EndpointChartHypotheses a C₁ ψ) (h : ℝ) : TubeModelGeometry.arctanSinh (-h) = -TubeModelGeometry.arctanSinh h := (H.arctanSinhProperties.2.2.1 h).1

theorem eq_of_fullWidth_mul_sub_arctanSinh_eq (H : EndpointChartHypotheses a C₁ ψ) {u v : ℝ}
    (h : a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh u / π) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh v / π)) : u = v := by
  have hM := fullWidth_pos H
  have : TubeModelGeometry.arctanSinh u = TubeModelGeometry.arctanSinh v := by
    have h' := mul_left_cancel₀ hM.ne' h
    have hp : (0 : ℝ) < π := Real.pi_pos
    field_simp at h'; linarith
  exact (strictMono_arctanSinh H).injective this

theorem lt_of_fullWidth_mul_sub_arctanSinh_lt (H : EndpointChartHypotheses a C₁ ψ) {u v : ℝ}
    (h : a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh u / π) < a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh v / π)) : v < u := by
  have hM := fullWidth_pos H
  have h' := lt_of_mul_lt_mul_left h hM.le
  have : TubeModelGeometry.arctanSinh v < TubeModelGeometry.arctanSinh u := by
    have hp : (0 : ℝ) < π := Real.pi_pos
    have : TubeModelGeometry.arctanSinh v / π < TubeModelGeometry.arctanSinh u / π := by linarith
    exact (div_lt_div_iff_of_pos_right hp).mp this
  exact (strictMono_arctanSinh H).lt_iff_lt.mp this

theorem isDeckRelated_angleShift (H : EndpointChartHypotheses a C₁ ψ) : ∀ y ∈ truncatedSlab a.defaultRadius, ∀ m n : ℤ,
    IsDeckRelated a.constantData.gluing (ψ y) (ψ (TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) y)) := by
  intro y hy m n
  set y' := TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) y with hy'def
  have hy' : y' ∈ truncatedSlab a.defaultRadius := by simpa [truncatedSlab, y'] using hy
  obtain ⟨-, hx, hx1, -, hxZ, hxah, -⟩ := H.endpointChartCoords.2 y hy
  obtain ⟨-, hx', hx1', -, hxZ', hxah', -⟩ := H.endpointChartCoords.2 y' hy'
  have hσ : a.constantData.baseData.deformationTime ≤ a.deformationTime + 1 := by simp only [DeformationData.deformationTime]; linarith
  obtain ⟨hmem, hZd, -⟩ := H.isAdmissible.baseGeometry.lattice_translate_coord_add (a.deformationTime + 1) (-m) (2 * m) (secondComplexCoordinate (ψ y)) hx.1
  have hlam := H.geometricProperties.1 (a.deformationTime + 1) hσ m
  have hz' : secondComplexCoordinate (ψ y') = secondComplexCoordinate (ψ y) + a.constantData.gluing.torusLattice (-m) (2 * m) := by
    apply H.isAdmissible.baseGeometry.injOn_coord_cuspComplement (a.deformationTime + 1) hx'.1 hmem
    rw [hZd, hlam, hxZ', hxZ]
    simp only [y', angleShift_apply_zero, angleShift_apply_one]
    push_cast; ring
  set x'' := complexPairToRealFourSpace ((realFourSpaceToComplexPair (ψ y)).1 + n * (2 * π * Complex.I), secondComplexCoordinate (ψ y) + a.constantData.gluing.torusLattice (-m) (2 * m)) with hx''
  have hD : IsDeckRelated a.constantData.gluing (ψ y) x'' := ⟨-m, 2 * m, n, realFourSpaceToComplexPair_complexPairToRealFourSpace _⟩
  have hzx'' : secondComplexCoordinate x'' = secondComplexCoordinate (ψ y) + a.constantData.gluing.torusLattice (-m) (2 * m) := by
    show (realFourSpaceToComplexPair x'').2 = _; rw [hx'', realFourSpaceToComplexPair_complexPairToRealFourSpace]
  obtain ⟨-, -, hah, -⟩ := H.geometricProperties.2.2.2.2.2.1 (ψ y) hx.1 x'' hD
  have heq : x'' = ψ y' := by
    apply eq_of_mem_chartCuspComplement_of_height_eq H.isAdmissible H.one_le_kappa_mul_sqrt_depth (widthExponent_widthParameter_one_nonneg H)
    · show secondComplexCoordinate x'' ∈ a.constantData.gluing.cuspComplement; rw [hzx'']; exact hmem
    · exact hx'.1
    · rw [hah 1, hxah, hxah']; simp [y']
    · show (realFourSpaceToComplexPair x'').1.im = _; rw [hx'', realFourSpaceToComplexPair_complexPairToRealFourSpace, hx1']; simp [y', realFourSpaceToComplexPair, hx1]
    · rw [hzx'', hz']
  rw [← heq]; exact hD

theorem of_inStrip_deformationTime_add_one {a : DeformationData} {z : ℂ} (h : a.InStrip (a.deformationTime + 1) 0 0 z) :
    |((a.constantData.baseData.baseData (a.deformationTime + 1)).coord z).re| < π / a.constantData.baseData.periodScale (a.deformationTime + 1) - a.constantData.baseData.stripMargin := by
  have := h; simp only [DeformationData.InStrip, torusLattice_zero_zero, add_zero] at this; exact this

theorem exists_angleShift_eq_of_isDeckRelated (H : EndpointChartHypotheses a C₁ ψ) {y y' : RealFourSpace} (hy : y ∈ truncatedSlab a.defaultRadius) (hy' : y' ∈ truncatedSlab a.defaultRadius)
    (hD : IsDeckRelated a.constantData.gluing (ψ y) (ψ y')) : ∃ m n : ℤ, y' = TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) y := by
  obtain ⟨j, k, m, hjk⟩ := hD
  obtain ⟨-, hx, hx1, hxS, hxZ, hxah, -⟩ := H.endpointChartCoords.2 y hy
  obtain ⟨-, hx', hx1', hxS', hxZ', hxah', -⟩ := H.endpointChartCoords.2 y' hy'
  have h1 : ψ y' 1 = ψ y 1 + m * (2 * π) := by
    have := congrArg (fun p => p.1.im) hjk; simpa [realFourSpaceToComplexPair] using this
  have hz : secondComplexCoordinate (ψ y') = secondComplexCoordinate (ψ y) + a.constantData.gluing.torusLattice j k := congrArg Prod.snd hjk
  obtain ⟨-, -, hah, -⟩ := H.geometricProperties.2.2.2.2.2.1 (ψ y) hx.1 (ψ y') ⟨j, k, m, hjk⟩
  have h2 : y' 2 = y 2 := eq_of_fullWidth_mul_sub_arctanSinh_eq H (by rw [← hxah', ← hxah, hah 1])
  have hσ : a.constantData.baseData.deformationTime ≤ a.deformationTime + 1 := by simp only [DeformationData.deformationTime]; linarith
  obtain ⟨-, hZd, -⟩ := H.isAdmissible.baseGeometry.lattice_translate_coord_add (a.deformationTime + 1) j k (secondComplexCoordinate (ψ y)) hx.1
  have hZ : (a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y')) = (a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y)) + a.constantData.baseData.periods (a.deformationTime + 1) j k := by
    rw [hz, hZd]
  have hell := H.isAdmissible.baseGeometry.length_bounds_and_period (a.deformationTime + 1) hσ
  have hre := congrArg Complex.re hZ
  rw [Complex.add_re, hell.2.2.2.2.2 j k] at hre
  have hS := of_inStrip_deformationTime_add_one hxS
  have hS' := of_inStrip_deformationTime_add_one hxS'
  have hjk0 : 2 * j + k = 0 := by
    by_contra hne
    have h1' : (1 : ℝ) ≤ |((2 * j + k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have hmg := H.isAdmissible.baseGeometry.threshold_margin_bounds.2.2.1
    have hl := hell.2.2.2.2.1
    have hb : |((2 * j + k : ℤ) : ℝ) * (a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re| < 2 * π / a.constantData.baseData.periodScale (a.deformationTime + 1) - 2 * a.constantData.baseData.stripMargin := by
      push_cast
      have : ((2 : ℝ) * j + k) * (a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re = ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y'))).re -
        ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y))).re := by rw [hre]; ring
      rw [this]
      have := abs_sub ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y'))).re ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y))).re
      have e : 2 * π / a.constantData.baseData.periodScale (a.deformationTime + 1) = π / a.constantData.baseData.periodScale (a.deformationTime + 1) + π / a.constantData.baseData.periodScale (a.deformationTime + 1) := by ring
      linarith
    rw [abs_mul] at hb
    have : |(a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re| ≤ |((2 * j + k : ℤ) : ℝ)| * |(a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re| :=
      le_mul_of_one_le_left (abs_nonneg _) h1'
    linarith
  have hl1 := periodScale_one H
  have hlp := periodScale_deformationTime_add_one_pos H
  rw [hxZ, hxZ', re_two_mul_ofReal_add_ofReal_mul_I, re_two_mul_ofReal_add_ofReal_mul_I] at hre
  have hre' : TubeModelGeometry.arctanSinh (y' 0) = TubeModelGeometry.arctanSinh (y 0) := by
    have : ((2 * j + k : ℤ) : ℝ) = 0 := by exact_mod_cast hjk0
    push_cast at this
    rw [this, zero_mul, add_zero, hl1] at hre
    field_simp at hre; linarith
  have h0 : y' 0 = y 0 := (strictMono_arctanSinh H).injective hre'
  have hk : k = 2 * (-j) := by omega
  have hlamj := H.geometricProperties.1 (a.deformationTime + 1) hσ (-j)
  simp only [neg_neg] at hlamj
  have him := congrArg Complex.im hZ
  rw [hxZ, hxZ', Complex.add_im, im_two_mul_ofReal_add_ofReal_mul_I, im_two_mul_ofReal_add_ofReal_mul_I, hk, hlamj, h0] at him
  simp at him
  refine ⟨-j, m, ?_⟩
  ext i; fin_cases i
  · simp [h0]
  · simp; push_cast; linarith
  · simp [h2]
  · simp; rw [← hx1', h1, hx1]

end MonopoleEquations.EndpointChartDeckInjectivity
