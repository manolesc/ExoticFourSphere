import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨a, b⟩ := z
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_fst_re (x : RealFourSpace) : (realFourSpaceToComplexPair x).1.re = x 0 := rfl

theorem realFourSpaceToComplexPair_collarChart {g : GluingData} (X : ExtendedCollar g) (y : RealFourSpace) :
    realFourSpaceToComplexPair (X.collarChart y) = (X.heightFunction (y 2) + y 3 * Complex.I, X.collarMap (y 1, y 0)) := by
  simp [ExtendedCollar.collarChart, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem collarChart_zero {g : GluingData} (X : ExtendedCollar g) (y : RealFourSpace) : X.collarChart y 0 = X.heightFunction (y 2) := by
  rw [← realFourSpaceToComplexPair_fst_re, realFourSpaceToComplexPair_collarChart]; simp

theorem secondComplexCoord_collarChart {g : GluingData} (X : ExtendedCollar g) (y : RealFourSpace) : secondComplexCoordinate (X.collarChart y) = X.collarMap (y 1, y 0) := by
  simp [secondComplexCoordinate, realFourSpaceToComplexPair_collarChart]

theorem logNorm_exp (z : ℂ) : logNorm (Complex.exp z) = z.re := by
  simp [logNorm, Complex.norm_exp]

theorem logNorm_expChart_fst (x : RealFourSpace) : logNorm (expChart x).1 = x 0 := by
  simp [expChart, logNorm_exp, realFourSpaceToComplexPair_fst_re]

def logChartPoint (y : ComplexTwoSpace) : RealFourSpace := complexPairToRealFourSpace (Complex.log y.1, y.2)

theorem expChart_logChartPoint (y : ComplexTwoSpace) (h : y.1 ≠ 0) : expChart (logChartPoint y) = y := by
  simp [expChart, logChartPoint, realFourSpaceToComplexPair_complexPairToRealFourSpace, Complex.exp_log h]

theorem logChartPoint_zero (y : ComplexTwoSpace) : logChartPoint y 0 = logNorm y.1 := by
  rw [← realFourSpaceToComplexPair_fst_re]; simp [logChartPoint, realFourSpaceToComplexPair_complexPairToRealFourSpace, logNorm, Complex.log_re]

theorem secondComplexCoord_logChartPoint (y : ComplexTwoSpace) : secondComplexCoordinate (logChartPoint y) = y.2 := by
  simp [secondComplexCoordinate, logChartPoint, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem evenCoordsNorm_angleShift (a b : ℝ) (y : RealFourSpace) : evenCoordsNorm (TubeModelGeometry.angleShift a b y) = evenCoordsNorm y := by
  simp [evenCoordsNorm, TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.angleShift]

theorem evenCoordsNorm_negPlaneInvolution (y : RealFourSpace) : evenCoordsNorm (TubeModelGeometry.negPlaneInvolution y) = evenCoordsNorm y := by
  simp only [evenCoordsNorm, TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.negPlaneInvolution]
  have : (⟨-y 0, -y 2⟩ : ℂ) = -⟨y 0, y 2⟩ := by apply Complex.ext <;> simp
  simp [this]

theorem negPlaneInvolution_two (y : RealFourSpace) : TubeModelGeometry.negPlaneInvolution y 2 = -y 2 := by simp [TubeModelGeometry.negPlaneInvolution]
theorem negPlaneInvolution_zero (y : RealFourSpace) : TubeModelGeometry.negPlaneInvolution y 0 = -y 0 := by simp [TubeModelGeometry.negPlaneInvolution]

theorem mem_truncatedSlab_of_mem_prongChartDomain {y : RealFourSpace} (h : y ∈ prongChartDomain) : y ∈ truncatedSlab 11 := by
  obtain ⟨h0, h1, h2⟩ := h
  exact ⟨by linarith, h1, by linarith⟩

theorem apply_zero_eq_of_isDeckRelated {g : GluingData} {x x' : RealFourSpace} (h : IsDeckRelated g x x') : x' 0 = x 0 := by
  obtain ⟨j, k, m, hm⟩ := h
  have := congrArg (fun z => z.1.re) hm
  simp only [realFourSpaceToComplexPair_fst_re] at this
  rw [this]; simp [realFourSpaceToComplexPair]

theorem apply_zero_eq_neg_of_isFoldRelated {g : GluingData} {x x' : RealFourSpace} (h : IsFoldRelated g x x') : x' 0 = -x 0 := by
  have := congrArg Complex.re h.1
  simpa [realFourSpaceToComplexPair_fst_re] using this

end MonopoleEquations.CollarDomainCover

namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

theorem isReflection_unique {g : GluingData} {z z' z'' : ℂ} (h1 : g.IsReflection z z') (h2 : g.IsReflection z z'') : z' = z'' := by
  have hS : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos
  apply Complex.ext
  · exact hS.injective (h1.2.trans h2.2.symm)
  · rw [h1.1, h2.1]

theorem realFourSpaceToComplexPair_eq_of_isFoldRelated {g : GluingData} {t x1 x2 : RealFourSpace} (h1 : IsFoldRelated g t x1) (h2 : IsFoldRelated g t x2) :
    realFourSpaceToComplexPair x1 = realFourSpaceToComplexPair x2 := Prod.ext (h1.1.trans h2.1.symm) (isReflection_unique h1.2 h2.2)

theorem isDeckRelated_of_realFourSpaceToComplexPair_eq {g : GluingData} {t t' x : RealFourSpace} (h : realFourSpaceToComplexPair t = realFourSpaceToComplexPair t') (hd : IsDeckRelated g t x) : IsDeckRelated g t' x := by
  unfold IsDeckRelated at *; rwa [h] at hd

theorem hasExtendedCoverCoords_of_isDeckRelated {g : GluingData} (hZ : g.ExtendedCoverCoordsProperties) {t x : RealFourSpace} (hd : IsDeckRelated g t x) {a : LabeledPiece × ComplexTwoSpace}
    (ha : g.HasExtendedCoverCoords (expChart x) a) : g.HasExtendedCoverCoords (expChart t) a := by
  obtain ⟨j, k, m, hm⟩ := hd
  have := hZ.add_torusLattice _ _ (-j) (-k) ha
  convert this using 2
  all_goals simp only [expChart, hm]
  · rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp only [GluingData.torusLattice]; push_cast; ring

theorem relAfterWalls_refl_of_mem_pieceDomain {g : GluingData} {a : LabeledPiece × ComplexTwoSpace} (h : a.2 ∈ g.pieceDomain a.1) : g.RelAfterWalls a a := Or.inl ⟨h, rfl⟩

theorem exists_collarChart_hasExtendedCoverCoords_of_related {g : GluingData} (X : ExtendedCollar g) (hZ : g.ExtendedCoverCoordsProperties) (hH : StrictMono X.heightFunction)
    (hfold : ∀ y ∈ truncatedSlab 11, IsFoldRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.negPlaneInvolution y)))
    {x : RealFourSpace} (hx0 : 0 ≤ x 0) {a : LabeledPiece × ComplexTwoSpace} (ha : g.HasExtendedCoverCoords (expChart x) a) {y' : RealFourSpace} (hy' : y' ∈ prongChartDomain)
    (hrel : IsDeckOrFoldRelated g (X.collarChart y') x) (hr : evenCoordsNorm y' < 5) :
    ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a := by
  have H0 : X.heightFunction 0 = 0 := by have := X.heightFunction_neg 0; simp at this; linarith
  have hr0 : TubeModelGeometry.invTubeRadius = 1 / 1000 := rfl
  rcases hrel with hd | ⟨x'', hf, hd⟩
  · refine ⟨y', hy', ?_, hr.le.trans (by norm_num), hasExtendedCoverCoords_of_isDeckRelated hZ hd ha⟩
    have e1 := apply_zero_eq_of_isDeckRelated hd; rw [collarChart_zero] at e1
    by_contra hneg; push Not at hneg
    have := hH hneg; rw [H0] at this; linarith
  · have e1 := apply_zero_eq_of_isDeckRelated hd; have e2 := apply_zero_eq_neg_of_isFoldRelated hf; rw [collarChart_zero] at e2
    have hle : y' 2 ≤ 0 := by
      by_contra hpos; push Not at hpos; have := hH hpos; rw [H0] at this; linarith
    obtain ⟨h0, h1, h2⟩ := hy'
    have hT : TubeModelGeometry.negPlaneInvolution y' ∈ prongChartDomain := ⟨by rw [negPlaneInvolution_zero, abs_neg]; exact h0,
      by rw [negPlaneInvolution_two]; rw [hr0] at h1 ⊢; linarith, by rw [negPlaneInvolution_two]; rw [hr0] at h1; linarith⟩
    refine ⟨_, hT, by rw [negPlaneInvolution_two]; linarith, by rw [evenCoordsNorm_negPlaneInvolution]; linarith, ?_⟩
    have hf' := hfold y' (mem_truncatedSlab_of_mem_prongChartDomain ⟨h0, h1, h2⟩)
    exact hasExtendedCoverCoords_of_isDeckRelated hZ (isDeckRelated_of_realFourSpaceToComplexPair_eq (realFourSpaceToComplexPair_eq_of_isFoldRelated hf hf') hd) ha

theorem eventually_sixteenthRoot_bounds (K : ℝ) : ∀ᶠ L in atTop, K + 2 * sixteenthRoot L ≤ L / 10 ^ 5 ∧ K ≤ sixteenthRoot L ∧ 0 < sixteenthRoot L ∧ 1000 ≤ L := by
  have ht : Tendsto sixteenthRoot atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually_ge_atTop (10 ^ 5 * (|K| + 2) + 1), eventually_ge_atTop 1000] with L hL h1000
  set t := sixteenthRoot L with ht_def
  have ht1 : 1 ≤ t := le_trans (by nlinarith [abs_nonneg K]) hL
  have hLt : L = t ^ 16 := by
    rw [ht_def, sixteenthRoot, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h2 : t ^ 2 ≤ t ^ 16 := pow_le_pow_right₀ ht1 (by norm_num)
  have h3 : t * (10 ^ 5 * (|K| + 2) + 1) ≤ t ^ 2 := by nlinarith
  have hK : K ≤ |K| := le_abs_self K
  have h4 : |K| ≤ |K| * t := by nlinarith [abs_nonneg K]
  refine ⟨?_, by linarith [abs_nonneg K], by linarith, h1000⟩
  rw [hLt]; nlinarith

theorem smoothRamp_nonneg {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : 0 ≤ smoothRamp a s := by
  unfold smoothRamp smoothStep
  rcases le_or_gt s 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · exact mul_nonneg hs.le (Real.smoothTransition.nonneg _)

theorem smoothRamp_le_max {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : smoothRamp a s ≤ max s 0 := by
  unfold smoothRamp smoothStep
  rcases le_or_gt s 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have := Real.smoothTransition.le_one (s - a)
    have : s * Real.smoothTransition (s - a) ≤ s := by nlinarith
    exact this.trans (le_max_left _ _)

theorem smoothRamp_eq_self {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  unfold smoothRamp smoothStep; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem abs_le_of_smoothRamp_add_le {a S s : ℝ} (ha : 0 ≤ a) (hS : a + 1 ≤ S) (h : smoothRamp a (2 * s) + smoothRamp a (-(2 * s)) ≤ S) :
    |s| ≤ S / 2 := by
  have h1 := smoothRamp_nonneg ha (2 * s); have h2 := smoothRamp_nonneg ha (-(2 * s))
  rw [abs_le]; constructor
  · by_contra hc; push Not at hc
    rw [smoothRamp_eq_self (show a + 1 ≤ -(2 * s) by linarith)] at h; linarith
  · by_contra hc; push Not at hc
    rw [smoothRamp_eq_self (show a + 1 ≤ 2 * s by linarith)] at h; linarith

theorem lt_abs_of_lt_smoothRamp_add {a S s : ℝ} (ha : 0 ≤ a) (h : S < smoothRamp a (2 * s) + smoothRamp a (-(2 * s))) : S / 2 < |s| := by
  have h1 := smoothRamp_le_max ha (2 * s); have h2 := smoothRamp_le_max ha (-(2 * s))
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left (by linarith)] at h1; rw [max_eq_right (by linarith)] at h2
    rw [abs_of_nonneg hs]; linarith
  · rw [max_eq_right (by linarith)] at h1; rw [max_eq_left (by linarith)] at h2
    rw [abs_of_nonpos hs]; linarith

end MonopoleEquations.CollarDomainCover
