import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CollarMap
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.SurfaceDegenerationHypotheses

lemma collarMap_re (P : LengthIndependentData) (p : ℝ × ℝ) :
    (P.collarMap p).re = p.2 * P.basePuncture / 48 - P.baseModulus / 2 * P.twists.angularTwist (2 * p.1) := by
  simp [LengthIndependentData.collarMap]

lemma collarMap_im (P : LengthIndependentData) (p : ℝ × ℝ) : (P.collarMap p).im = 2 * p.1 := by simp [LengthIndependentData.collarMap]

lemma latticePoint_re (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).re = j * l := by simp [rectangularLatticePoint]

lemma latticePoint_im (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).im = k * (2 * π) := by simp [rectangularLatticePoint]

lemma angularTwist_add_int_mul_two_pi (t : TwistFunctions) (θ : ℝ) (k : ℤ) : t.angularTwist (θ + k * (2 * π)) = t.angularTwist θ + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show θ + ((i : ℝ) + 1) * (2 * π) = (θ + i * (2 * π)) + 2 * π by ring, t.angularTwist_add_two_pi, ih]; ring
  | pred i ih =>
    have := t.angularTwist_add_two_pi (θ + (-(i : ℝ) - 1) * (2 * π))
    rw [show θ + (-(i : ℝ) - 1) * (2 * π) + 2 * π = θ + (-(i : ℝ)) * (2 * π) by ring] at this
    push_cast at ih ⊢; linarith

lemma areaCoord_add_int_mul_depth (g : GluingData) (s : ℝ) (k : ℤ) : g.areaCoord (s + k * g.depth) = g.areaCoord s + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show s + ((i : ℝ) + 1) * g.depth = (s + i * g.depth) + g.depth by ring, g.areaCoord_add_depth, ih]; ring
  | pred i ih =>
    have := g.areaCoord_add_depth (s + (-(i : ℝ) - 1) * g.depth)
    rw [show s + (-(i : ℝ) - 1) * g.depth + g.depth = s + (-(i : ℝ)) * g.depth by ring] at this
    push_cast at ih ⊢; linarith

lemma smoothStep_one_sub (t : ℝ) : smoothStep (1 - t) = 1 - smoothStep t := by
  have h := Real.smoothTransition.pos_denom t
  have h' : expNegInvGlue (1 - t) + expNegInvGlue t ≠ 0 := by rw [add_comm]; exact h.ne'
  unfold smoothStep Real.smoothTransition
  rw [show 1 - (1 - t) = t by ring]
  field_simp
  ring

lemma monotone_arctanSinh : Monotone TubeModelGeometry.arctanSinh := fun _ _ h =>
  Real.arctan_strictMono.monotone (Real.sinh_strictMono.monotone h)

lemma arctanSinh_neg (n : ℝ) : TubeModelGeometry.arctanSinh (-n) = -TubeModelGeometry.arctanSinh n := by simp [TubeModelGeometry.arctanSinh, Real.sinh_neg, Real.arctan_neg]

lemma abs_arctanSinh_le_of_abs_lt {n : ℝ} (h : |n| < 12) : |TubeModelGeometry.arctanSinh n| ≤ TubeModelGeometry.arctanSinh 12 := by
  rw [abs_le]; obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ⟨by rw [← arctanSinh_neg]; exact monotone_arctanSinh h1.le, monotone_arctanSinh h2.le⟩

lemma round_div_eq_zero_of_abs_le {P₀ u : ℝ} (hP : 1 < P₀) (hu : |u| ≤ 1 / 4) : round (u / P₀) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hP0 : 0 < P₀ := by linarith
  rw [round_eq_zero_iff]
  constructor
  · rw [le_div_iff₀ hP0]; nlinarith
  · rw [div_lt_iff₀ hP0]; nlinarith

lemma periodicCollarStretch_eq_of_abs_le {s₀ P₀ s B u : ℝ} (hs : 0 < s₀) (h1 : s₀ ≤ 1) (hP : 1 < P₀) (hu : |u| ≤ s₀ / 4) :
    periodicCollarStretch s₀ P₀ s 1 B u = (P₀ + B + 2 * s) / π * TubeModelGeometry.arctanSinh (48 * u / s₀) := by
  have hr := round_div_eq_zero_of_abs_le hP (u := u) (by linarith)
  have h0 : smoothStep (4 * |u| / s₀ - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_one hs]; linarith
  simp only [periodicCollarStretch, centeredRemainder, hr, collarStretch]
  simp [h0]

lemma quasiPeriodicStep_eq_of_abs_le {s₀ P₀ u : ℝ} (h1 : s₀ ≤ 1) (hP : 1 < P₀) (hu : |u| ≤ s₀ / 4) :
    quasiPeriodicStep s₀ P₀ u = smoothStep ((48 * u / s₀ + 1) / 2) := by
  have hr := round_div_eq_zero_of_abs_le hP (u := u) (by linarith)
  simp [quasiPeriodicStep, centeredRemainder, hr]

def inverseChartCoords (P : LengthIndependentData) (x : ℂ) : ℝ × ℝ := (x.im / 2, (x.re + P.baseModulus / 2 * P.twists.angularTwist x.im) * 48 / P.basePuncture)

lemma contDiff_collarMap (P : LengthIndependentData) : ContDiff ℝ ∞ P.collarMap := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * P.basePuncture / 48 - P.baseModulus / 2 * P.twists.angularTwist (2 * p.1)) :=
    ((contDiff_snd.mul contDiff_const).div_const _).sub
      (contDiff_const.mul (P.twists.contDiff_angularTwist.comp (contDiff_const.mul contDiff_fst)))
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 2 * p.1) := contDiff_const.mul contDiff_fst
  exact (ofRealCLM.contDiff.comp h1).add ((ofRealCLM.contDiff.comp h2).mul contDiff_const)

lemma contDiff_inverseChartCoords (P : LengthIndependentData) : ContDiff ℝ ∞ (inverseChartCoords P) := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := imCLM.contDiff
  exact (him.div_const 2).prodMk
    (((hre.add (contDiff_const.mul (P.twists.contDiff_angularTwist.comp him))).mul contDiff_const).div_const _)

lemma inverseChartCoords_collarMap (P : LengthIndependentData) (hs : 0 < P.basePuncture) (p : ℝ × ℝ) : inverseChartCoords P (P.collarMap p) = p := by
  refine Prod.ext ?_ ?_
  · simp [inverseChartCoords, collarMap_im]
  · simp only [inverseChartCoords, collarMap_im, collarMap_re]; field_simp; ring

lemma collarMap_inverseChartCoords (P : LengthIndependentData) (hs : 0 < P.basePuncture) (x : ℂ) : P.collarMap (inverseChartCoords P x) = x := by
  apply Complex.ext
  · simp only [collarMap_re, inverseChartCoords]
    rw [show 2 * (x.im / 2) = x.im by ring]; field_simp; ring
  · simp only [collarMap_im, inverseChartCoords]; ring

lemma collarMap_add_two_pi (P : LengthIndependentData) (θ n : ℝ) : P.collarMap (θ + 2 * π, n) = P.collarMap (θ, n) + rectangularLatticePoint P.baseModulus (-1) 2 := by
  have h := angularTwist_add_int_mul_two_pi P.twists (2 * θ) 2
  push_cast at h
  apply Complex.ext
  · simp only [collarMap_re, Complex.add_re, latticePoint_re]
    rw [show 2 * (θ + 2 * π) = 2 * θ + 2 * (2 * π) by ring, h]; push_cast; ring
  · simp only [collarMap_im, Complex.add_im, latticePoint_im]; push_cast; ring

lemma collarMap_neg_eq_reflection (P : LengthIndependentData) (θ n : ℝ) : P.collarMap (θ, -n) = P.reflection (P.collarMap (θ, n)) := by
  apply Complex.ext
  · simp only [LengthIndependentData.reflection, collarMap_re, collarMap_im, Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.ofReal_re]
    ring
  · simp only [LengthIndependentData.reflection, collarMap_re, collarMap_im, Complex.sub_im, Complex.neg_im, Complex.conj_im, Complex.ofReal_im]
    ring

lemma collarMap_re_add_angularTwist_im (P : LengthIndependentData) (θ n : ℝ) :
    (P.collarMap (θ, n)).re + P.baseModulus / 2 * P.twists.angularTwist (P.collarMap (θ, n)).im = n * P.basePuncture / 48 := by
  simp only [collarMap_re, collarMap_im]; ring

lemma complexCoordinate_collarMap {P : LengthIndependentData} (hLate : P.IsStationaryAfterSix) (hl0 : 10 < P.baseModulus) (hs : 0 < P.basePuncture) (hs1 : P.basePuncture ≤ 1) {τ : ℝ} (B : ℝ)
    (hτ : 6 ≤ τ) (θ : ℝ) {n : ℝ} (hn : |n| < 12) :
    P.complexCoordinate τ B (P.collarMap (θ, n)) = ((P.collarLength B / π * TubeModelGeometry.arctanSinh n : ℝ) : ℂ) +
      ((2 * θ + 4 * π / 3 * (1 - smoothStep ((n + 1) / 2)) : ℝ) : ℂ) * I := by
  have hu : |n * P.basePuncture / 48| ≤ P.basePuncture / 4 := by
    rw [abs_div, abs_mul, abs_of_pos hs]; norm_num
    nlinarith
  have hP : 1 < P.halfBaseModulus := by unfold LengthIndependentData.halfBaseModulus; linarith
  have h48 : 48 * (n * P.basePuncture / 48) / P.basePuncture = n := by field_simp
  rw [((hLate 0 τ B hτ).2.2 _), collarMap_re_add_angularTwist_im, periodicCollarStretch_eq_of_abs_le hs hs1 hP hu, quasiPeriodicStep_eq_of_abs_le hs1 hP hu, h48, collarMap_im]
  rfl

end MonopoleEquations.CollarMap
