import MonopoleEquations.AreaEstimates.CollarLatticePeriodicity
open scoped ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CollarAreaBound
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

variable (P : LengthIndependentData)

lemma abs_complexCoordinate_re_im_le (hS : P.StandardHypotheses) (hL : P.IsStationaryAfterSix) {B : ℝ} (hB : P.baseBound ≤ B) (x : ℂ) (hx1 : |x.re| ≤ P.baseModulus / 2)
    (hx2 : |x.im| ≤ π) : |(P.complexCoordinate 6 B x).re| ≤ 2 * (P.halfBaseModulus + B) ∧ |(P.complexCoordinate 6 B x).im| ≤ 6 * π := by
  have hZ := (hL 0 6 B le_rfl).2.2 x
  have hl := baseModulus_ge_two_thousand P hS
  have hP0 : P.halfBaseModulus = P.baseModulus / 2 := rfl
  have hP : 0 < P.halfBaseModulus := by rw [hP0]; linarith
  set u := x.re + P.baseModulus / 2 * P.twists.angularTwist x.im with hu
  have hg := angularTwist_nonneg_and_le_one P.twists x.im hx2
  rw [abs_le] at hx1
  have hu1 : -(2 * P.halfBaseModulus) ≤ u := by rw [hu, hP0]; nlinarith
  have hu2 : u ≤ 2 * P.halfBaseModulus := by rw [hu, hP0]; nlinarith
  rw [hZ]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add]
  constructor
  · have hmono : StrictMono (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B) :=
      strictMono_of_deriv_pos (hS.isAdmissible.isSmoothDiffeoFamily_collarStretch.2 1 B zero_le_one le_rfl (by linarith))
    have e2 := periodicCollarStretch_add_int_mul P.basePuncture P.halfBaseModulus P.sliceParam B 0 hP.ne' 2
    have e3 := periodicCollarStretch_add_int_mul P.basePuncture P.halfBaseModulus P.sliceParam B 0 hP.ne' (-2)
    rw [periodicCollarStretch_zero] at e2 e3
    push_cast at e2 e3
    simp only [zero_add] at e2 e3
    have a1 := hmono.monotone hu2
    have a2 := hmono.monotone hu1
    rw [show -(2 * P.halfBaseModulus) = -2 * P.halfBaseModulus by ring] at a2
    rw [abs_le]; constructor <;> linarith
  · have hr := abs_sub_round (u / P.halfBaseModulus)
    have hq : |u / P.halfBaseModulus| ≤ 2 := by
      rw [abs_div, abs_of_pos hP, div_le_iff₀ hP, abs_le]; constructor <;> linarith
    rw [abs_le] at hr hq
    have s1 := Real.smoothTransition.nonneg ((48 * centeredRemainder P.halfBaseModulus u / P.basePuncture + 1) / 2)
    have s2 := Real.smoothTransition.le_one ((48 * centeredRemainder P.halfBaseModulus u / P.basePuncture + 1) / 2)
    have hs : quasiPeriodicStep P.basePuncture P.halfBaseModulus u = round (u / P.halfBaseModulus) + smoothStep ((48 * centeredRemainder P.halfBaseModulus u / P.basePuncture + 1) / 2) := rfl
    have t1 : -(5 / 2 : ℝ) ≤ quasiPeriodicStep P.basePuncture P.halfBaseModulus u := by rw [hs]; linarith
    have t2 : quasiPeriodicStep P.basePuncture P.halfBaseModulus u ≤ 7 / 2 := by rw [hs]; linarith
    have hpi := Real.pi_pos
    have p1 : π * quasiPeriodicStep P.basePuncture P.halfBaseModulus u ≤ π * (7 / 2) := mul_le_mul_of_nonneg_left t2 hpi.le
    have p2 : π * (-(5 / 2)) ≤ π * quasiPeriodicStep P.basePuncture P.halfBaseModulus u := mul_le_mul_of_nonneg_left t1 hpi.le
    rw [abs_le] at hx2
    rw [abs_le]; constructor <;> nlinarith

lemma arctanSinh_twelve_nonneg : 0 ≤ TubeModelGeometry.arctanSinh 12 := by
  simp only [TubeModelGeometry.arctanSinh]; exact Real.arctan_nonneg.2 (Real.sinh_nonneg_iff.2 (by norm_num))

lemma exists_latticeShift_mem_strip_or_thickStrip (hS : P.StandardHypotheses) (hL : P.IsStationaryAfterSix) {B : ℝ} (hB : P.baseBound ≤ B) (x : ℂ) (hx1 : |x.re| ≤ P.baseModulus / 2)
    (hx2 : |x.im| ≤ π) :
    ∃ j ∈ Finset.Icc (-10 : ℤ) 10, ∃ k ∈ Finset.Icc (-10 : ℤ) 10,
      (|(P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k)).re| ≤ P.collarLength B / 2 - P.collarMargin ∧
        |(P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k)).im| ≤ 2 * π) ∨
      (P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k) - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 3 ∧
        |(P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k)).im| ≤ 2 * π) := by
  have hB' : P.baseBound - 1 < B := by linarith
  obtain ⟨hr, hm⟩ := abs_complexCoordinate_re_im_le P hS hL hB x hx1 hx2
  obtain ⟨r, hr'⟩ : ∃ r, (P.complexCoordinate 6 B x).re = r := ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ : ∃ m, (P.complexCoordinate 6 B x).im = m := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, P.halfBaseModulus + B = T := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, P.collarLength B / 2 - P.collarMargin = w := ⟨_, rfl⟩
  rw [hr', hT] at hr; rw [hm'] at hm
  have hl := baseModulus_ge_two_thousand P hS
  have hR : P.bumpRadius = P.baseModulus + 10 := rfl
  have hP0 : P.halfBaseModulus = P.baseModulus / 2 := rfl
  have hss := hS.isAdmissible.one_le_neckShift
  have hB0 := hS.isAdmissible.ten_mul_radius_le_stretchThreshold
  have hT0 : 0 < T := by rw [← hT, hP0]; linarith
  have hw' : w = B / 2 - P.sliceParam - P.bumpRadius - 2 := by rw [← hw]; simp only [LengthIndependentData.collarLength, LengthIndependentData.collarMargin, LengthIndependentData.halfBaseModulus]; ring
  have hw0 : 0 ≤ w := by
    obtain ⟨g1, g2⟩ := hS.isAdmissible.arctanSinh_estimate_of_threshold_le B hB
    have h12 := arctanSinh_twelve_nonneg
    have hpi := Real.pi_pos
    have : 0 ≤ TubeModelGeometry.arctanSinh 12 * P.collarLength B / π := by
      apply div_nonneg _ hpi.le; apply mul_nonneg h12; linarith
    linarith
  have hwT : w ≤ T := by rw [hw', ← hT, hP0]; linarith
  rw [abs_le] at hr hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌈(-w - r) / T⌉ := ⟨_, rfl⟩
  have hn1 : -w - r ≤ n * T := by
    have := Int.le_ceil ((-w - r) / T); rw [← hn, div_le_iff₀ hT0] at this; exact this
  have hn2 : n * T < -w - r + T := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((-w - r) / T)) hT0
    rw [← hn, add_mul, div_mul_cancel₀ _ hT0.ne', one_mul] at this; exact this
  have hn3 : (-3 : ℝ) ≤ n := le_of_mul_le_mul_right (by linarith) hT0
  have hn4 : (n : ℝ) < 3 := lt_of_mul_lt_mul_right (by linarith) hT0.le
  have hn3' : -3 ≤ n := by exact_mod_cast hn3
  have hn4' : n ≤ 2 := by
    have : n < 3 := by exact_mod_cast hn4
    omega
  have hpi := Real.pi_pos
  obtain ⟨v, hv⟩ : ∃ v, (m + 2 * π * n / 3) / (4 * π) = v := ⟨_, rfl⟩
  have hv' : v * (4 * π) = m + 2 * π * n / 3 := by rw [← hv, div_mul_cancel₀ _ (by positivity)]
  have hv2 : |v| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨j, hj⟩ : ∃ j : ℤ, round v = j := ⟨_, rfl⟩
  have hj1 := abs_sub_round v
  rw [hj] at hj1
  rw [abs_le] at hj1 hv2
  have hj2 : -2 ≤ j := by
    have : (-3 : ℝ) < j := by linarith
    have : -3 < j := by exact_mod_cast this
    omega
  have hj3 : j ≤ 2 := by
    have : (j : ℝ) < 3 := by linarith
    have : j < 3 := by exact_mod_cast this
    omega
  refine ⟨j, by rw [Finset.mem_Icc]; omega, n - 2 * j, by rw [Finset.mem_Icc]; omega, ?_⟩
  have hdeck := (hS.coordinateFamilySpec.complexCoordinate_map_add_latticePoint 6 B hB' x j (n - 2 * j)).1
  obtain ⟨lre, lim⟩ := periodLatticePoint_re_im P hS B j (n - 2 * j)
  have hre : (P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j (n - 2 * j))).re = r + n * T := by
    rw [hdeck, add_re, lre, hr', ← hT]; push_cast; ring
  have him : (P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j (n - 2 * j))).im = 4 * π * (v - j) := by
    rw [hdeck, add_im, lim, hm']; push_cast; linear_combination -hv'
  have him2 : |(P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j (n - 2 * j))).im| ≤ 2 * π := by
    rw [him, abs_le]; constructor <;> nlinarith
  by_cases hc : r + n * T ≤ w
  · left; refine ⟨?_, him2⟩
    rw [hre, hw, abs_le]; constructor <;> linarith
  · right; refine ⟨?_, him2⟩
    push Not at hc
    simp only [LengthIndependentData.thickStrip, mem_ofPred_eq, sub_re, ofReal_re]
    rw [hre]
    constructor
    · rw [hw'] at hc; linarith
    · rw [hw'] at hc hn2; rw [← hT, hP0] at hn2 ⊢; linarith

end MonopoleEquations.CollarAreaBound
