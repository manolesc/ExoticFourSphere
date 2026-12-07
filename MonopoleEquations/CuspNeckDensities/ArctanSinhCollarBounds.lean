import MonopoleEquations.CuspNeckDensities.EndDepthSumConjugation
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem abs_arctan_le_abs (y : ℝ) : |Real.arctan y| ≤ |y| := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := by
    intro y hy
    have h1 := Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
    rwa [Real.tan_arctan] at h1
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (Real.arctan_nonneg.2 hy)]; exact key y hy
  · rw [abs_of_neg hy, abs_of_neg (Real.arctan_lt_zero.2 hy)]
    have := key (-y) (by linarith)
    rw [Real.arctan_neg] at this; linarith

theorem sinh_one_le : Real.sinh 1 ≤ 1.36 := by
  rw [Real.sinh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_pos (-1)
  linarith

theorem abs_arctanSinh_le_of_abs_le_one {r : ℝ} (hr : |r| ≤ 1) : |TubeModelGeometry.arctanSinh r| ≤ 1.36 := by
  unfold TubeModelGeometry.arctanSinh
  refine (abs_arctan_le_abs _).trans ?_
  have h1 := abs_le.1 hr
  have a1 : Real.sinh r ≤ Real.sinh 1 := Real.sinh_le_sinh.2 h1.2
  have a2 : Real.sinh (-1) ≤ Real.sinh r := Real.sinh_le_sinh.2 h1.1
  rw [Real.sinh_neg] at a2
  have := sinh_one_le
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem pi_div_two_sub_le_arctanSinh_twelve : π / 2 - 1 / 3000 ≤ TubeModelGeometry.arctanSinh 12 := by
  unfold TubeModelGeometry.arctanSinh
  have he : (2.7 : ℝ) ^ 12 ≤ Real.exp 12 := by
    have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  have hs : 3000 ≤ Real.sinh 12 := by
    rw [Real.sinh_eq]
    have : Real.exp (-12) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    norm_num at he ⊢
    linarith
  have hpos : 0 < Real.sinh 12 := by linarith
  have h1 := Real.arctan_inv_of_pos hpos
  have h2 : Real.arctan (Real.sinh 12)⁻¹ ≤ (Real.sinh 12)⁻¹ := by
    have := abs_arctan_le_abs (Real.sinh 12)⁻¹
    rw [abs_of_pos (inv_pos.2 hpos)] at this
    exact (le_abs_self _).trans this
  have h3 : (Real.sinh 12)⁻¹ ≤ 1 / 3000 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs
  linarith

theorem mul_collarMargin_le_collarLength (P : LengthIndependentData) (hadm : P.IsAdmissible) {B : ℝ} (hB : P.baseBound ≤ B) : 9000 * P.collarMargin ≤ P.collarLength B := by
  have h := (hadm.arctanSinh_estimate_of_threshold_le B hB).1
  have h2 := (hadm.arctanSinh_estimate_of_threshold_le B hB).2
  have hpi := Real.pi_gt_d2
  have hAB : 0 < P.collarLength B := by nlinarith [Real.pi_pos]
  have hg := pi_div_two_sub_le_arctanSinh_twelve
  have h3 : (π / 2 - 1 / 3000) * P.collarLength B / π ≤ TubeModelGeometry.arctanSinh 12 * P.collarLength B / π := by
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact mul_le_mul_of_nonneg_right hg hAB.le
  have h4 : (π / 2 - 1 / 3000) * P.collarLength B / π = P.collarLength B / 2 - P.collarLength B / (3000 * π) := by
    field_simp
  have h5 : P.collarLength B / (3000 * π) ≤ P.collarLength B / 9000 := by
    apply div_le_div_of_nonneg_left hAB.le (by norm_num) (by linarith)
  linarith

theorem latticeBumpSum_eq_zero_of_abs_re_sub_neckPeriod_lt (P : LengthIndependentData) (hUfl : LatticeBumpSumProperties) (hadm : P.IsAdmissible) {τ B : ℝ} (hb : smoothStep (τ - 4) = 1)
    (hσ : smoothStep (τ - 2) = 1) (hs0 : 0 < P.basePuncture) (hs0' : P.basePuncture ≤ P.halfBaseModulus) (hB : 0 < B) (j : ℤ) (w : ℂ)
    (hw : |w.re - j * P.neckPeriod τ B| < B / 2 - P.bumpRadius) :
    (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, w) ∈ latticeBumpSumDomain ∧ latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) w = 0 := by
  have hR : 0 < P.bumpRadius := by
    have := hadm.hundred_mul_terminalDepth_add_lengthOffset_le; have := hadm.one_le_lengthOffset; have := hadm.initialDepth_add_two_le_terminalDepth; have := hadm.twenty_le_initialDepth; unfold LengthIndependentData.bumpRadius; nlinarith
  have hl0 : P.baseModulus = 2 * P.halfBaseModulus := by unfold LengthIndependentData.halfBaseModulus; ring
  have hper : P.neckPeriod τ B = P.halfBaseModulus + B := by simp [LengthIndependentData.neckPeriod, hb]
  have hbas : (P.secondPeriod τ B * conj (P.firstPeriod τ B)).im ≠ 0 := by
    have : 0 < P.baseModulus := by have := hadm.hundred_mul_terminalDepth_add_lengthOffset_le; have := hadm.one_le_lengthOffset; have := hadm.initialDepth_add_two_le_terminalDepth; have := hadm.twenty_le_initialDepth; nlinarith
    simp [LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, hb, hσ]
    intro h; linarith
  have hre : ∀ m : ℤ × ℤ, (latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m).re = ((2 * m.1 + m.2 : ℤ) : ℝ) * P.neckPeriod τ B := by
    intro m
    simp [latticePoint, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, hb, hσ, hper]
    rw [hl0]; ring
  have hp : (P.polePosition τ B).re = P.basePuncture + B / 2 := by simp [LengthIndependentData.polePosition, hb]
  have key : ∀ (q : ℤ), B / 2 ≤ |q * P.neckPeriod τ B - (P.basePuncture + B / 2)| ∧ B / 2 ≤ |q * P.neckPeriod τ B + (P.basePuncture + B / 2)| := by
    intro q
    rw [hper]
    rcases le_or_gt q 0 with hq | hq
    · have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
      constructor
      · rw [abs_of_neg (by nlinarith)]; nlinarith
      · rcases lt_or_eq_of_le hq with hq2 | hq2
        · have hq3 : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
          rw [abs_of_neg (by nlinarith)]; nlinarith
        · subst hq2; simp; rw [abs_of_pos (by linarith)]; linarith
    · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      constructor
      · rw [abs_of_pos (by nlinarith)]; nlinarith
      · rw [abs_of_pos (by nlinarith)]; nlinarith
  have hfar : ∀ m : ℤ × ℤ, P.bumpRadius < ‖w - P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m‖ ∧
      P.bumpRadius < ‖w + P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m‖ := by
    intro m
    have hk := key (j - (2 * m.1 + m.2))
    have e1 : (w - P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m).re =
        (w.re - j * P.neckPeriod τ B) + (((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B - (P.basePuncture + B / 2)) := by
      simp only [sub_re, hre, hp]; push_cast; ring
    have e2 : (w + P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m).re =
        (w.re - j * P.neckPeriod τ B) + (((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B + (P.basePuncture + B / 2)) := by
      simp only [sub_re, add_re, hre, hp]; push_cast; ring
    constructor
    · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [e1]
      have h := abs_add_le ((w.re - j * P.neckPeriod τ B) + (((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B - (P.basePuncture + B / 2)))
        (-(w.re - j * P.neckPeriod τ B))
      rw [abs_neg] at h
      have : (w.re - j * P.neckPeriod τ B) + (((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B - (P.basePuncture + B / 2)) +
        -(w.re - j * P.neckPeriod τ B) = ((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B - (P.basePuncture + B / 2) := by ring
      rw [this] at h
      linarith [hk.1]
    · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [e2]
      have h := abs_add_le ((w.re - j * P.neckPeriod τ B) + (((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B + (P.basePuncture + B / 2)))
        (-(w.re - j * P.neckPeriod τ B))
      rw [abs_neg] at h
      have : (w.re - j * P.neckPeriod τ B) + (((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B + (P.basePuncture + B / 2)) +
        -(w.re - j * P.neckPeriod τ B) = ((j - (2 * m.1 + m.2) : ℤ) : ℝ) * P.neckPeriod τ B + (P.basePuncture + B / 2) := by ring
      rw [this] at h
      linarith [hk.2]
  have hU := hUfl P.transition P.bumpRadius hadm.isSmoothConvexRamp hR
  have hmem : (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, w) ∈ latticeBumpSumDomain := by
    refine ⟨hbas, fun m => ⟨?_, ?_⟩⟩
    · intro h; have := (hfar m).1; rw [h, sub_self, norm_zero] at this; linarith
    · intro h; have := (hfar m).2; rw [h, sub_self, norm_zero] at this; linarith
  refine ⟨hmem, ?_⟩
  exact ((hU.2.2.2 _ _ _ hbas).2.2.2.2.1 w hmem).2.2.2 fun m => ⟨(hfar m).1.le, (hfar m).2.le⟩

end MonopoleEquations.DensityPositivity
