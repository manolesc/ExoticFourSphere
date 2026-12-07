import MonopoleEquations.CuspNeckDensities.LongNeckLogNormIdentities
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


section
variable {G Gi : ℝ → ℝ} [Fact NeckRescalingFamilyProperties] (hG : IsNeckCoordinate G Gi)
include hG

theorem lineNeckRescale_comp {A A' A'' : ℝ} (h : 0 < A) (h' : 0 < A') (h'' : 0 < A'') (x : ℝ) :
    lineNeckRescale G Gi A' A'' (lineNeckRescale G Gi A A' x) = lineNeckRescale G Gi A A'' x :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A' h h').1 A'' h'').1 x |>.1
theorem lineNeckRescale_self {A : ℝ} (h : 0 < A) (x : ℝ) : lineNeckRescale G Gi A A x = x :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A h h).2.1 x).1
theorem deriv_lineNeckRescale_pos {A A' : ℝ} (h : 0 < A) (h' : 0 < A') (x : ℝ) : 0 < deriv (lineNeckRescale G Gi A A') x :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A' h h').2.1 x).2.2.1
theorem lineNeckRescale_sub_left {A A' : ℝ} (h : 0 < A) (h' : 0 < A') (x : ℝ) :
    lineNeckRescale G Gi A A' (A - x) = A' - lineNeckRescale G Gi A A' x :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A' h h').2.1 x).2.2.2.2.1
theorem lineNeckRescale_eq_self_of_le {A A' : ℝ} (h : 0 < A) (h' : 0 < A') {x : ℝ} (hx : x ≤ min A A' / 4) :
    lineNeckRescale G Gi A A' x = x :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A' h h').2.1 x).2.2.2.2.2.2.2.1 hx
theorem lineNeckRescale_eq_shift_of_le {A A' : ℝ} (h : 0 < A) (h' : 0 < A') {x : ℝ} (hx : A - min A A' / 4 ≤ x) :
    lineNeckRescale G Gi A A' x = x - A + A' :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A' h h').2.1 x).2.2.2.2.2.2.2.2.1 hx
theorem radialNeckRescale_comp {A A' A'' : ℝ} (h : 0 < A) (h' : 0 < A') (h'' : 0 < A'') (ζ : ℂ) :
    radialNeckMap G Gi A' A'' (radialNeckMap G Gi A A' ζ) = radialNeckMap G Gi A A'' ζ :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A' h h').1 A'' h'').2 ζ
theorem radialNeckRescale_self {A : ℝ} (h : 0 < A) (ζ : ℂ) : radialNeckMap G Gi A A ζ = ζ :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A h h).2.2 ζ).1
theorem radialNeckRescale_ne_zero_and_logNorm {A A' : ℝ} (h : 0 < A) (h' : 0 < A') {ζ : ℂ} (hζ : ζ ≠ 0) : radialNeckMap G Gi A A' ζ ≠ 0 ∧
    -logNorm (radialNeckMap G Gi A A' ζ) = lineNeckRescale G Gi (2 * A) (2 * A') (-logNorm ζ) ∧ unitVector (radialNeckMap G Gi A A' ζ) = unitVector ζ :=
  ((((Fact.out : NeckRescalingFamilyProperties) G Gi hG).2.2.2.2 A A' h h').2.2 ζ).2.2.2.1 hζ

theorem le_lineNeckRescale {A A' b x : ℝ} (h : 0 < A) (h' : 0 < A') (hb : b ≤ min A A' / 4) (hx : b ≤ x) :
    b ≤ lineNeckRescale G Gi A A' x := by
  by_contra hc
  rw [not_le] at hc
  have h1 := lineNeckRescale_comp hG h h' h x
  rw [lineNeckRescale_self hG h, lineNeckRescale_eq_self_of_le hG h' h (by rw [min_comm]; linarith)] at h1
  linarith
theorem lineNeckRescale_le_sub {A A' b x : ℝ} (h : 0 < A) (h' : 0 < A') (hb : b ≤ min A A' / 4) (hx : x ≤ A - b) :
    lineNeckRescale G Gi A A' x ≤ A' - b := by
  by_contra hc
  rw [not_le] at hc
  have h1 := lineNeckRescale_comp hG h h' h x
  rw [lineNeckRescale_self hG h, lineNeckRescale_eq_shift_of_le hG h' h (by rw [min_comm]; linarith)] at h1
  linarith
end

variable (P : LengthIndependentData)
def IsNeckPoint (l : ℝ) (ζ : ℂ) : Prop := ζ ≠ 0 ∧ P.constants.terminalDepth + 9 ≤ -logNorm ζ ∧ -logNorm ζ ≤ 2 * l - (P.constants.terminalDepth + 9)

variable {P}
theorem constant_bounds (hS : P.StandardHypotheses) : 31 ≤ P.constants.terminalDepth + 9 ∧ 2300 ≤ P.baseModulus ∧ P.constants.terminalDepth + 9 ≤ P.baseModulus / 2 ∧ 1 ≤ P.constants.lengthOffset ∧ 20 ≤ P.constants.initialDepth := by
  have a := hS.isAdmissible.twenty_le_initialDepth; have b := hS.isAdmissible.initialDepth_add_two_le_terminalDepth; have c := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have d := hS.isAdmissible.one_le_lengthOffset
  refine ⟨?_, ?_, ?_, d, a⟩ <;> linarith

theorem IsNeckPoint.norm_le (hS : P.StandardHypotheses) {l : ℝ} {ζ : ℂ} (h : IsNeckPoint P l ζ) : ‖ζ‖ ≤ 1 / 10000 := by
  rw [norm_eq_exp_logNorm h.1]
  have := exp_neg_le_of_le (x := -logNorm ζ) (by linarith [(constant_bounds hS).1, h.2.1])
  simpa using this

theorem IsNeckPoint.le_norm_exp_mul (hS : P.StandardHypotheses) {l : ℝ} {ζ : ℂ} (h : IsNeckPoint P l ζ) : 101 ≤ ‖(Real.exp (2 * l) : ℂ) * ζ‖ := by
  rw [norm_mul, norm_eq_exp_logNorm h.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_add]
  have h1 := exp_neg_le_of_le (x := 2 * l + logNorm ζ) (by linarith [(constant_bounds hS).1, h.2.2])
  rw [Real.exp_neg] at h1
  have p := Real.exp_pos (2 * l + logNorm ζ)
  rw [inv_eq_one_div, div_le_div_iff₀ p (by norm_num)] at h1
  linarith

theorem IsNeckPoint.radialNeckRescale [Fact NeckRescalingFamilyProperties] (hS : P.StandardHypotheses) {l l' : ℝ} {ζ : ℂ} (hl : P.baseModulus ≤ l) (hl' : P.baseModulus ≤ l') (h : IsNeckPoint P l ζ) :
    IsNeckPoint P l' (radialNeckMap P.profile P.profileInv l l' ζ) := by
  have c := constant_bounds hS
  have p : 0 < l := by linarith
  have p' : 0 < l' := by linarith
  obtain ⟨h1, h2, -⟩ := radialNeckRescale_ne_zero_and_logNorm hS.isAdmissible.isNeckCoordinate p p' h.1
  have hm : P.constants.terminalDepth + 9 ≤ min (2 * l) (2 * l') / 4 := by
    rcases le_total (2 * l) (2 * l') with q | q
    · rw [min_eq_left q]; linarith
    · rw [min_eq_right q]; linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]; exact le_lineNeckRescale hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hm h.2.1
  · rw [h2]; exact lineNeckRescale_le_sub hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hm h.2.2

theorem latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

theorem IsNeckPoint.norm_twoArtanhHalf_lt [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {l : ℝ} {ζ : ℂ} (h : IsNeckPoint P l ζ) :
    ‖twoArtanhHalf ζ‖ < 1 / 400 ∧ localCoordAtOne (exp (twoArtanhHalf ζ)) = ζ ∧ twoArtanhHalf ζ ≠ 0 := by
  have s := h.norm_le hS
  have a := ((Fact.out : TwoArtanhHalfProperties).norm_twoArtanhHalf_bounds ζ (by linarith))
  have b := ((Fact.out : TwoArtanhHalfProperties).localCoord_exp_twoArtanhHalf ζ (by linarith)).1
  refine ⟨by linarith, b, ?_⟩
  intro e
  rw [e] at a
  have : 0 < ‖ζ‖ := norm_pos_iff.mpr h.1
  simp at a; linarith

theorem latticeReduce_of_norm_lt [Fact TwoArtanhHalfProperties] {l : ℝ} (hl : 4 ≤ l) {z : ℂ} (hz : ‖z‖ < 2) : latticeReduce l z = z := by
  have := (((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.2 0 0).2.2.2 (by rwa [latticePoint_zero_zero, sub_zero])
  rw [latticeReduce, this.1, this.2, latticePoint_zero_zero, sub_zero]

theorem modulusChange_twoArtanhHalf [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {l l' : ℝ} {ζ : ℂ} (hl : P.baseModulus ≤ l) (hl' : P.baseModulus ≤ l') (h : IsNeckPoint P l ζ) :
    P.modulusChange l l' (twoArtanhHalf ζ) = twoArtanhHalf (radialNeckMap P.profile P.profileInv l l' ζ) := by
  have c := constant_bounds hS
  have a := h.norm_twoArtanhHalf_lt hS
  have := ((hS.modulusChangeSpec.map_near_latticePoint l l' (by linarith) (by linarith) (twoArtanhHalf ζ) 0 0).2
    (by rw [latticePoint_zero_zero, sub_zero]; linarith)).1
  rw [latticePoint_zero_zero, latticePoint_zero_zero, sub_zero, zero_add, a.2.1] at this
  exact this

theorem IsNeckPoint.twoArtanhHalf_mem_offPunctures [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] (hS : P.StandardHypotheses) {l : ℝ} {ζ : ℂ} (hl : P.baseModulus ≤ l) (h : IsNeckPoint P l ζ) :
    twoArtanhHalf ζ ∈ offPunctures l := by
  have c := constant_bounds hS
  have a := h.norm_twoArtanhHalf_lt hS
  have pu := ((Fact.out : PunctureEstimatesHold) l (by linarith)).localCoordAtOne_exp_puncturePos
  have hn : Real.exp (-(2 * l)) < ‖ζ‖ := by
    rw [norm_eq_exp_logNorm h.1]; apply Real.exp_lt_exp.mpr; linarith [h.2.2]
  have pe := Real.exp_pos (-(2 * l))
  have key : ∀ W : ℂ, ‖localCoordAtOne (exp W)‖ = Real.exp (-(2 * l)) / 2 → twoArtanhHalf ζ ≠ W := by
    intro W hW e
    rw [← e, a.2.1] at hW
    linarith
  rw [SurfaceDegenerationHypotheses.offPunctures, mem_setOf_eq, latticeReduce_of_norm_lt (by linarith) (by linarith)]
  constructor
  · apply key; rw [pu.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  · apply key; rw [pu.2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem IsNeckPoint.abs_logNorm_twistCoordOfLog_le [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {l : ℝ} {ζ : ℂ} (h : IsNeckPoint P l ζ) : |logNorm (twistCoordOfLog l (twoArtanhHalf ζ))| ≤ 1 := by
  rw [twistCoordOfLog, (h.norm_twoArtanhHalf_lt hS).2.1]; exact abs_logNorm_twistCoordinate_le_one (h.le_norm_exp_mul hS)

end MonopoleEquations.LongNeckCharts
