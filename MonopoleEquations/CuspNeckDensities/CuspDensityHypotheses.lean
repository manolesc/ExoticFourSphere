import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

structure DensityHypotheses (P : LengthIndependentData) : Prop where
  isAdmissible : P.IsAdmissible
  coordinateFamilySpec : P.CoordinateFamilySpec
  cuspDepthProperties : P.CuspDepthProperties
  initialDensityProperties : P.InitialDensityProperties
  punctureEstimatesHold : PunctureEstimatesHold
  latticeBumpSumProperties : LatticeBumpSumProperties
  latticeBumpSumLogGrowthBound : LatticeBumpSumLogGrowthBound
  periodicCosecantProfileProperties : PeriodicCosecantProfileProperties
  twoLogCosecantProfileProperties : TwoLogCosecantProfileProperties
  twoArtanhHalfProperties : TwoArtanhHalfProperties
  regularizedMaxSecondDerivSumGeMin : RegularizedMaxSecondDerivSumGeMin
  neckRescaleProperties : NeckRescalingFamilyProperties

variable {P : LengthIndependentData}

lemma constant_bounds (h : DensityHypotheses P) : 20 ≤ P.constants.initialDepth ∧ 1 ≤ P.constants.lengthOffset ∧ P.constants.initialDepth + 2 ≤ P.constants.terminalDepth ∧
    100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus ∧ 1 ≤ P.sliceParam ∧ 10 * P.bumpRadius ≤ P.baseBound :=
  ⟨h.isAdmissible.twenty_le_initialDepth, h.isAdmissible.one_le_lengthOffset, h.isAdmissible.initialDepth_add_two_le_terminalDepth, h.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le, h.isAdmissible.one_le_neckShift, h.isAdmissible.ten_mul_radius_le_stretchThreshold⟩

lemma le_baseModulus (h : DensityHypotheses P) : 2300 ≤ P.baseModulus := by
  obtain ⟨a, b, c, d, -⟩ := constant_bounds h; linarith

lemma bumpRadius_eq : P.bumpRadius = P.baseModulus + 10 := rfl

lemma le_baseBound (h : DensityHypotheses P) : 10 * (P.baseModulus + 10) ≤ P.baseBound := (constant_bounds h).2.2.2.2.2

lemma smoothStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos hx
lemma smoothStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le hx
lemma smoothStep_nonneg (x : ℝ) : 0 ≤ smoothStep x := Real.smoothTransition.nonneg x
lemma smoothStep_le_one (x : ℝ) : smoothStep x ≤ 1 := Real.smoothTransition.le_one x

lemma latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

lemma latticeReduce_self_of_norm_lt_two (ha : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) {z : ℂ} (hz : ‖z‖ < 2) : latticeReduce l z = z := by
  have := ((ha.abs_re_le_abs_im_le_reduce l hl z).2.2 0 0).2.2.2 (by simpa [rectangularLatticePoint] using hz)
  simp [latticeReduce, this.1, this.2, rectangularLatticePoint]

lemma latticeReduce_add_latticePoint (ha : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) (z : ℂ) (j k : ℤ) : latticeReduce l (z + rectangularLatticePoint l j k) = latticeReduce l z :=
  ((ha.abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.1

lemma eq_latticeReduce_add_latticePoint (l : ℝ) (z : ℂ) : z = latticeReduce l z + rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z) := by simp [latticeReduce]

lemma latticeReduce_latticeReduce (ha : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) (z : ℂ) : latticeReduce l (latticeReduce l z) = latticeReduce l z := by
  have : latticeReduce l z = z + rectangularLatticePoint l (-realLatticeIndex l z) (-imagLatticeIndex z) := by simp [latticeReduce, rectangularLatticePoint]; ring
  rw [this, latticeReduce_add_latticePoint ha hl]; exact this

lemma latticeReduce_mem_offPunctures_iff (ha : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) (z : ℂ) : latticeReduce l z ∈ offPunctures l ↔ z ∈ offPunctures l := by
  simp [offPunctures, latticeReduce_latticeReduce ha hl]

lemma regularizedMax_eq_right_of_one_le_sub {ρ : ℝ → ℝ} (hρ : IsSmoothPositivePart ρ) {x y : ℝ} (h : 1 ≤ y - x) : regularizedMax ρ x y = y := by
  simp [regularizedMax, hρ.eq_self_of_one_le _ h]

lemma regularizedMax_eq_left_of_sub_le_neg_one {ρ : ℝ → ℝ} (hρ : IsSmoothPositivePart ρ) {x y : ℝ} (h : y - x ≤ -1) : regularizedMax ρ x y = x := by
  simp [regularizedMax, hρ.eq_zero_of_le_neg_one _ h]

def InitialDensityBoundedNearThreshold (P : LengthIndependentData) (M : ℝ) : Prop := ∀ t a x, |t| ≤ 2 * scaleOfModulus P.constants P.baseModulus → 0 ≤ a → a ≤ 1 → x ∈ offPunctures P.baseModulus →
  P.cuspDepthThreshold - 1 ≤ P.cuspDepthOfData x → P.cuspDepthOfData x ≤ P.cuspDepthThreshold + 1 → initialDensity P.constants P.baseModulus t (P.twistedCoordinate P.baseModulus a x) ≤ M

end MonopoleEquations.CuspDensityBounds
