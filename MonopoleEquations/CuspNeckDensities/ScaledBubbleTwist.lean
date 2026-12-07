import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

lemma latticePoint_neg (l : ℝ) (j k : ℤ) : rectangularLatticePoint l (-j) (-k) = -rectangularLatticePoint l j k := by
  simp only [rectangularLatticePoint]; push_cast; ring

lemma le_baseModulus_of_isAdmissible {P : LengthIndependentData} (h : P.IsAdmissible) : 2300 ≤ P.baseModulus := by
  have := h.twenty_le_initialDepth; have := h.one_le_lengthOffset; have := h.initialDepth_add_two_le_terminalDepth; have := h.hundred_mul_terminalDepth_add_lengthOffset_le; linarith

lemma norm_ofReal_exp (x : ℝ) : ‖((Real.exp x : ℝ) : ℂ)‖ = Real.exp x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le]

lemma le_exp_two_mul_of_ten_lt {l : ℝ} (hl : 10 < l) : 200 ≤ Real.exp (2 * l) := by
  have := Real.quadratic_le_exp_of_nonneg (x := 2 * l) (by linarith); nlinarith

lemma exp_neg_two_mul_le_of_ten_lt {l : ℝ} (hl : 10 < l) : Real.exp (-(2 * l)) ≤ 1 / 200 := by
  rw [Real.exp_neg]; have := le_exp_two_mul_of_ten_lt hl
  rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this

section
variable [Fact TwoArtanhHalfProperties]
lemma latticeReduce_add_latticePoint {l : ℝ} (hl : 4 ≤ l) (z : ℂ) (j k : ℤ) : latticeReduce l (z + rectangularLatticePoint l j k) = latticeReduce l z :=
  (((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.1
lemma latticeIndex_eq_of_norm_sub_latticePoint_lt {l : ℝ} (hl : 4 ≤ l) {z : ℂ} {j k : ℤ} (h : ‖z - rectangularLatticePoint l j k‖ < 2) : realLatticeIndex l z = j ∧ imagLatticeIndex z = k :=
  (((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.2 h
lemma latticeReduce_eq_add_latticePoint (l : ℝ) (z : ℂ) : latticeReduce l z = z + rectangularLatticePoint l (-(realLatticeIndex l z)) (-(imagLatticeIndex z)) := by
  rw [latticePoint_neg]; simp [latticeReduce, sub_eq_add_neg]
lemma latticeReduce_latticeReduce {l : ℝ} (hl : 4 ≤ l) (z : ℂ) : latticeReduce l (latticeReduce l z) = latticeReduce l z := by
  conv_lhs => rw [latticeReduce_eq_add_latticePoint l z]
  exact latticeReduce_add_latticePoint hl z _ _
lemma latticeReduce_eq_self_of_norm_lt {l : ℝ} (hl : 4 ≤ l) {z : ℂ} (h : ‖z‖ < 2) : latticeReduce l z = z := by
  have := latticeIndex_eq_of_norm_sub_latticePoint_lt hl (j := 0) (k := 0) (by rwa [latticePoint_zero_zero, sub_zero])
  simp [latticeReduce, this.1, this.2, latticePoint_zero_zero]
lemma twoArtanhHalf_localCoordAtOne_exp {z : ℂ} (h : ‖z‖ < 3) : twoArtanhHalf (localCoordAtOne (exp z)) = z := ((Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp z h).1
lemma localCoordAtOne_exp_twoArtanhHalf {ζ : ℂ} (h : ‖ζ‖ < 2) : localCoordAtOne (exp (twoArtanhHalf ζ)) = ζ := ((Fact.out : TwoArtanhHalfProperties).localCoord_exp_twoArtanhHalf ζ h).1
end

section
variable (t : TwistFunctions)

lemma scaledBubbleTwist_eq (l a : ℝ) (ζ : ℂ) :
    scaledBubbleTwist t.radialTwist l a ζ = Real.exp (-(2 * l)) * bubbleTwist t.radialTwist a (Real.exp (2 * l) * ζ) := rfl

lemma exp_neg_two_mul_mul_exp_two_mul_mul (l : ℝ) (ζ : ℂ) : ((Real.exp (-(2 * l)) : ℝ) : ℂ) * ((Real.exp (2 * l) : ℝ) * ζ) = ζ := by
  rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one, one_mul]

lemma scaledBubbleTwist_eq_self_of_bubbleTwist_eq {l a : ℝ} {ζ : ℂ} (h : bubbleTwist t.radialTwist a (Real.exp (2 * l) * ζ) = Real.exp (2 * l) * ζ) :
    scaledBubbleTwist t.radialTwist l a ζ = ζ := by rw [scaledBubbleTwist_eq, h, exp_neg_two_mul_mul_exp_two_mul_mul]

lemma norm_exp_two_mul_mul (l : ℝ) (ζ : ℂ) : ‖((Real.exp (2 * l) : ℝ) : ℂ) * ζ‖ = Real.exp (2 * l) * ‖ζ‖ := by
  rw [norm_mul, norm_ofReal_exp]

lemma exp_two_mul_mul_three_mul_exp_neg (l : ℝ) : Real.exp (2 * l) * (3 * Real.exp (-(2 * l))) = 3 := by
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

variable [Fact BubbleTwistProperties]

lemma scaledBubbleTwist_eq_self_of_le_norm {l a : ℝ} {ζ : ℂ} (h : 3 * Real.exp (-(2 * l)) ≤ ‖ζ‖) : scaledBubbleTwist t.radialTwist l a ζ = ζ := by
  apply scaledBubbleTwist_eq_self_of_bubbleTwist_eq
  apply (((Fact.out : BubbleTwistProperties) t).2.2 a _).2.2.1
  rw [norm_exp_two_mul_mul, ← exp_two_mul_mul_three_mul_exp_neg l]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

lemma norm_scaledBubbleTwist_lt_of_norm_lt {l a : ℝ} {ζ : ℂ} (h : ‖ζ‖ < 3 * Real.exp (-(2 * l))) :
    ‖scaledBubbleTwist t.radialTwist l a ζ‖ < 3 * Real.exp (-(2 * l)) := by
  have hη : ‖((Real.exp (2 * l) : ℝ) : ℂ) * ζ‖ < 3 := by
    rw [norm_exp_two_mul_mul, ← exp_two_mul_mul_three_mul_exp_neg l]; exact mul_lt_mul_of_pos_left h (Real.exp_pos _)
  have := (((Fact.out : BubbleTwistProperties) t).2.2 a _).2.2.2.1 hη
  rw [scaledBubbleTwist_eq, norm_mul, norm_ofReal_exp, mul_comm 3]
  exact mul_lt_mul_of_pos_left this (Real.exp_pos _)

lemma norm_scaledBubbleTwist_le_max {l a : ℝ} (ζ : ℂ) : ‖scaledBubbleTwist t.radialTwist l a ζ‖ ≤ max ‖ζ‖ (3 * Real.exp (-(2 * l))) := by
  rcases le_or_gt (3 * Real.exp (-(2 * l))) ‖ζ‖ with h | h
  · rw [scaledBubbleTwist_eq_self_of_le_norm t h]; exact le_max_left _ _
  · exact (norm_scaledBubbleTwist_lt_of_norm_lt t h).le.trans (le_max_right _ _)

lemma scaledBubbleTwist_eq_self_of_one_div_twenty_le_norm {l a : ℝ} (hl : 10 < l) {ζ : ℂ} (h : 1 / 20 ≤ ‖ζ‖) : scaledBubbleTwist t.radialTwist l a ζ = ζ :=
  scaledBubbleTwist_eq_self_of_le_norm t (by have := exp_neg_two_mul_le_of_ten_lt hl; linarith)

lemma scaledBubbleTwist_eq_self_of_abs_logNorm_le_one {l a : ℝ} {ζ : ℂ} (h : |logNorm (twistCoordinate (Real.exp (2 * l) * ζ))| ≤ 1) : scaledBubbleTwist t.radialTwist l a ζ = ζ :=
  scaledBubbleTwist_eq_self_of_bubbleTwist_eq t ((((Fact.out : BubbleTwistProperties) t).2.2 a _).2.1 h)

lemma scaledBubbleTwist_zero (l : ℝ) (ζ : ℂ) : scaledBubbleTwist t.radialTwist l 0 ζ = ζ :=
  scaledBubbleTwist_eq_self_of_bubbleTwist_eq t ((((Fact.out : BubbleTwistProperties) t).2.2 0 _).1)

def largeModulusDomain : Set (ℝ × ℝ) := {p | 10 < p.1}
lemma isOpen_largeModulusDomain : IsOpen largeModulusDomain := isOpen_lt continuous_const continuous_fst

lemma isSmoothDiffeomorphFamily_scaledBubbleTwist : IsSmoothDiffeomorphFamily largeModulusDomain (fun p : ℝ × ℝ => scaledBubbleTwist t.radialTwist p.1 p.2) (fun p => scaledBubbleTwist t.radialTwist p.1 (-p.2)) := by
  have h := ((Fact.out : BubbleTwistProperties) t).2.1
  exact ⟨h.contDiffOn_map.mono (prod_mono (subset_univ _) subset_rfl), h.contDiffOn_inv.mono (prod_mono (subset_univ _) subset_rfl),
    fun p _ => h.left_inv p trivial, fun p _ => h.right_inv p trivial⟩

theorem latticeTransplant_scaledBubbleTwist_spec [Fact LatticeTransplantSmoothFamily] :
    IsSmoothDiffeomorphFamily largeModulusDomain (fun p : ℝ × ℝ => latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 p.2)) (fun p => latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 (-p.2))) ∧
    ∀ p ∈ largeModulusDomain, ∀ z,
      (∀ j k, latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 p.2) (z + rectangularLatticePoint p.1 j k) = latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 p.2) z + rectangularLatticePoint p.1 j k) ∧
      (∀ j k, ‖z - rectangularLatticePoint p.1 j k‖ < 1 → latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 p.2) z =
          rectangularLatticePoint p.1 j k + twoArtanhHalf (scaledBubbleTwist t.radialTwist p.1 p.2 (localCoordAtOne (exp (z - rectangularLatticePoint p.1 j k)))) ∧
        ‖latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 p.2) z - rectangularLatticePoint p.1 j k‖ < 1) ∧
      (1 / 10 ≤ ‖latticeReduce p.1 z‖ → latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 p.2) z = z) ∧
      (‖latticeReduce p.1 z‖ < 1 / 10 → ‖latticeReduce p.1 (latticeTransplant p.1 (scaledBubbleTwist t.radialTwist p.1 p.2) z)‖ < 1 / 10) :=
  by
  exact (Fact.out (p := LatticeTransplantSmoothFamily)) (largeModulusDomain : Set (ℝ × ℝ)) (fun p => p.1) _ _ isOpen_largeModulusDomain contDiff_fst.contDiffOn
    (fun p hp => by have : (10:ℝ) < p.1 := hp; linarith) (isSmoothDiffeomorphFamily_scaledBubbleTwist t) (fun p hp ζ hζ => scaledBubbleTwist_eq_self_of_one_div_twenty_le_norm t hp hζ)

end
end MonopoleEquations.LatticeTransplantCoordinates
