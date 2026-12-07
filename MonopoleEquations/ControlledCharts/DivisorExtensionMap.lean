import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DivisorExtensionMap
open MonopoleEquations MonopoleEquations.BubbleGluing

def potentialDenominator (u : ComplexTwoSpace) : ℂ := 4 * u.1 * (u.2 - 1) * (u.1 * u.2 - 1) * ((1 + u.1) * u.2 - 1)

def verticalDenominator (q : ComplexTwoSpace) : ℂ := 4 * (q.1 - q.2 + 1) * (q.1 * q.2 - q.2 + 1)
def verticalNumerator (q : ComplexTwoSpace) : Fin 5 → ℂ :=
  ![-(q.2 - 1) * (2 * q.1 - q.2 + 1) * (2 * q.1 * q.2 - q.2 + 1), -(√7 : ℝ) * q.1 * (q.2 - 1) ^ 3,
    2 * (q.2 - 1) ^ 2 * (q.1 * q.2 + q.1 - q.2 + 1), -(√7 : ℝ) * (q.2 - 1) ^ 3,
    -(q.2 - 1) * (q.2 + 1) * (q.1 * q.2 + q.1 - 2 * q.2 + 2)]
def verticalScalar (q : ComplexTwoSpace) : ℂ := -(q.1 * q.2 ^ 2 * (q.2 - 1)) * (verticalDenominator q)⁻¹
def horizontalDenominator (q : ComplexTwoSpace) : ℂ := 4 * (q.1 + 1) * (q.1 * q.2 - 1) * (q.1 * q.2 + q.2 - 1)
def horizontalNumerator (q : ComplexTwoSpace) : Fin 5 → ℂ :=
  ![(q.2 - 1) * (2 * q.1 * q.2 - 1) * (2 * q.1 * q.2 + 2 * q.2 - 1), (√7 : ℝ) * q.2 * (q.2 - 1),
    2 * (q.2 - 1) * (2 * q.1 * q.2 + q.2 - 1), (√7 : ℝ) * (q.2 - 1),
    (2 * q.1 + 1) * (q.2 - 1) * (2 * q.1 * q.2 + q.2 - 2)]
def horizontalScalar (q : ComplexTwoSpace) : ℂ := (q.2 - 1) * (q.1 * q.2 - 1) ^ 2 * (q.2 * horizontalDenominator q)⁻¹

def extensionNumerator (D : TubeFace) (q : ComplexTwoSpace) : Fin 5 → ℂ := if isVertical D then verticalNumerator q else horizontalNumerator q
def extensionDenominator (D : TubeFace) (q : ComplexTwoSpace) : ℂ := if isVertical D then verticalDenominator q else horizontalDenominator q
def extensionScalar (D : TubeFace) (q : ComplexTwoSpace) : ℂ := if isVertical D then verticalScalar q else horizontalScalar q
def extensionMap (D : TubeFace) (q : ComplexTwoSpace) (i : Fin 5) : ℂ := extensionNumerator D q i * (extensionDenominator D q)⁻¹
def logSumSqExtension (D : TubeFace) (q : ComplexTwoSpace) : ℝ := Real.log (∑ i, ‖extensionMap D q i‖ ^ 2)
def tubeChartDerivDet (D : TubeFace) (q : ComplexTwoSpace) : ℂ := if isVertical D then (q.1 * q.2 ^ 2)⁻¹ else -q.2 * ((1 - q.1 * q.2) ^ 2)⁻¹

def IsOffDivisor (D : TubeFace) (q : ComplexTwoSpace) : Prop := q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ extensionDenominator D q ≠ 0 ∧ (isVertical D = false → 1 - q.1 * q.2 ≠ 0)

lemma isVertical_eq_true_or_eq_false (D : TubeFace) : isVertical D = true ∨ isVertical D = false := by cases h : isVertical D <;> simp

lemma ne_zero_of_verticalDenominator_ne_zero {q : ComplexTwoSpace} (h : verticalDenominator q ≠ 0) : q.1 - q.2 + 1 ≠ 0 ∧ q.1 * q.2 - q.2 + 1 ≠ 0 := by
  unfold verticalDenominator at h
  refine ⟨fun h' => h ?_, fun h' => h ?_⟩ <;> rw [h'] <;> ring

lemma ne_zero_of_horizontalDenominator_ne_zero {q : ComplexTwoSpace} (h : horizontalDenominator q ≠ 0) : q.1 + 1 ≠ 0 ∧ q.1 * q.2 - 1 ≠ 0 ∧ q.1 * q.2 + q.2 - 1 ≠ 0 := by
  unfold horizontalDenominator at h
  refine ⟨fun h' => h ?_, fun h' => h ?_, fun h' => h ?_⟩ <;> rw [h'] <;> ring

lemma rawFaceChart_of_isVertical (D : TubeFace) (hD : isVertical D = true) (q : ComplexTwoSpace) : rawFaceChart D q = (q.1, (q.2 - 1) / (q.1 * q.2)) := by
  simp [rawFaceChart, hD]

lemma rawFaceChart_of_not_isVertical (D : TubeFace) (hD : isVertical D = false) (q : ComplexTwoSpace) : rawFaceChart D q = (q.2, (1 - q.1 * q.2)⁻¹) := by
  simp [rawFaceChart, hD]

lemma extensionMap_eq_logTwoFormCoefficients_mul (D : TubeFace) (q : ComplexTwoSpace) (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) (i : Fin 5) :
    extensionMap D q i = logTwoFormCoefficients (rawFaceChart D q) i * extensionScalar D q := by
  obtain ⟨h0, h1, hd, hH⟩ := hg
  have h1' : q.2 - 1 ≠ 0 := sub_ne_zero.2 h1
  rcases isVertical_eq_true_or_eq_false D with hD | hD
  · rw [rawFaceChart_of_isVertical D hD]
    simp only [extensionDenominator, extensionScalar, extensionNumerator, hD, if_true] at hd ⊢
    obtain ⟨e1, e2⟩ := ne_zero_of_verticalDenominator_ne_zero hd
    unfold extensionMap extensionNumerator extensionDenominator
    simp only [hD, if_true]
    fin_cases i <;> simp [logTwoFormCoefficients, verticalNumerator, verticalScalar] <;> field_simp <;> try ring
  · rw [rawFaceChart_of_not_isVertical D hD]
    have hw := hH hD
    have hw1 : q.1 * q.2 ≠ 1 := fun h => hw (by rw [h]; ring)
    have hw2 : (1 : ℂ) ≠ q.1 * q.2 := fun h => hw (by rw [← h]; ring)
    simp only [extensionDenominator, extensionScalar, extensionNumerator, hD, Bool.false_eq_true, if_false] at hd ⊢
    obtain ⟨e1, e2, e3⟩ := ne_zero_of_horizontalDenominator_ne_zero hd
    unfold extensionMap extensionNumerator extensionDenominator
    simp only [hD, Bool.false_eq_true, if_false]
    have hs : (1 - q.1 * q.2)⁻¹ * (1 - q.1 * q.2) = 1 := inv_mul_cancel₀ hw
    set s := (1 - q.1 * q.2)⁻¹ with hsdef
    clear_value s
    have key : horizontalNumerator q i * q.2 = logTwoFormCoefficients (q.2, s) i * ((q.2 - 1) * (q.1 * q.2 - 1) ^ 2) := by
      fin_cases i <;> simp only [logTwoFormCoefficients, horizontalNumerator, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      · linear_combination (2*q.1*s*q.2^4 - q.1*s*q.2^3 - q.1*s*q.2^2 - 4*q.1*q.2^4 + 4*q.1*q.2^2 - 2*s*q.2^3 + s*q.2^2 + s*q.2 + 2*q.2^3 + q.2^2 - 3*q.2) * hs
      · linear_combination (q.1*((√7 : ℝ) : ℂ)*s*q.2^4 - q.1*((√7 : ℝ) : ℂ)*s*q.2^3 - ((√7 : ℝ) : ℂ)*s*q.2^3 + ((√7 : ℝ) : ℂ)*s*q.2^2 - ((√7 : ℝ) : ℂ)*q.2^3 + ((√7 : ℝ) : ℂ)*q.2^2) * hs
      · linear_combination (2*q.1*s*q.2^4 - 2*q.1*s*q.2^2 - 4*q.1*q.2^3 + 4*q.1*q.2^2 - 2*s*q.2^3 + 2*s*q.2 - 2*q.2^3 + 4*q.2^2 - 2*q.2) * hs
      · linear_combination (q.1*((√7 : ℝ) : ℂ)*s*q.2^3 - q.1*((√7 : ℝ) : ℂ)*s*q.2^2 - ((√7 : ℝ) : ℂ)*s*q.2^2 + ((√7 : ℝ) : ℂ)*s*q.2 - ((√7 : ℝ) : ℂ)*q.2^2 + ((√7 : ℝ) : ℂ)*q.2) * hs
      · linear_combination (q.1*s*q.2^4 + q.1*s*q.2^3 - 2*q.1*s*q.2^2 - 4*q.1*q.2^3 + 4*q.1*q.2 - s*q.2^3 - s*q.2^2 + 2*s*q.2 - q.2^3 + 3*q.2^2 + 2*q.2 - 4) * hs
    unfold horizontalScalar
    rw [show logTwoFormCoefficients (q.2, s) i * ((q.2 - 1) * (q.1 * q.2 - 1) ^ 2 * (q.2 * horizontalDenominator q)⁻¹) =
      (logTwoFormCoefficients (q.2, s) i * ((q.2 - 1) * (q.1 * q.2 - 1) ^ 2)) * (q.2 * horizontalDenominator q)⁻¹ by ring, ← key]
    field_simp

lemma extensionScalar_eq_and_potentialDenominator_ne_zero (D : TubeFace) (q : ComplexTwoSpace) (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) :
    extensionScalar D q = tubeChartDerivDet D q * (q.1 * (q.2 * (q.2 - 1))) / potentialDenominator (rawFaceChart D q) ∧ potentialDenominator (rawFaceChart D q) ≠ 0 := by
  obtain ⟨h0, h1, hd, hH⟩ := hg
  have h1' : q.2 - 1 ≠ 0 := sub_ne_zero.2 h1
  rcases isVertical_eq_true_or_eq_false D with hD | hD
  · rw [rawFaceChart_of_isVertical D hD]
    simp only [extensionDenominator, extensionScalar, tubeChartDerivDet, hD, if_true] at hd ⊢
    obtain ⟨e1, e2⟩ := ne_zero_of_verticalDenominator_ne_zero hd
    have hden : potentialDenominator (q.1, (q.2 - 1) / (q.1 * q.2)) = -verticalDenominator q / (q.1 * q.2 ^ 3) := by
      simp only [potentialDenominator, verticalDenominator]; field_simp; try ring
    have hden' : potentialDenominator (q.1, (q.2 - 1) / (q.1 * q.2)) ≠ 0 := by
      rw [hden]; exact div_ne_zero (neg_ne_zero.2 hd) (by simp [ha, h0])
    refine ⟨?_, hden'⟩
    rw [hden]; unfold verticalScalar; field_simp; try ring
  · rw [rawFaceChart_of_not_isVertical D hD]
    have hw := hH hD
    have hw1 : q.1 * q.2 ≠ 1 := fun h => hw (by rw [h]; ring)
    have hw2 : (1 : ℂ) ≠ q.1 * q.2 := fun h => hw (by rw [← h]; ring)
    simp only [extensionDenominator, extensionScalar, tubeChartDerivDet, hD, Bool.false_eq_true, if_false] at hd ⊢
    obtain ⟨e1, e2, e3⟩ := ne_zero_of_horizontalDenominator_ne_zero hd
    have hden : potentialDenominator (q.2, (1 - q.1 * q.2)⁻¹) = -(q.2 ^ 3 * q.1 * horizontalDenominator q) / (1 - q.1 * q.2) ^ 4 := by
      have hs : (1 - q.1 * q.2)⁻¹ * (1 - q.1 * q.2) = 1 := inv_mul_cancel₀ hw
      set s := (1 - q.1 * q.2)⁻¹ with hsdef
      clear_value s
      have k : potentialDenominator (q.2, s) * (1 - q.1 * q.2) ^ 4 = -(q.2 ^ 3 * q.1 * horizontalDenominator q) := by
        simp only [potentialDenominator, horizontalDenominator]
        linear_combination (-4*q.1^3*s^2*q.2^6 - 4*q.1^3*s^2*q.2^5 + 4*q.1^3*s*q.2^6 + 12*q.1^3*s*q.2^5 + 4*q.1^3*s*q.2^4 - 8*q.1^3*q.2^5 - 8*q.1^3*q.2^4 + 12*q.1^2*s^2*q.2^5 + 12*q.1^2*s^2*q.2^4 - 8*q.1^2*s*q.2^5 - 32*q.1^2*s*q.2^4 - 12*q.1^2*s*q.2^3 - 4*q.1^2*q.2^5 + 12*q.1^2*q.2^4 + 20*q.1^2*q.2^3 - 12*q.1*s^2*q.2^4 - 12*q.1*s^2*q.2^3 + 4*q.1*s*q.2^4 + 28*q.1*s*q.2^3 + 12*q.1*s*q.2^2 + 4*q.1*q.2^4 - 4*q.1*q.2^3 - 16*q.1*q.2^2 + 4*s^2*q.2^3 + 4*s^2*q.2^2 - 8*s*q.2^2 - 4*s*q.2 + 4*q.2) * hs
      rw [← k]; field_simp
    have hden' : potentialDenominator (q.2, (1 - q.1 * q.2)⁻¹) ≠ 0 := by
      rw [hden]; exact div_ne_zero (by simp [hd, ha, h0]) (by simp [hw])
    refine ⟨?_, hden'⟩
    rw [hden]; unfold horizontalScalar; field_simp; try ring

def extensionOnDivisor (D : TubeFace) (b : ℂ) : Fin 5 → ℂ := if isVertical D then
  ![-(b - 1) / 4, 0, -(b - 1) / 2, -(√7 : ℝ) * (b - 1) / 4, (b + 1) / 2] else
  ![(2 * b - 1) / 4, -(√7 : ℝ) * b / 4, -(b - 1) / 2, -(√7 : ℝ) / 4, -(b - 2) / 4]

lemma extensionDenominator_zero_left_ne_zero (D : TubeFace) (b : ℂ) (hb : b ≠ 1) : extensionDenominator D (0, b) ≠ 0 := by
  have hb' : b - 1 ≠ 0 := sub_ne_zero.2 hb
  unfold extensionDenominator verticalDenominator horizontalDenominator; split_ifs
  · simp only [zero_mul, zero_sub]
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
    · intro h; apply hb'; linear_combination -h
    · intro h; apply hb'; linear_combination -h
  · simp only [zero_mul, zero_sub, zero_add]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) ?_
    intro h; apply hb'; linear_combination h

lemma extensionMap_zero_left_eq_extensionOnDivisor (D : TubeFace) (b : ℂ) (hb : b ≠ 1) (i : Fin 5) : extensionMap D (0, b) i = extensionOnDivisor D b i := by
  have hb' : b - 1 ≠ 0 := sub_ne_zero.2 hb
  have hb'' : 1 - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  unfold extensionMap
  rw [mul_inv_eq_iff_eq_mul₀ (extensionDenominator_zero_left_ne_zero D b hb)]
  unfold extensionNumerator extensionDenominator extensionOnDivisor verticalNumerator horizontalNumerator verticalDenominator horizontalDenominator
  rcases isVertical_eq_true_or_eq_false D with hD | hD <;> simp only [hD, if_true, Bool.false_eq_true, if_false] <;>
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] <;> ring

lemma sum_norm_sq_extensionOnDivisor (D : TubeFace) (b : ℂ) : ∑ i, ‖extensionOnDivisor D b i‖ ^ 2 = (1 + ‖b‖ ^ 2 + ‖b - 1‖ ^ 2) / 2 := by
  have h7 : √7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold extensionOnDivisor
  rcases isVertical_eq_true_or_eq_false D with hD | hD <;> simp only [hD, if_true, Bool.false_eq_true, if_false] <;>
    simp [Fin.sum_univ_five, Complex.sq_norm, Complex.normSq_apply] <;> ring_nf <;> rw [h7] <;> ring

lemma extensionMap_one_eq_mul_extensionMap_three (D : TubeFace) (q : ComplexTwoSpace) : extensionMap D q 1 = (if isVertical D then q.1 else q.2) * extensionMap D q 3 := by
  unfold extensionMap extensionNumerator; rcases isVertical_eq_true_or_eq_false D with hD | hD <;> simp [hD, verticalNumerator, horizontalNumerator] <;> ring

lemma extensionMap_two_eq_mul_three_of_not_isVertical (D : TubeFace) (hD : isVertical D = false) (q : ComplexTwoSpace) :
    extensionMap D q 2 = (2 / (√7 : ℝ) * (2 * q.1 * q.2 + q.2 - 1)) * extensionMap D q 3 := by
  have h7 : ((√7 : ℝ) : ℂ) ≠ 0 := by simp
  unfold extensionMap extensionNumerator; simp [hD, horizontalNumerator]; field_simp; try ring

end MonopoleEquations.DivisorExtensionMap
