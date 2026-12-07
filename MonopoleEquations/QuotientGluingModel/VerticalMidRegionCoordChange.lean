import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalMidRegion

theorem deckInvolution_coordChange (x y : ℂ) (hd : y - 1 - x ≠ 0) : deckInvolution (coordChange (x, y)) = coordChange (x, -y) := by
  simp only [deckInvolution, coordChange]
  refine Prod.ext rfl ?_
  simp only
  have key : (1 + x) * (-2 / (y - 1 - x)) - 1 = (-y - 1 - x) / (y - 1 - x) := by
    field_simp; ring
  rw [key]
  by_cases he : -y - 1 - x = 0
  · rw [he]; simp
  · field_simp

theorem negationSymmetry_coordChange (x y : ℂ) (hd : y - 1 - x ≠ 0) : negationSymmetry (coordChange (x, y)) = coordChange (-x, y) := by
  simp only [negationSymmetry, coordChange]
  refine Prod.ext rfl ?_
  simp only
  have key : 1 - x * (-2 / (y - 1 - x)) = (y - 1 - -x) / (y - 1 - x) := by
    field_simp; ring
  rw [key]
  by_cases he : y - 1 - -x = 0
  · rw [he]; simp
  · field_simp

theorem inversionSymmetry_coordChange (x y : ℂ) (hx : x ≠ 0) (hd : y - 1 - x ≠ 0) : inversionSymmetry (coordChange (x, y)) = coordChange (x⁻¹, y / x) := by
  simp only [inversionSymmetry, coordChange]
  refine Prod.ext rfl ?_
  simp only
  have key : y / x - 1 - x⁻¹ = (y - 1 - x) / x := by field_simp; ring
  rw [key]
  field_simp

theorem negInversionSymmetry_coordChange (x y : ℂ) (hx : x ≠ 0) (hd : y - 1 - x ≠ 0) (hd2 : y + x - 1 ≠ 0) :
    negInversionSymmetry (coordChange (x, y)) = coordChange (-x⁻¹, y / x) := by
  have hx' : -x ≠ 0 := neg_ne_zero.2 hx
  have h1 : y - 1 - -x ≠ 0 := by intro h; apply hd2; linear_combination h
  have h2 : y / -x - 1 - (-x)⁻¹ ≠ 0 := by
    rw [show y / -x - 1 - (-x)⁻¹ = -(y + x - 1) / x by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.2 hd2) hx
  simp only [negInversionSymmetry]
  rw [negationSymmetry_coordChange x y hd, inversionSymmetry_coordChange (-x) y hx' h1, deckInvolution_coordChange _ _ h2]
  congr 1
  refine Prod.ext ?_ ?_
  · simp
  · simp only; rw [div_neg, neg_neg]

def oneAddDivOneSub (f : ℂ) : ℂ := (1 + f) / (1 - f)

theorem verticalTubeChart_eq_coordChange (k : Parameters) (ν f : ℂ) (hchi : k.cutoffNearOne f = 0) (hν : ν ≠ 0) (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    verticalTubeChart k (ν, f) = coordChange (ν, 1 + ν * oneAddDivOneSub f) := by
  have h1 : (1 : ℂ) - f ≠ 0 := sub_ne_zero.2 (Ne.symm hf1)
  simp only [verticalTubeChart, coordChange, oneAddDivOneSub, hchi]
  refine Prod.ext rfl ?_
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
  rw [show 1 + ν * ((1 + f) / (1 - f)) - 1 - ν = 2 * ν * f / (1 - f) by field_simp; ring]
  field_simp
  ring

theorem oneAddDivOneSub_sub_one (f : ℂ) (hf1 : f ≠ 1) : oneAddDivOneSub f - 1 = 2 * f / (1 - f) := by
  have h1 : (1 : ℂ) - f ≠ 0 := sub_ne_zero.2 (Ne.symm hf1)
  unfold oneAddDivOneSub; field_simp; ring

theorem oneAddDivOneSub_add_one (f : ℂ) (hf1 : f ≠ 1) : oneAddDivOneSub f + 1 = 2 / (1 - f) := by
  have h1 : (1 : ℂ) - f ≠ 0 := sub_ne_zero.2 (Ne.symm hf1)
  unfold oneAddDivOneSub; field_simp; ring

theorem tubeChart_vertical_eq_coordChange (k : Parameters) (ν f : ℂ) (hchi : k.cutoffNearOne f = 0) (hν : ν ≠ 0) (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    tubeChart k .vertical (ν, f) = coordChange (ν, 1 + ν * oneAddDivOneSub f) := verticalTubeChart_eq_coordChange k ν f hchi hν hf0 hf1

theorem one_add_mul_oneAddDivOneSub_sub_ne_zero (ν f : ℂ) (hν : ν ≠ 0) (hf0 : f ≠ 0) (hf1 : f ≠ 1) : 1 + ν * oneAddDivOneSub f - 1 - ν ≠ 0 := by
  rw [show 1 + ν * oneAddDivOneSub f - 1 - ν = ν * (oneAddDivOneSub f - 1) by ring, oneAddDivOneSub_sub_one f hf1]
  have h1 : (1 : ℂ) - f ≠ 0 := sub_ne_zero.2 (Ne.symm hf1)
  exact mul_ne_zero hν (div_ne_zero (mul_ne_zero two_ne_zero hf0) h1)

theorem tubeChart_verticalDeck_eq_coordChange (k : Parameters) (ν f : ℂ) (hchi : k.cutoffNearOne f = 0) (hν : ν ≠ 0) (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    tubeChart k .verticalDeck (ν, f) = coordChange (ν, -(1 + ν * oneAddDivOneSub f)) := by
  simp only [tubeChart, Function.comp]
  rw [verticalTubeChart_eq_coordChange k ν f hchi hν hf0 hf1, deckInvolution_coordChange _ _ (one_add_mul_oneAddDivOneSub_sub_ne_zero ν f hν hf0 hf1)]

theorem tubeChart_verticalInvDeck_eq_coordChange (k : Parameters) (ν f : ℂ) (hchi : k.cutoffNearOne f = 0) (hν : ν ≠ 0) (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    tubeChart k .verticalInvDeck (ν, f) = coordChange (-ν⁻¹, (1 + ν * oneAddDivOneSub f) / ν) := by
  simp only [tubeChart, Function.comp]
  have h1 : (1 : ℂ) - f ≠ 0 := sub_ne_zero.2 (Ne.symm hf1)
  have hd2 : 1 + ν * oneAddDivOneSub f + ν - 1 ≠ 0 := by
    rw [show 1 + ν * oneAddDivOneSub f + ν - 1 = ν * (oneAddDivOneSub f + 1) by ring, oneAddDivOneSub_add_one f hf1]
    exact mul_ne_zero hν (div_ne_zero two_ne_zero h1)
  rw [verticalTubeChart_eq_coordChange k ν f hchi hν hf0 hf1, negInversionSymmetry_coordChange _ _ hν (one_add_mul_oneAddDivOneSub_sub_ne_zero ν f hν hf0 hf1) hd2]

theorem tubeChart_verticalInv_eq_coordChange (k : Parameters) (ν f : ℂ) (hchi : k.cutoffNearOne f = 0) (hν : ν ≠ 0) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hc1 : -2 - ν * (oneAddDivOneSub f + 1) ≠ 0) (hc2 : -2 - ν * (oneAddDivOneSub f - 1) ≠ 0) :
    tubeChart k .verticalInv (ν, f) = coordChange (-ν⁻¹, -(1 + ν * oneAddDivOneSub f) / ν) := by
  simp only [tubeChart, Function.comp]
  have hd : -(1 + ν * oneAddDivOneSub f) - 1 - ν ≠ 0 := by
    rw [show -(1 + ν * oneAddDivOneSub f) - 1 - ν = -2 - ν * (oneAddDivOneSub f + 1) by ring]; exact hc1
  have hd2 : -(1 + ν * oneAddDivOneSub f) + ν - 1 ≠ 0 := by
    rw [show -(1 + ν * oneAddDivOneSub f) + ν - 1 = -2 - ν * (oneAddDivOneSub f - 1) by ring]; exact hc2
  rw [verticalTubeChart_eq_coordChange k ν f hchi hν hf0 hf1, deckInvolution_coordChange _ _ (one_add_mul_oneAddDivOneSub_sub_ne_zero ν f hν hf0 hf1), negInversionSymmetry_coordChange _ _ hν hd hd2]

end MonopoleEquations.VerticalMidRegion
