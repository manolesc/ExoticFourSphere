import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace SectorGluingInvariance
open MonopoleEquations.BubbleGluing

theorem logNorm_inv (z : ℂ) : logNorm z⁻¹ = -logNorm z := by simp only [logNorm, norm_inv, Real.log_inv]
theorem logNorm_neg (z : ℂ) : logNorm (-z) = logNorm z := by simp only [logNorm, norm_neg]
theorem logNorm_conj (z : ℂ) : logNorm (conj z) = logNorm z := by simp only [logNorm, Complex.norm_conj]

theorem transitionAtZero_one_sub (x : ℂ) : transitionAtZero (1 - x) = -localCoordAtOne x := by
  simp only [transitionAtZero, localCoordAtOne]; rw [show (2 : ℂ) - (1 - x) = x + 1 by ring, ← neg_div]; congr 1; ring
theorem localCoordAtOne_one_sub (x : ℂ) : localCoordAtOne (1 - x) = -transitionAtZero x := by
  simp only [transitionAtZero, localCoordAtOne]; rw [show (1 - x + 1 : ℂ) = 2 - x by ring, ← neg_div]; congr 1; ring
theorem transitionAtZero_one_sub_inv {f : ℂ} (hf : f ≠ 0) : transitionAtZero (1 - f⁻¹) = localCoordAtOne f := by
  have e : (2 : ℂ) - (1 - f⁻¹) = (f + 1) / f := by field_simp; ring
  have e2 : (1 : ℂ) - f⁻¹ = (f - 1) / f := by field_simp
  simp only [transitionAtZero, localCoordAtOne]; rw [e, e2, ← mul_div_assoc, div_div_div_cancel_right₀ hf]
theorem localCoordAtOne_one_sub_inv {f : ℂ} (hf : f ≠ 0) : localCoordAtOne (1 - f⁻¹) = -transitionAtInfinity f := by
  have e : (1 : ℂ) - f⁻¹ + 1 = (2 * f - 1) / f := by field_simp; ring
  have e2 : (1 : ℂ) - f⁻¹ - 1 = (-1) / f := by field_simp; ring
  simp only [transitionAtInfinity, localCoordAtOne]; rw [e, e2, ← mul_div_assoc, div_div_div_cancel_right₀ hf, ← neg_div]; congr 1; ring
theorem localCoordAtOne_conj (f : ℂ) : localCoordAtOne (conj f) = conj (localCoordAtOne f) := by simp [localCoordAtOne, map_div₀, map_ofNat]
theorem transitionAtZero_conj (f : ℂ) : transitionAtZero (conj f) = conj (transitionAtZero f) := by simp [transitionAtZero, map_div₀, map_ofNat]
theorem localCoordAtOne_ne_zero {w : ℂ} (h1 : w ≠ 1) (h2 : ‖w - 1‖ < 1) : localCoordAtOne w ≠ 0 := by
  have a : w - 1 ≠ 0 := sub_ne_zero.mpr h1
  have b : w + 1 ≠ 0 := by
    intro h; have : w = -1 := by linear_combination h
    subst this; norm_num at h2
  simp only [localCoordAtOne]; exact div_ne_zero (mul_ne_zero two_ne_zero a) b

variable (g : GluingData)
theorem expNegDepth_ne_zero : (g.expNegDepth : ℂ) ≠ 0 := by simp only [GluingData.expNegDepth]; exact_mod_cast (Real.exp_pos _).ne'
theorem expNegTwoThirdsDepth_ne_zero : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := by simp only [GluingData.expNegTwoThirdsDepth]; exact_mod_cast (Real.exp_pos _).ne'

theorem chart_sectors_zero (p : ComplexTwoSpace) : (g.sectors 0).chart p = (p.1 / g.expNegTwoThirdsDepth, localCoordAtOne p.2 / g.expNegTwoThirdsDepth) := rfl
theorem chart_sectors_one (p : ComplexTwoSpace) : (g.sectors 1).chart p = (-g.expNegDepth / (g.expNegTwoThirdsDepth * p.1), g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * p.1 ^ 2 * transitionAtZero p.2)) := rfl
theorem chart_sectors_two (p : ComplexTwoSpace) : (g.sectors 2).chart p = (-g.expNegDepth / (g.expNegTwoThirdsDepth * conj p.1), -conj (transitionAtZero p.2) / g.expNegTwoThirdsDepth) := rfl
theorem chart_sectors_three (p : ComplexTwoSpace) : (g.sectors 3).chart p = (p.1 / g.expNegTwoThirdsDepth, localCoordAtOne p.2 / g.expNegTwoThirdsDepth) := rfl
theorem chart_sectors_four (p : ComplexTwoSpace) : (g.sectors 4).chart p =
    (-g.expNegDepth / (g.expNegTwoThirdsDepth * conj p.1), -g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * conj p.1 ^ 2 * conj (transitionAtZero p.2))) := rfl
theorem chart_sectors_five (p : ComplexTwoSpace) : (g.sectors 5).chart p = (-g.expNegDepth / (g.expNegTwoThirdsDepth * p.1), -transitionAtInfinity p.2 / g.expNegTwoThirdsDepth) := rfl

end SectorGluingInvariance
end MonopoleEquations

namespace MonopoleEquations
namespace SectorGluingInvariance
open MonopoleEquations.BubbleGluing
variable (g : GluingData)

theorem chart_sectors_one_normalizedVerticalGluingMap {X P : ComplexTwoSpace} (hX1 : X.1 ≠ 0) (hX2 : X.2 ≠ 0) (hXX : localCoordAtOne X.2 ≠ 0) (h1 : X.1 = P.1)
    (h2 : localCoordAtOne X.2 * localCoordAtOne P.2 = X.1 ^ 2) : (g.sectors 1).chart (g.normalizedVerticalGluingMap X) = (g.sectors 0).chart P := by
  have hq := expNegDepth_ne_zero g; have hQ := expNegTwoThirdsDepth_ne_zero g
  rw [chart_sectors_one, chart_sectors_zero]; simp only [GluingData.normalizedVerticalGluingMap]; rw [transitionAtZero_one_sub_inv hX2, ← h1]
  ext
  · field_simp
  · field_simp
    rw [← h2]

theorem chart_sectors_two_normalizedVerticalFoldingMap {P : ComplexTwoSpace} (hP1 : P.1 ≠ 0) : (g.sectors 2).chart (g.normalizedVerticalFoldingMap P) = (g.sectors 0).chart P := by
  have hq := expNegDepth_ne_zero g; have hQ := expNegTwoThirdsDepth_ne_zero g
  have hc : conj P.1 ≠ 0 := (map_ne_zero _).mpr hP1
  rw [chart_sectors_two, chart_sectors_zero]; simp only [GluingData.normalizedVerticalFoldingMap]
  rw [transitionAtZero_one_sub, localCoordAtOne_conj]
  ext
  · simp only [map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_conj]; field_simp
  · simp only [map_neg, Complex.conj_conj, neg_neg]

theorem chart_sectors_zero_normalizedVerticalFoldingMap (P : ComplexTwoSpace) : (g.sectors 0).chart (g.normalizedVerticalFoldingMap P) = (g.sectors 2).chart P := by
  rw [chart_sectors_two, chart_sectors_zero]; simp only [GluingData.normalizedVerticalFoldingMap]
  rw [localCoordAtOne_one_sub, transitionAtZero_conj]
  ext
  · simp only; ring
  · simp only [neg_div]

theorem chart_sectors_two_eq_one_of_normalizedHorizontalGluingMap {Y P R : ComplexTwoSpace} (hY1 : Y.1 ≠ 0) (hY2 : Y.2 ≠ 0)
    (hP1 : P.1 = -(g.normalizedHorizontalGluingMap Y).2⁻¹) (hPsnd : transitionAtZero P.2 = -((g.normalizedHorizontalGluingMap Y).1 * (g.normalizedHorizontalGluingMap Y).2))
    (hR1 : R.1 = -Y.2⁻¹) (hR2 : transitionAtZero R.2 = -(Y.1 * Y.2)) : (g.sectors 2).chart R = (g.sectors 1).chart P := by
  have hq := expNegDepth_ne_zero g; have hQ := expNegTwoThirdsDepth_ne_zero g
  have c1 : conj Y.1 ≠ 0 := (map_ne_zero _).mpr hY1
  have c2 : conj Y.2 ≠ 0 := (map_ne_zero _).mpr hY2
  rw [chart_sectors_two, chart_sectors_one, hP1, hPsnd, hR1, hR2]; simp only [GluingData.normalizedHorizontalGluingMap]
  ext
  · simp only [map_neg, map_inv₀]; (try field_simp)
  · simp only [map_neg, map_mul, neg_neg]; (try field_simp)

theorem chart_sectors_three_normalizedVerticalGluingMap {Y : ComplexTwoSpace} (hY2 : Y.2 ≠ 0) : (g.sectors 3).chart (g.normalizedVerticalGluingMap Y) = (g.sectors 5).chart Y := by
  rw [chart_sectors_three, chart_sectors_five]; simp only [GluingData.normalizedVerticalGluingMap]; rw [localCoordAtOne_one_sub_inv hY2]
  ext
  · simp only; rw [div_div, mul_comm]
  · rfl

theorem sectors_four_chart_foldingMap_eq_sectors_three_chart {P X : ComplexTwoSpace} (hX1 : X.1 ≠ 0) (hXX : localCoordAtOne X.2 ≠ 0) (h1 : P.1 = X.1)
    (h2 : localCoordAtOne P.2 * localCoordAtOne X.2 = P.1 ^ 2) : (g.sectors 4).chart (g.normalizedVerticalFoldingMap X) = (g.sectors 3).chart P := by
  have hq := expNegDepth_ne_zero g; have hQ := expNegTwoThirdsDepth_ne_zero g
  rw [chart_sectors_four, chart_sectors_three]; simp only [GluingData.normalizedVerticalFoldingMap]
  rw [transitionAtZero_one_sub, localCoordAtOne_conj]
  simp only [map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_conj]
  rw [h1]
  ext
  · field_simp
  · field_simp; rw [← h1, ← h2]; ring

theorem sectors_three_chart_eq_sectors_four_chart_of_foldingMap {R X : ComplexTwoSpace} (hX1 : X.1 ≠ 0) (hXX : localCoordAtOne (g.normalizedVerticalFoldingMap X).2 ≠ 0) (h1 : R.1 = (g.normalizedVerticalFoldingMap X).1)
    (h2 : localCoordAtOne R.2 * localCoordAtOne (g.normalizedVerticalFoldingMap X).2 = R.1 ^ 2) : (g.sectors 3).chart R = (g.sectors 4).chart X := by
  have hq := expNegDepth_ne_zero g; have hQ := expNegTwoThirdsDepth_ne_zero g
  have c1 : conj X.1 ≠ 0 := (map_ne_zero _).mpr hX1
  simp only [GluingData.normalizedVerticalFoldingMap] at hXX h1 h2
  rw [localCoordAtOne_one_sub, transitionAtZero_conj] at hXX h2
  have hv : conj (transitionAtZero X.2) ≠ 0 := by simpa using hXX
  rw [chart_sectors_three, chart_sectors_four, h1]
  have e : localCoordAtOne R.2 = R.1 ^ 2 / (-conj (transitionAtZero X.2)) := by rw [← h2]; field_simp
  rw [e, h1]
  ext
  · simp only; ring
  · simp only; field_simp

theorem sectors_five_chart_eq_sectors_four_chart_of_inv_conj {X P R : ComplexTwoSpace} (hX1 : X.1 ≠ 0) (hX2 : X.2 ≠ 0)
    (hP1 : P.1 = -X.2⁻¹) (hPsnd : transitionAtZero P.2 = -(X.1 * X.2))
    (hR1 : (-g.expNegDepth ^ 2 * conj X.2 / conj X.1 : ℂ) = transitionAtInfinity R.2) (hR2 : -(conj X.2)⁻¹ = R.1) :
    (g.sectors 5).chart R = (g.sectors 4).chart P := by
  have hq := expNegDepth_ne_zero g; have hQ := expNegTwoThirdsDepth_ne_zero g
  have c1 : conj X.1 ≠ 0 := (map_ne_zero _).mpr hX1
  have c2 : conj X.2 ≠ 0 := (map_ne_zero _).mpr hX2
  rw [chart_sectors_five, chart_sectors_four, hP1, hPsnd, ← hR1, ← hR2]
  ext
  · simp only [map_neg, map_inv₀]; (try field_simp)
  · simp only [map_neg, map_mul, map_inv₀]; (try field_simp)

end SectorGluingInvariance
end MonopoleEquations
