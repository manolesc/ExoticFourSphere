import MonopoleEquations.ControlledCharts.TriangularEndHypotheses
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorCellGluing

theorem tubeLogWeight_eq_of_depthThreshold_le_endDepth (c : ConstantChoice) (D : TubeFace) (j0 : Fin 3) (b : ℂ → ℂ) (hE : TriangularEndHypotheses c D j0 b) (hj0 : j0 ≠ 2)
    (p : ComplexTwoSpace) (hs : depthThreshold c.parameters ≤ endDepth D j0 p.2) (a : ℝ) (ha : 2 ≤ a) : tubeLogWeight a D p = -2 * logNorm p.1 := by
  rw [tubeLogWeight_of_isVertical _ _ hE.face_isVertical, smoothRamp_of_le (by linarith [hE.endDepth_le_two_of_ne_of_depthThreshold_le p.2 j0 2 hj0 hs])]; ring

theorem neighbourDepth_le_of_endDepth_le (c : ConstantChoice) (D : TubeFace) (j0 : Fin 3) (b : ℂ → ℂ) (hE : TriangularEndHypotheses c D j0 b) (p : ComplexTwoSpace) (L : ℝ)
    (hs : 2 ≤ depthThreshold c.parameters) (hs1 : depthThreshold c.parameters ≤ c.initialDepth) (h0 : c.initialDepth + 1 ≤ endDepth D j0 p.2) (h1 : endDepth D j0 p.2 ≤ L)
    (hL : 0 ≤ L) : ∀ j, c.neighbourDepth D j p.2 ≤ L := by
  intro j; unfold ConstantChoice.neighbourDepth
  by_cases hj : j = j0
  · subst hj; rw [smoothRamp_of_add_one_le h0]; exact h1
  · rw [smoothRamp_of_le (by linarith [hE.endDepth_le_two_of_ne_of_depthThreshold_le p.2 j0 j (Ne.symm hj) (by linarith)])]; exact hL

theorem sectorChart_compatible_at_end_zero_infty [Fact ProfileFunctionProperties] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (g : GluingData) (D : TubeFace) (j0 : Fin 3) (b : ℂ → ℂ)
    (α γ : ℂ) (hα : α ≠ 0) (hlα : logNorm α = -(g.depth / 3)) (hγ : γ ≠ 0) (hlγ : logNorm γ = 2 * g.depth / 3)
    (hE : TriangularEndHypotheses c D j0 b) (hj0 : j0 ≠ 2) (hc : AdmissibleDepthBound c g.depth) (p : ComplexTwoSpace)
    (hK : skewProdMap (fun ν => α * ν⁻¹) (fun _ => γ) b p ∈ g.endDomain) :
    AnalyticAt ℂ (skewProdMap (fun ν => α * ν⁻¹) (fun _ => γ) b) p ∧ complexDerivDet (skewProdMap (fun ν => α * ν⁻¹) (fun _ => γ) b) p ≠ 0 ∧
    c.tubeModelPotential (scaleParameter c g.depth) D p = cellPotential c g (skewProdMap (fun ν => α * ν⁻¹) (fun _ => γ) b p) +
      2 * logNorm (complexDerivDet (skewProdMap (fun ν => α * ν⁻¹) (fun _ => γ) b) p) ∧ IsDeepSectorPoint c g.depth D p := by
  obtain ⟨hBA, hs02, hs01, hs3, hLbig⟩ := hc
  have hL : 0 < g.depth := by linarith
  obtain ⟨k1, k2, h1, h2⟩ := ne_zero_and_abs_logNorm_lt_of_mem_endDomain g hK hL
  simp only [skewProdMap] at k1 k2 h1 h2
  have hν : p.1 ≠ 0 := fun h => k1 (by simp [h])
  have hb0 : b p.2 ≠ 0 := right_ne_zero_of_mul k2
  rw [logNorm_mul hα (inv_ne_zero hν), hlα, logNorm_inv] at h1
  rw [logNorm_mul hγ hb0, hlγ] at h2
  rw [abs_lt] at h1 h2
  obtain ⟨hba, hbd', hbn⟩ := hE.analyticAt_deriv_ne_zero _ hb0
  have hf : HasDerivAt (fun ν : ℂ => α * ν⁻¹) (α * -(p.1 ^ 2)⁻¹) p.1 := (hasDerivAt_inv hν).const_mul α
  have hJ : complexDerivDet (skewProdMap (fun ν => α * ν⁻¹) (fun _ => γ) b) p = α * -(p.1 ^ 2)⁻¹ * (γ * deriv b p.2) :=
    complexDerivDet_skewProdMap _ _ _ _ 0 (deriv b p.2) p hf (hasDerivAt_const _ _) hbd'
  have hA : AnalyticAt ℂ (skewProdMap (fun ν => α * ν⁻¹) (fun _ => γ) b) p :=
    analyticAt_skewProdMap (analyticAt_const.mul (analyticAt_inv hν)) analyticAt_const hba
  have hbd := hE.endDepth_eq_neg_logNorm p.2
  have hsb : depthThreshold c.parameters ≤ endDepth D j0 p.2 := by rw [hbd]; linarith
  have hr1 := tubeLogWeight_eq_of_depthThreshold_le_endDepth c D j0 b hE hj0 p hsb c.initialDepth (by linarith)
  have hr0 := tubeLogWeight_eq_of_depthThreshold_le_endDepth c D j0 b hE hj0 p hsb (depthThreshold c.parameters) hs02
  have hn1 : α * -(p.1 ^ 2)⁻¹ ≠ 0 := mul_ne_zero hα (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hν)))
  refine ⟨hA, by rw [hJ]; exact mul_ne_zero hn1 (mul_ne_zero hγ hbn), ?_, ⟨hν, by rw [hr0]; linarith,
    by rw [hr0, hr1], by rw [hr1]; linarith,
    neighbourDepth_le_of_endDepth_le c D j0 b hE p g.depth hs02 hs01 (by rw [hbd]; linarith) (by rw [hbd]; linarith) hL.le⟩⟩
  rw [tubeModelPotential_of_cornerInTriangle c g.depth D j0 p hE.cornerInTriangle_eq_true hBA hL hs3
      (fun j hj => by linarith [hE.endDepth_le_two_of_ne_of_depthThreshold_le p.2 j0 j (Ne.symm hj) hsb]) (by rw [hbd]; linarith)
      (by rw [hbd]; linarith) (by rw [hbd]; linarith) (by rw [hr1]; linarith) (by rw [hr1]; linarith),
    cellPotential_of_mem_endDomain c g _ hK hBA hL]
  simp only [skewProdMap]
  rw [logNorm_mul hα (inv_ne_zero hν), hlα, logNorm_inv, logNorm_mul hγ hb0, hlγ, hJ, logNorm_mul hn1 (mul_ne_zero hγ hbn),
    logNorm_mul hα (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hν))), logNorm_neg, logNorm_inv, logNorm_pow, hlα,
    logNorm_mul hγ hbn, hlγ, hE.endCoordinate_eq, logNorm_div hbn hb0, hr1, hbd]
  have e : symmetricToricPart c.lengthOffset g.depth (2 * g.depth / 3 - (2 * g.depth / 3 + logNorm (b p.2)))
      (2 * g.depth / 3 - 2 * (-(g.depth / 3) + -logNorm p.1) + (2 * g.depth / 3 + logNorm (b p.2)))
      (2 * g.depth / 3 + 2 * (-(g.depth / 3) + -logNorm p.1)) =
      symmetricToricPart c.lengthOffset g.depth (-2 * logNorm p.1) (-logNorm (b p.2)) (2 * g.depth - -2 * logNorm p.1 - -logNorm (b p.2)) := by
    symm; rw [(symmetricToricPart_cycle_and_swap _ _ _ _ _).1]; congr 1 <;> ring
  rw [e]; push_cast; ring

theorem sectorChart_compatible_through_corner [Fact ProfileFunctionProperties] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (g : GluingData) (D : TubeFace) (j0 : Fin 3) (b : ℂ → ℂ)
    (α β : ℂ) (hα : α ≠ 0) (hlα : logNorm α = -(g.depth / 3)) (hβ : β ≠ 0) (hlβ : logNorm β = -(4 * g.depth / 3))
    (hE : TriangularEndHypotheses c D j0 b) (hj0 : j0 ≠ 2) (hc : AdmissibleDepthBound c g.depth) (p : ComplexTwoSpace)
    (hK : skewProdMap (fun ν => α * ν⁻¹) (fun ν => β * (ν ^ 2)⁻¹) (fun w => (b w)⁻¹) p ∈ g.endDomain) :
    AnalyticAt ℂ (skewProdMap (fun ν => α * ν⁻¹) (fun ν => β * (ν ^ 2)⁻¹) (fun w => (b w)⁻¹)) p ∧
    complexDerivDet (skewProdMap (fun ν => α * ν⁻¹) (fun ν => β * (ν ^ 2)⁻¹) (fun w => (b w)⁻¹)) p ≠ 0 ∧
    c.tubeModelPotential (scaleParameter c g.depth) D p = cellPotential c g (skewProdMap (fun ν => α * ν⁻¹) (fun ν => β * (ν ^ 2)⁻¹) (fun w => (b w)⁻¹) p) +
      2 * logNorm (complexDerivDet (skewProdMap (fun ν => α * ν⁻¹) (fun ν => β * (ν ^ 2)⁻¹) (fun w => (b w)⁻¹)) p) ∧
    IsDeepSectorPoint c g.depth D p := by
  obtain ⟨hBA, hs02, hs01, hs3, hLbig⟩ := hc
  have hL : 0 < g.depth := by linarith
  obtain ⟨k1, k2, h1, h2⟩ := ne_zero_and_abs_logNorm_lt_of_mem_endDomain g hK hL
  simp only [skewProdMap] at k1 k2 h1 h2
  have hν : p.1 ≠ 0 := fun h => k1 (by simp [h])
  have hb0 : b p.2 ≠ 0 := fun h => k2 (by simp [h])
  have hν2 : (p.1 ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hν)
  rw [logNorm_mul hα (inv_ne_zero hν), hlα, logNorm_inv] at h1
  rw [logNorm_mul (mul_ne_zero hβ hν2) (inv_ne_zero hb0), logNorm_mul hβ hν2, hlβ, logNorm_inv, logNorm_pow, logNorm_inv] at h2
  push_cast at h2
  rw [abs_lt] at h1 h2
  obtain ⟨hba, hbd', hbn⟩ := hE.analyticAt_deriv_ne_zero _ hb0
  have hf : HasDerivAt (fun ν : ℂ => α * ν⁻¹) (α * -(p.1 ^ 2)⁻¹) p.1 := (hasDerivAt_inv hν).const_mul α
  have hF : HasDerivAt (fun ν : ℂ => β * (ν ^ 2)⁻¹) _ p.1 :=
    ((hasDerivAt_pow 2 p.1).inv (pow_ne_zero 2 hν)).const_mul β
  have hg : HasDerivAt (fun w => (b w)⁻¹) (-deriv b p.2 / b p.2 ^ 2) p.2 := hbd'.inv hb0
  have hJ := complexDerivDet_skewProdMap _ _ _ _ _ _ p hf hF hg
  have hA : AnalyticAt ℂ (skewProdMap (fun ν => α * ν⁻¹) (fun ν => β * (ν ^ 2)⁻¹) (fun w => (b w)⁻¹)) p :=
    analyticAt_skewProdMap (analyticAt_const.mul (analyticAt_inv hν))
      (analyticAt_const.mul ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hν))) (hba.inv hb0)
  have hbd := hE.endDepth_eq_neg_logNorm p.2
  have hsb : depthThreshold c.parameters ≤ endDepth D j0 p.2 := by rw [hbd]; linarith
  have hr1 := tubeLogWeight_eq_of_depthThreshold_le_endDepth c D j0 b hE hj0 p hsb c.initialDepth (by linarith)
  have hr0 := tubeLogWeight_eq_of_depthThreshold_le_endDepth c D j0 b hE hj0 p hsb (depthThreshold c.parameters) hs02
  have hn1 : α * -(p.1 ^ 2)⁻¹ ≠ 0 := mul_ne_zero hα (neg_ne_zero.2 hν2)
  have hn2 : β * (p.1 ^ 2)⁻¹ ≠ 0 := mul_ne_zero hβ hν2
  have hn3 : -deriv b p.2 / b p.2 ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hbn) (pow_ne_zero 2 hb0)
  refine ⟨hA, by rw [hJ]; exact mul_ne_zero hn1 (mul_ne_zero hn2 hn3), ?_, ⟨hν, by rw [hr0]; linarith,
    by rw [hr0, hr1], by rw [hr1]; linarith,
    neighbourDepth_le_of_endDepth_le c D j0 b hE p g.depth hs02 hs01 (by rw [hbd]; linarith) (by rw [hbd]; linarith) hL.le⟩⟩
  rw [tubeModelPotential_of_cornerInTriangle c g.depth D j0 p hE.cornerInTriangle_eq_true hBA hL hs3
      (fun j hj => by linarith [hE.endDepth_le_two_of_ne_of_depthThreshold_le p.2 j0 j (Ne.symm hj) hsb]) (by rw [hbd]; linarith)
      (by rw [hbd]; linarith) (by rw [hbd]; linarith) (by rw [hr1]; linarith) (by rw [hr1]; linarith),
    cellPotential_of_mem_endDomain c g _ hK hBA hL]
  simp only [skewProdMap]
  rw [hJ, logNorm_mul hn1 (mul_ne_zero hn2 hn3), logNorm_mul hα (neg_ne_zero.2 hν2), logNorm_neg, logNorm_mul hn2 hn3,
    logNorm_mul hβ hν2, logNorm_div (neg_ne_zero.2 hbn) (pow_ne_zero 2 hb0), logNorm_neg,
    logNorm_mul hα (inv_ne_zero hν), logNorm_mul (mul_ne_zero hβ hν2) (inv_ne_zero hb0), logNorm_mul hβ hν2,
    hlα, hlβ, logNorm_inv, logNorm_inv, logNorm_inv, logNorm_pow, logNorm_pow, hE.endCoordinate_eq, logNorm_div hbn hb0, hr1, hbd]
  push_cast
  have e : symmetricToricPart c.lengthOffset g.depth (2 * g.depth / 3 - (-(4 * g.depth / 3) + -(2 * logNorm p.1) + -logNorm (b p.2)))
      (2 * g.depth / 3 - 2 * (-(g.depth / 3) + -logNorm p.1) + (-(4 * g.depth / 3) + -(2 * logNorm p.1) + -logNorm (b p.2)))
      (2 * g.depth / 3 + 2 * (-(g.depth / 3) + -logNorm p.1)) =
      symmetricToricPart c.lengthOffset g.depth (-2 * logNorm p.1) (-logNorm (b p.2)) (2 * g.depth - -2 * logNorm p.1 - -logNorm (b p.2)) := by
    rw [symmetricToricPart_reverse]; congr 1 <;> ring
  rw [e]; ring

end MonopoleEquations.SectorCellGluing
