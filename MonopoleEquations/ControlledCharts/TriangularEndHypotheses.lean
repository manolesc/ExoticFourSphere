import MonopoleEquations.ControlledCharts.SectorTransitionMaps
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorCellGluing

theorem symmetricToricPart_reverse (A L a b c : ℝ) : symmetricToricPart A L a b c = symmetricToricPart A L c b a := by unfold symmetricToricPart; ring

def AdmissibleDepthBound (c : ConstantChoice) (L : ℝ) : Prop := 0 < c.lengthOffset ∧ 2 ≤ depthThreshold c.parameters ∧ depthThreshold c.parameters ≤ c.initialDepth ∧ 0 ≤ c.terminalDepth ∧
  4 * (c.initialDepth + c.terminalDepth + 2) ≤ L

def IsDeepSectorPoint (c : ConstantChoice) (L : ℝ) (D : TubeFace) (p : ComplexTwoSpace) : Prop := p.1 ≠ 0 ∧ L / 2 < tubeLogWeight (depthThreshold c.parameters) D p ∧
  tubeLogWeight (depthThreshold c.parameters) D p = tubeLogWeight c.initialDepth D p ∧ tubeLogWeight c.initialDepth D p < L ∧ ∀ j, c.neighbourDepth D j p.2 ≤ L

structure TriangularEndHypotheses (c : ConstantChoice) (D : TubeFace) (j0 : Fin 3) (b : ℂ → ℂ) : Prop where
  face_isVertical : isVertical D = true
  cornerInTriangle_eq_true : cornerInTriangle D j0 = true
  endCoordinate_eq : endCoordinate D j0 = b
  endDepth_eq_neg_logNorm : ∀ w, endDepth D j0 w = -logNorm (b w)
  analyticAt_deriv_ne_zero : ∀ w, b w ≠ 0 → AnalyticAt ℂ b w ∧ HasDerivAt b (deriv b w) w ∧ deriv b w ≠ 0
  endDepth_le_two_of_ne_of_depthThreshold_le : ∀ w j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2

theorem sectorChart_compatible_at_end_one [Fact ProfileFunctionProperties] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (g : GluingData) (D : TubeFace) (b : ℂ → ℂ) (γ : ℂ)
    (hγ : γ ≠ 0) (hlγ : logNorm γ = 2 * g.depth / 3) (hE : TriangularEndHypotheses c D 2 b) (hc : AdmissibleDepthBound c g.depth) (p : ComplexTwoSpace)
    (hK : skewProdMap (fun ν => γ * ν) (fun _ => γ) b p ∈ g.endDomain) :
    AnalyticAt ℂ (skewProdMap (fun ν => γ * ν) (fun _ => γ) b) p ∧ complexDerivDet (skewProdMap (fun ν => γ * ν) (fun _ => γ) b) p ≠ 0 ∧
    c.tubeModelPotential (scaleParameter c g.depth) D p = cellPotential c g (skewProdMap (fun ν => γ * ν) (fun _ => γ) b p) +
      2 * logNorm (complexDerivDet (skewProdMap (fun ν => γ * ν) (fun _ => γ) b) p) ∧ IsDeepSectorPoint c g.depth D p := by
  obtain ⟨hBA, hs02, hs01, hs3, hLbig⟩ := hc
  have hL : 0 < g.depth := by linarith
  obtain ⟨k1, k2, h1, h2⟩ := ne_zero_and_abs_logNorm_lt_of_mem_endDomain g hK hL
  simp only [skewProdMap] at k1 k2 h1 h2
  have hν : p.1 ≠ 0 := right_ne_zero_of_mul k1
  have hb0 : b p.2 ≠ 0 := right_ne_zero_of_mul k2
  rw [logNorm_mul hγ hν, hlγ] at h1
  rw [logNorm_mul hγ hb0, hlγ] at h2
  rw [abs_lt] at h1 h2
  obtain ⟨hba, hbd', hbn⟩ := hE.analyticAt_deriv_ne_zero _ hb0
  have hJ : complexDerivDet (skewProdMap (fun ν => γ * ν) (fun _ => γ) b) p = γ * (γ * deriv b p.2) :=
    complexDerivDet_skewProdMap _ _ _ γ 0 (deriv b p.2) p (by simpa using (hasDerivAt_id' p.1).const_mul γ)
      (hasDerivAt_const _ _) hbd'
  have hA : AnalyticAt ℂ (skewProdMap (fun ν => γ * ν) (fun _ => γ) b) p :=
    analyticAt_skewProdMap (analyticAt_const.mul analyticAt_id) analyticAt_const hba
  have hbd := hE.endDepth_eq_neg_logNorm p.2
  have hoth : ∀ j, j ≠ 2 → endDepth D j p.2 ≤ 2 := fun j hj =>
    hE.endDepth_le_two_of_ne_of_depthThreshold_le p.2 2 j (Ne.symm hj) (by rw [hbd]; linarith)
  have hraw : ∀ a, a + 1 ≤ endDepth D 2 p.2 → tubeLogWeight a D p = -2 * logNorm p.1 + logNorm (b p.2) := by
    intro a ha; rw [tubeLogWeight_of_isVertical _ _ hE.face_isVertical, smoothRamp_of_add_one_le ha, hbd]; ring
  have hr1 := hraw c.initialDepth (by rw [hbd]; linarith)
  have hr0 := hraw (depthThreshold c.parameters) (by rw [hbd]; linarith)
  refine ⟨hA, by rw [hJ]; exact mul_ne_zero hγ (mul_ne_zero hγ hbn), ?_, ⟨hν, by rw [hr0]; linarith,
    by rw [hr0, hr1], by rw [hr1]; linarith, ?_⟩⟩
  · rw [tubeModelPotential_of_cornerInTriangle c g.depth D 2 p hE.cornerInTriangle_eq_true hBA hL hs3 (fun j hj => by linarith [hoth j hj]) (by rw [hbd]; linarith)
      (by rw [hbd]; linarith) (by rw [hbd]; linarith) (by rw [hr1]; linarith) (by rw [hr1]; linarith),
      cellPotential_of_mem_endDomain c g _ hK hBA hL]
    simp only [skewProdMap]
    rw [logNorm_mul hγ hν, logNorm_mul hγ hb0, hlγ, hJ, logNorm_mul hγ (mul_ne_zero hγ hbn), logNorm_mul hγ hbn, hlγ, hE.endCoordinate_eq,
      logNorm_div hbn hb0, hr1, hbd]
    have e : symmetricToricPart c.lengthOffset g.depth (2 * g.depth / 3 - (2 * g.depth / 3 + logNorm (b p.2)))
        (2 * g.depth / 3 - 2 * (2 * g.depth / 3 + logNorm p.1) + (2 * g.depth / 3 + logNorm (b p.2)))
        (2 * g.depth / 3 + 2 * (2 * g.depth / 3 + logNorm p.1)) =
        symmetricToricPart c.lengthOffset g.depth (-2 * logNorm p.1 + logNorm (b p.2)) (-logNorm (b p.2)) (2 * g.depth - (-2 * logNorm p.1 + logNorm (b p.2)) - -logNorm (b p.2)) := by
      rw [(symmetricToricPart_cycle_and_swap _ _ _ _ _).2]; congr 1 <;> ring
    rw [e]; ring
  · intro j
    unfold ConstantChoice.neighbourDepth
    by_cases hj : j = 2
    · subst hj; rw [smoothRamp_of_add_one_le (by rw [hbd]; linarith), hbd]; linarith
    · rw [smoothRamp_of_le (by linarith [hoth j hj])]; linarith

end MonopoleEquations.SectorCellGluing
