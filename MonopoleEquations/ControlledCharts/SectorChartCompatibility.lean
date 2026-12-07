import MonopoleEquations.ControlledCharts.SectorCornerCompatibility
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorCellGluing

def SectorChartCompatibleAt (c : ConstantChoice) (g : GluingData) (i : Fin 6) (p : ComplexTwoSpace) : Prop :=
  IsHolomorphicWithSignAt (g.sectors i).chart (boolSign (g.sectors i).flipsLabel) p ∧ ContinuousAt (g.sectors i).chart p ∧
    c.tubeModelPotential (scaleParameter c g.depth) (g.sectors i).chartFace p = volumeFormPullback (cellPotential c g) (g.sectors i).chart p ∧ IsDeepSectorPoint c g.depth (g.sectors i).chartFace p

theorem sectorChartCompatibleAt_of_holomorphic [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (g : GluingData) (i : Fin 6) (Ψ : ComplexTwoSpace → ComplexTwoSpace) (hch : (g.sectors i).chart = Ψ)
    (hfl : (g.sectors i).flipsLabel = false) (p : ComplexTwoSpace) (h : AnalyticAt ℂ Ψ p ∧ complexDerivDet Ψ p ≠ 0 ∧
      c.tubeModelPotential (scaleParameter c g.depth) (g.sectors i).chartFace p = cellPotential c g (Ψ p) + 2 * logNorm (complexDerivDet Ψ p) ∧ IsDeepSectorPoint c g.depth (g.sectors i).chartFace p) :
    SectorChartCompatibleAt c g i p := by
  obtain ⟨hA, hJ, he, hG⟩ := h
  refine ⟨?_, ?_, ?_, hG⟩
  · rw [hch, hfl]; exact Or.inl ⟨by simp [boolSign], hA, hJ⟩
  · rw [hch]; exact hA.continuousAt
  · rw [hch, volumeFormPullback, logAbsDetFDeriv_eq_two_mul_logNorm_complexDerivDet Ψ p hA, he]

theorem mem_endDomain_of_conjComplexPair_mem (g : GluingData) (κ : ComplexTwoSpace) (h : conjComplexPair κ ∈ g.endDomain) : κ ∈ g.endDomain := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa [conjComplexPair] using h1, by simpa [conjComplexPair] using h2, ?_⟩
  simpa [GluingData.scaledLogNormRadius, GluingData.scaledLogNorm, conjComplexPair, logNorm_conj] using h3

theorem cellPotential_conjComplexPair (c : ConstantChoice) (g : GluingData) (κ : ComplexTwoSpace) : cellPotential c g (conjComplexPair κ) = cellPotential c g κ := by
  simp [cellPotential, cellDepths, conjComplexPair, logNorm_conj]

theorem sectorChartCompatibleAt_of_antiholomorphic [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (g : GluingData) (i : Fin 6) (Ψ : ComplexTwoSpace → ComplexTwoSpace)
    (hch : (g.sectors i).chart = conjComplexPair ∘ Ψ) (hfl : (g.sectors i).flipsLabel = true) (p : ComplexTwoSpace) (h : AnalyticAt ℂ Ψ p ∧ complexDerivDet Ψ p ≠ 0 ∧
      c.tubeModelPotential (scaleParameter c g.depth) (g.sectors i).chartFace p = cellPotential c g (Ψ p) + 2 * logNorm (complexDerivDet Ψ p) ∧ IsDeepSectorPoint c g.depth (g.sectors i).chartFace p) :
    SectorChartCompatibleAt c g i p := by
  obtain ⟨hA, hJ, he, hG⟩ := h
  refine ⟨?_, ?_, ?_, hG⟩
  · rw [hch, hfl]; exact Or.inr ⟨by simp [boolSign], Ψ, Filter.EventuallyEq.rfl, hA, hJ⟩
  · rw [hch]
    have hc : Continuous conjComplexPair := (Complex.continuous_conj.comp continuous_fst).prodMk
      (Complex.continuous_conj.comp continuous_snd)
    exact hc.continuousAt.comp hA.continuousAt
  · rw [hch, volumeFormPullback, logAbsDetFDeriv_conjComplexPair_comp Ψ p hA, he, Function.comp_apply, cellPotential_conjComplexPair]

theorem logNorm_expNegTwoThirdsDepth (g : GluingData) : logNorm (g.expNegTwoThirdsDepth : ℂ) = -(2 * g.depth / 3) := by rw [GluingData.expNegTwoThirdsDepth, logNorm_ofReal_exp]; ring
theorem logNorm_expNegDepth (g : GluingData) : logNorm (g.expNegDepth : ℂ) = -g.depth := by rw [GluingData.expNegDepth, logNorm_ofReal_exp]
theorem expNegTwoThirdsDepth_ne_zero (g : GluingData) : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
theorem expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

theorem logNorm_inv_expNegTwoThirdsDepth (g : GluingData) : logNorm ((g.expNegTwoThirdsDepth : ℂ)⁻¹) = 2 * g.depth / 3 := by rw [logNorm_inv, logNorm_expNegTwoThirdsDepth]; ring
theorem logNorm_neg_inv_expNegTwoThirdsDepth (g : GluingData) : logNorm (-(g.expNegTwoThirdsDepth : ℂ)⁻¹) = 2 * g.depth / 3 := by rw [logNorm_neg, logNorm_inv_expNegTwoThirdsDepth]
theorem logNorm_neg_expNegDepth_div_expNegTwoThirdsDepth (g : GluingData) : logNorm (-(g.expNegDepth : ℂ) / g.expNegTwoThirdsDepth) = -(g.depth / 3) := by
  rw [logNorm_div (neg_ne_zero.2 (expNegDepth_ne_zero g)) (expNegTwoThirdsDepth_ne_zero g), logNorm_neg, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]; ring
theorem logNorm_expNegDepth_sq_div_expNegTwoThirdsDepth (g : GluingData) : logNorm ((g.expNegDepth : ℂ) ^ 2 / g.expNegTwoThirdsDepth) = -(4 * g.depth / 3) := by
  rw [logNorm_div (pow_ne_zero 2 (expNegDepth_ne_zero g)) (expNegTwoThirdsDepth_ne_zero g), logNorm_pow, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]; push_cast; ring
theorem logNorm_neg_expNegDepth_sq_div_expNegTwoThirdsDepth (g : GluingData) : logNorm (-(g.expNegDepth : ℂ) ^ 2 / g.expNegTwoThirdsDepth) = -(4 * g.depth / 3) := by
  rw [neg_div, logNorm_neg, logNorm_expNegDepth_sq_div_expNegTwoThirdsDepth]
theorem neg_expNegDepth_div_expNegTwoThirdsDepth_ne_zero (g : GluingData) : -(g.expNegDepth : ℂ) / g.expNegTwoThirdsDepth ≠ 0 := div_ne_zero (neg_ne_zero.2 (expNegDepth_ne_zero g)) (expNegTwoThirdsDepth_ne_zero g)
theorem expNegDepth_sq_div_expNegTwoThirdsDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ^ 2 / g.expNegTwoThirdsDepth ≠ 0 := div_ne_zero (pow_ne_zero 2 (expNegDepth_ne_zero g)) (expNegTwoThirdsDepth_ne_zero g)
theorem neg_expNegDepth_sq_div_expNegTwoThirdsDepth_ne_zero (g : GluingData) : -(g.expNegDepth : ℂ) ^ 2 / g.expNegTwoThirdsDepth ≠ 0 := by rw [neg_div]; exact neg_ne_zero.2 (expNegDepth_sq_div_expNegTwoThirdsDepth_ne_zero g)

def OtherEndDepthLeTwo (c : ConstantChoice) : Prop := ∀ D : TubeFace, ∀ (w : ℂ) (j j' : Fin 3), j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2

theorem triangularEndHypotheses_localCoordAtOne (c : ConstantChoice) (D : TubeFace) (hD : isVertical D = true) (ht : cornerInTriangle D 2 = true) (ho : OtherEndDepthLeTwo c) :
    TriangularEndHypotheses c D 2 localCoordAtOne where
  face_isVertical := hD
  cornerInTriangle_eq_true := ht
  endCoordinate_eq := by funext w; simp [endCoordinate, hD]
  endDepth_eq_neg_logNorm := fun w => by simp [endDepth, hD]
  analyticAt_deriv_ne_zero := analyticAt_localCoordAtOne_and_deriv_ne_zero
  endDepth_le_two_of_ne_of_depthThreshold_le := ho D

theorem triangularEndHypotheses_transitionAtZero (c : ConstantChoice) (D : TubeFace) (hD : isVertical D = true) (ht : cornerInTriangle D 0 = true) (ho : OtherEndDepthLeTwo c) :
    TriangularEndHypotheses c D 0 transitionAtZero where
  face_isVertical := hD
  cornerInTriangle_eq_true := ht
  endCoordinate_eq := by funext w; simp [endCoordinate, hD]
  endDepth_eq_neg_logNorm := fun w => by simp [endDepth, hD]
  analyticAt_deriv_ne_zero := analyticAt_transitionAtZero_and_deriv_ne_zero
  endDepth_le_two_of_ne_of_depthThreshold_le := ho D

theorem triangularEndHypotheses_transitionAtInfinity (c : ConstantChoice) (D : TubeFace) (hD : isVertical D = true) (ht : cornerInTriangle D 1 = true) (ho : OtherEndDepthLeTwo c) :
    TriangularEndHypotheses c D 1 transitionAtInfinity where
  face_isVertical := hD
  cornerInTriangle_eq_true := ht
  endCoordinate_eq := by funext w; simp [endCoordinate, hD]
  endDepth_eq_neg_logNorm := fun w => by simp [endDepth, hD]
  analyticAt_deriv_ne_zero := analyticAt_transitionAtInfinity_and_deriv_ne_zero
  endDepth_le_two_of_ne_of_depthThreshold_le := ho D

end MonopoleEquations.SectorCellGluing
