import MonopoleEquations.ControlledCharts.CornerChartHypotheses
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

structure DeepCornerPoint (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) : Prop where
  fst_ne_zero : z.1 ≠ 0
  snd_ne_zero : z.2 ≠ 0
  lt_neg_faceMultiplicity_mul_logNorm_fst : 2 * (c.terminalDepth + c.lengthOffset + 2 * c.initialDepth + 5) < -(faceMultiplicity D * logNorm z.1)
  lt_neg_neighborFaceMultiplicity_mul_logNorm_snd : 2 * (c.terminalDepth + c.lengthOffset + 2 * c.initialDepth + 5) < -(neighborFaceMultiplicity D j * logNorm z.2)

def toricPotential (A r t l₁ l₂ m₁ m₂ : ℝ) (b : Bool) (x : RealFourSpace) : ℝ :=
  2 * Real.log (A + l₁) + 2 * Real.log (A + l₂) + selfInteractionTerm A t (l₁ - m₁ * r * (A + l₁) * x 0) +
    selfInteractionTerm A t (l₂ - m₂ * r * (A + l₂) * x 2) +
      if b then farInteractionTerm A t ((l₁ - m₁ * r * (A + l₁) * x 0) + (l₂ - m₂ * r * (A + l₂) * x 2))
      else farInteractionTerm A t (l₁ - m₁ * r * (A + l₁) * x 0) + farInteractionTerm A t (l₂ - m₂ * r * (A + l₂) * x 2)

section
variable {c : ConstantChoice} {D : TubeFace} {j : Fin 3} {z : ComplexTwoSpace}

lemma DeepCornerPoint.firstExpScale_pos (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) : 0 < firstExpScale c D z := by
  unfold firstExpScale; have := hc.admissibleConstants.one_le_lengthOffset; have := hc.admissibleConstants.one_le_initialDepth; have := hc.terminalDepth_nonneg; linarith [hp.lt_neg_faceMultiplicity_mul_logNorm_fst]
lemma DeepCornerPoint.secondExpScale_pos (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) : 0 < secondExpScale c D j z := by
  unfold secondExpScale; have := hc.admissibleConstants.one_le_lengthOffset; have := hc.admissibleConstants.one_le_initialDepth; have := hc.terminalDepth_nonneg; linarith [hp.lt_neg_neighborFaceMultiplicity_mul_logNorm_snd]

lemma DeepCornerPoint.logNorm_scaledExpChart_bounds (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (x : RealFourSpace) (hx : ‖x‖ < 1) :
    c.terminalDepth + 2 * c.initialDepth + 5 ≤ -(faceMultiplicity D * logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).1) ∧
    -(faceMultiplicity D * logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).1) ≤ -(faceMultiplicity D * logNorm z.1) + 2 * c.radius * (c.lengthOffset + -(faceMultiplicity D * logNorm z.1)) ∧
    c.terminalDepth + 2 * c.initialDepth + 5 ≤ -(neighborFaceMultiplicity D j * logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).2) ∧
    -(neighborFaceMultiplicity D j * logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).2) ≤ -(neighborFaceMultiplicity D j * logNorm z.2) + 2 * c.radius * (c.lengthOffset + -(neighborFaceMultiplicity D j * logNorm z.2)) := by
  have hA := hc.admissibleConstants.one_le_lengthOffset; have hs1 := hc.admissibleConstants.one_le_initialDepth; have hs3 := hc.terminalDepth_nonneg
  have hx0 : |x 0| < 1 := (abs_apply_le_norm x 0).trans_lt hx
  have hx2 : |x 2| < 1 := (abs_apply_le_norm x 2).trans_lt hx
  have e1 := sub_mul_mul_mem_bounds_of_abs_lt_one c.lengthOffset c.radius (-(faceMultiplicity D * logNorm z.1)) (faceMultiplicity D) (x 0) (by linarith) (by linarith [hp.lt_neg_faceMultiplicity_mul_logNorm_fst]) hc.radius_pos hc.radius_le
    (one_le_faceMultiplicity_and_le_two D) hx0
  have e2 := sub_mul_mul_mem_bounds_of_abs_lt_one c.lengthOffset c.radius (-(neighborFaceMultiplicity D j * logNorm z.2)) (neighborFaceMultiplicity D j) (x 2) (by linarith) (by linarith [hp.lt_neg_neighborFaceMultiplicity_mul_logNorm_snd]) hc.radius_pos hc.radius_le
    (one_le_faceMultiplicity_and_le_two (neighborFace D j)) hx2
  rw [neg_mul_logNorm_scaledExpChart_fst c D j z hp.fst_ne_zero, neg_mul_logNorm_scaledExpChart_snd c D j z hp.snd_ne_zero]
  unfold firstExpScale secondExpScale
  unfold neighborFaceMultiplicity at *
  have := hp.lt_neg_faceMultiplicity_mul_logNorm_fst; have := hp.lt_neg_neighborFaceMultiplicity_mul_logNorm_snd
  refine ⟨?_, e1.1, ?_, e2.1⟩ <;> unfold neighborFaceMultiplicity at * <;> linarith [e1.2, e2.2]

lemma DeepCornerPoint.scaledExpChart_fst_ne_zero (hp : DeepCornerPoint c D j z) (ξ : ComplexTwoSpace) : (scaledExpChart c D j z ξ).1 ≠ 0 := diagonalExpChart_fst_ne_zero _ _ _ _ hp.fst_ne_zero
lemma DeepCornerPoint.scaledExpChart_snd_ne_zero (hp : DeepCornerPoint c D j z) (ξ : ComplexTwoSpace) : (scaledExpChart c D j z ξ).2 ≠ 0 := diagonalExpChart_snd_ne_zero _ _ _ _ hp.snd_ne_zero

lemma DeepCornerPoint.cornerChart_scaledExpChart_depths (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (x : RealFourSpace) (hx : ‖x‖ < 1) :
    let z' := scaledExpChart c D j z (realFourSpaceToComplexPair x)
    cornerCoordinates D j z' ∈ c.deepLocus D ∧ IsHolomorphicWithSignAt (cornerCoordinates D j) 1 z' ∧ IsHolomorphicWithSignAt (cornerChart c.parameters D j) 1 z' ∧ cornerChart c.parameters D j z' ∈ genericLocus ∧
      tubeLogWeight c.initialDepth D (cornerCoordinates D j z') = -(faceMultiplicity D * logNorm z'.1) ∧ endDepth D j (cornerCoordinates D j z').2 = -(neighborFaceMultiplicity D j * logNorm z'.2) ∧
      c.depth D (cornerChart c.parameters D j z') = -(faceMultiplicity D * logNorm z'.1) ∧ c.depth (neighborFace D j) (cornerChart c.parameters D j z') = -(neighborFaceMultiplicity D j * logNorm z'.2) ∧
      (∀ E, E ≠ D → E ≠ neighborFace D j → c.depth E (cornerChart c.parameters D j z') = 0) ∧
      (∀ i, i ≠ j → c.neighbourDepth D i (cornerCoordinates D j z').2 = 0) ∧
      ∀ z'' : ComplexTwoSpace, cornerCoordinates D j z'' = cornerCoordinates D j z' → z'' = z' ∨ z'' = -z' := by
  intro z'
  have hd := hp.logNorm_scaledExpChart_bounds hc x hx
  have hs1 := hc.admissibleConstants.one_le_initialDepth; have hs3 := hc.terminalDepth_nonneg
  exact (hc.cornerCoordinates_spec D j).1 z' (hp.scaledExpChart_fst_ne_zero _) (hp.scaledExpChart_snd_ne_zero _) (by linarith [hd.1]) (by linarith [hd.2.2.1])

lemma DeepCornerPoint.cornerChart_depths_at_center (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) :
    cornerChart c.parameters D j z ∈ genericLocus ∧ c.depth D (cornerChart c.parameters D j z) = -(faceMultiplicity D * logNorm z.1) ∧
      c.depth (neighborFace D j) (cornerChart c.parameters D j z) = -(neighborFaceMultiplicity D j * logNorm z.2) ∧
      (∀ E, E ≠ D → E ≠ neighborFace D j → c.depth E (cornerChart c.parameters D j z) = 0) := by
  have hA := hc.admissibleConstants.one_le_lengthOffset; have hs1 := hc.admissibleConstants.one_le_initialDepth; have hs3 := hc.terminalDepth_nonneg
  have := (hc.cornerCoordinates_spec D j).1 z hp.fst_ne_zero hp.snd_ne_zero (by linarith [hp.lt_neg_faceMultiplicity_mul_logNorm_fst]) (by linarith [hp.lt_neg_neighborFaceMultiplicity_mul_logNorm_snd])
  exact ⟨this.2.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1⟩

lemma DeepCornerPoint.isHolomorphicWithSignAt_scaledExpChart (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (ξ : ComplexTwoSpace) : IsHolomorphicWithSignAt (scaledExpChart c D j z) 1 ξ :=
  isHolomorphicWithSignAt_diagonalExpChart z _ _ ξ hp.fst_ne_zero hp.snd_ne_zero (mul_pos hc.radius_pos (hp.firstExpScale_pos hc)).ne' (mul_pos hc.radius_pos (hp.secondExpScale_pos hc)).ne'

lemma DeepCornerPoint.isHolomorphicWithSignAt_cornerExpChart [Fact LogAbsDetFDerivPullbackProperties] (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (x : RealFourSpace) (hx : ‖x‖ < 1) :
    IsHolomorphicWithSignAt (cornerExpChart c D j z) 1 (realFourSpaceToComplexPair x) := by
  have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp (cornerChart c.parameters D j) (scaledExpChart c D j z) 1 1 (realFourSpaceToComplexPair x) (hp.isHolomorphicWithSignAt_scaledExpChart hc _) (hp.cornerChart_scaledExpChart_depths hc x hx).2.2.1
  rwa [one_mul] at this

lemma DeepCornerPoint.pullbackPotential_cornerExpChart_eq_toricPotential [Fact LogAbsDetFDerivPullbackProperties] (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (κ : ℝ)
    (hκ : ∀ (t : ℝ) (z : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      c.terminalDepth + 1 ≤ -(faceMultiplicity D * logNorm z.1) → c.terminalDepth + 1 ≤ -(neighborFaceMultiplicity D j * logNorm z.2) →
      volumeFormPullback (c.potential t) (cornerChart c.parameters D j) z = κ - 2 * logNorm z.1 - 2 * logNorm z.2 + selfInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) +
        selfInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2)) + if cornerInTriangle D j then farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1) + -(neighborFaceMultiplicity D j * logNorm z.2))
          else farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) + farInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2)))
    (t : ℝ) (x : RealFourSpace) (hx : ‖x‖ < 1) :
    volumeFormPullback (c.potential t) (cornerExpChart c D j z) (realFourSpaceToComplexPair x) = toricPotential c.lengthOffset c.radius t (-(faceMultiplicity D * logNorm z.1)) (-(neighborFaceMultiplicity D j * logNorm z.2)) (faceMultiplicity D) (neighborFaceMultiplicity D j)
      (cornerInTriangle D j) x + (κ + 4 * Real.log c.radius) := by
  have hd := hp.logNorm_scaledExpChart_bounds hc x hx
  have hs1 := hc.admissibleConstants.one_le_initialDepth
  obtain ⟨hl1, -⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 _ (hp.isHolomorphicWithSignAt_scaledExpChart hc (realFourSpaceToComplexPair x))
  obtain ⟨hl2, -⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 _ (hp.cornerChart_scaledExpChart_depths hc x hx).2.2.1
  have hcomp := ((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp (cornerChart c.parameters D j) (scaledExpChart c D j z) (realFourSpaceToComplexPair x) hl1 hl2).2 (c.potential t)
  unfold cornerExpChart
  rw [hcomp]
  show volumeFormPullback (c.potential t) (cornerChart c.parameters D j) (scaledExpChart c D j z (realFourSpaceToComplexPair x)) + logAbsDetFDeriv (scaledExpChart c D j z) (realFourSpaceToComplexPair x) = _
  rw [hκ t _ (hp.scaledExpChart_fst_ne_zero _) (hp.scaledExpChart_snd_ne_zero _) (by linarith [hd.1]) (by linarith [hd.2.2.1]),
    neg_mul_logNorm_scaledExpChart_fst c D j z hp.fst_ne_zero, neg_mul_logNorm_scaledExpChart_snd c D j z hp.snd_ne_zero]
  have ha1 := hp.firstExpScale_pos hc; have ha2 := hp.secondExpScale_pos hc; have hr := hc.radius_pos
  have elj : logAbsDetFDeriv (scaledExpChart c D j z) (realFourSpaceToComplexPair x) = 2 * (logNorm z.1 + (Real.log c.radius + Real.log (firstExpScale c D z)) +
      c.radius * firstExpScale c D z * x 0 + (logNorm z.2 + (Real.log c.radius + Real.log (secondExpScale c D j z)) + c.radius * secondExpScale c D j z * x 2)) := by
    unfold scaledExpChart
    rw [logAbsDetFDeriv_diagonalExpChart z _ _ _ hp.fst_ne_zero hp.snd_ne_zero (mul_pos hr ha1) (mul_pos hr ha2), Real.log_mul hr.ne' ha1.ne',
      Real.log_mul hr.ne' ha2.ne']
    rfl
  have el1 : logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).1 = logNorm z.1 + c.radius * firstExpScale c D z * x 0 := logNorm_diagonalExpChart_fst _ _ _ _ hp.fst_ne_zero
  have el2 : logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).2 = logNorm z.2 + c.radius * secondExpScale c D j z * x 2 := logNorm_diagonalExpChart_snd _ _ _ _ hp.snd_ne_zero
  rw [elj, el1, el2]
  unfold toricPotential
  unfold firstExpScale secondExpScale
  ring

end

end MonopoleEquations.CornerChartEstimates
