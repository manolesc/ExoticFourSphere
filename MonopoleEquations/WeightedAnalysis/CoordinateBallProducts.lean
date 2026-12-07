import MonopoleEquations.WeightedAnalysis.ProductCoordinateSplitting
import MonopoleEquations.SectionSpacesAndFibreAlgebras.InteriorEllipticEstimate
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompactSupportEllipticEstimate
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarSymbolProductCoordinates
open WeightedPuncturedPlane

def coordBallProduct (ρ R : ℝ) : Set RealFourSpace := {x | firstComplexCoord x ∈ closedBall 0 ρ ∧ lastTwoCoords x ∈ closedBall 0 R}

theorem coordBallProduct_eq_preimage_splitCoords (ρ R : ℝ) : coordBallProduct ρ R = splitCoords ⁻¹' (closedBall 0 ρ ×ˢ closedBall 0 R) := rfl

theorem measurableEmbedding_splitCoords : MeasurableEmbedding splitCoords := by
  rw [splitCoords_eq_ofLp_comp]
  exact (MeasurableEquiv.toLp 2 (ℂ × RealTwoSpace)).symm.measurableEmbedding.comp
    splitIsometryEquiv.toHomeomorph.measurableEmbedding

theorem setIntegral_coordBallProduct_comp_affine (h : ℂ → ℝ) (z : ℂ) {c : ℝ} (hc : 0 < c) {ρ : ℝ} (hρ : 0 ≤ ρ) (R : ℝ) :
    ∫ x in coordBallProduct ρ R, h (z + c • firstComplexCoord x) =
      volume.real (closedBall (0 : RealTwoSpace) R) * ((c ^ 2)⁻¹ * ∫ w in closedBall z (c * ρ), h w) := by
  have e1 : ∫ x in coordBallProduct ρ R, h (z + c • firstComplexCoord x) =
      ∫ p in closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : RealTwoSpace) R, h (z + c • p.1) := by
    convert measurePreserving_splitCoords.setIntegral_preimage_emb measurableEmbedding_splitCoords (fun p : ℂ × RealTwoSpace => h (z + c • p.1))
      (closedBall 0 ρ ×ˢ closedBall 0 R) using 2 <;> rfl
  have e2 : ∫ p in closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : RealTwoSpace) R, h (z + c • p.1) =
      (∫ y in closedBall (0 : ℂ) ρ, h (z + c • y)) * ∫ _v in closedBall (0 : RealTwoSpace) R, (1 : ℝ) := by
    rw [← setIntegral_prod_mul (μ := (volume : Measure ℂ)) (ν := (volume : Measure RealTwoSpace))]
    simp [Measure.volume_eq_prod]
  have e3 : ∫ y in closedBall (0 : ℂ) ρ, h (z + c • y) =
      (c ^ 2)⁻¹ * ∫ y in closedBall (0 : ℂ) (c * ρ), h (z + y) := by
    rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => h (z + y)) _ hc, Complex.finrank_real_complex,
      smul_eq_mul, smul_closedBall _ _ hρ, smul_zero, Real.norm_of_nonneg hc.le]
  have e4 : ∫ y in closedBall (0 : ℂ) (c * ρ), h (z + y) = ∫ w in closedBall z (c * ρ), h w := by
    have := (measurePreserving_add_left (volume : Measure ℂ) z).setIntegral_preimage_emb
      (measurableEmbedding_addLeft z) h (closedBall z (c * ρ))
    rw [← this]
    congr 1
    ext y; simp
  rw [e1, e2, e3, e4, setIntegral_const, smul_eq_mul, mul_one]
  ring

theorem isCompact_coordBallProduct (ρ R : ℝ) : IsCompact (coordBallProduct ρ R) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_closedBall.preimage firstComplexCoord.continuous).inter (isClosed_closedBall.preimage lastTwoCoords.continuous)
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨|ρ| + |R|, fun x hx => ?_⟩
    have h1 : ‖firstComplexCoord x‖ ≤ ρ := by simpa using hx.1
    have h2 : ‖lastTwoCoords x‖ ≤ R := by simpa using hx.2
    have e : ‖x‖ ^ 2 = ‖firstComplexCoord x‖ ^ 2 + ‖lastTwoCoords x‖ ^ 2 := by rw [norm_realFourSpace_sq, norm_firstComplexCoord_sq, norm_lastTwoCoords_sq]
    have a1 : ‖firstComplexCoord x‖ ≤ |ρ| := h1.trans (le_abs_self ρ)
    have a2 : ‖lastTwoCoords x‖ ≤ |R| := h2.trans (le_abs_self R)
    nlinarith [norm_nonneg x, norm_nonneg (firstComplexCoord x), norm_nonneg (lastTwoCoords x), abs_nonneg ρ, abs_nonneg R]

def smallCoordBallProduct : Set RealFourSpace := coordBallProduct (1 / 16) 1
def largeCoordBallProduct : Set RealFourSpace := coordBallProduct (1 / 10) 2

theorem compactNesting_smallCoordBallProduct : CompactNesting smallCoordBallProduct largeCoordBallProduct Set.univ := by
  refine ⟨isCompact_coordBallProduct _ _, isCompact_coordBallProduct _ _, isOpen_univ, ?_, Set.subset_univ _⟩
  have hO : IsOpen {x : RealFourSpace | ‖firstComplexCoord x‖ < 1 / 10 ∧ ‖lastTwoCoords x‖ < 2} :=
    (isOpen_lt (continuous_norm.comp firstComplexCoord.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp lastTwoCoords.continuous) continuous_const)
  have h1 : {x : RealFourSpace | ‖firstComplexCoord x‖ < 1 / 10 ∧ ‖lastTwoCoords x‖ < 2} ⊆ largeCoordBallProduct := fun x hx => by
    simp only [largeCoordBallProduct, coordBallProduct, Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
    exact ⟨hx.1.le, hx.2.le⟩
  refine fun x hx => interior_maximal h1 hO ?_
  simp only [smallCoordBallProduct, coordBallProduct, Set.mem_ofPred_eq, mem_closedBall, dist_zero_right] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem flat_isSmoothOn_univ : Frame.IsSmoothOn Frame.flat Set.univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

end PlanarSymbolProductCoordinates
end MonopoleEquations
