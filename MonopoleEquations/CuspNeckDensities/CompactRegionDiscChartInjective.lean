import MonopoleEquations.CuspNeckDensities.CompactRegionDensityLowerBound
open scoped ContDiff Topology Real ComplexConjugate Interval
open Metric Set Filter Complex FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
attribute [local irreducible] LengthIndependentData.complexCoordinate LengthIndependentData.density LengthIndependentData.phaseForm LengthIndependentData.cuspDepthOfData

variable (P : LengthIndependentData)

theorem rescaledCoordinateDifference_base_eq (h : IsSmoothCoordinateInverse P) {r : ℝ} (hr : r ≠ 0) (q : ℝ × ℝ × ℂ) (ξ : ℂ) : rescaledCoordinateDifference P r ((q, q.2.1), ξ) = ξ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [rescaledCoordinateDifference, discChart, h.complexCoordinate_complexCoordinateInv]
  field_simp
  ring

theorem complexCoordinate_add_rescaledCoordinateDifference (h : IsSmoothCoordinateInverse P) {r : ℝ} (hr : r ≠ 0) (q : ℝ × ℝ × ℂ) (σ : ℝ) (ξ : ℂ) :
    P.complexCoordinate σ P.baseBound q.2.2 + r * rescaledCoordinateDifference P r ((q, σ), ξ) = P.complexCoordinate σ P.baseBound (discChart P r q ξ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [rescaledCoordinateDifference]
  field_simp
  ring

theorem rescaledTransition_rescaledCoordinateDifference (h : IsSmoothCoordinateInverse P) {r : ℝ} (hr : r ≠ 0) (q : ℝ × ℝ × ℂ) (σ : ℝ) (ξ : ℂ) :
    rescaledTransition P r ((q, σ), rescaledCoordinateDifference P r ((q, σ), ξ)) = ξ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have e := complexCoordinate_add_rescaledCoordinateDifference P h hr q σ ξ
  simp only [rescaledTransition] at e ⊢
  rw [e, h.complexCoordinateInv_complexCoordinate]
  simp only [discChart, h.complexCoordinate_complexCoordinateInv]
  field_simp
  ring

theorem discChart_injective (h : IsSmoothCoordinateInverse P) {r : ℝ} (hr : r ≠ 0) (q : ℝ × ℝ × ℂ) {ξ ξ' : ℂ}
    (e : discChart P r q ξ = discChart P r q ξ') : ξ = ξ' := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have e2 := congrArg (P.complexCoordinate q.2.1 P.baseBound) e
  simp only [discChart, h.complexCoordinate_complexCoordinateInv] at e2
  have e3 : (r : ℂ) * ξ = r * ξ' := by linear_combination e2
  exact mul_left_cancel₀ hr' e3

theorem discChart_apply_zero (h : IsSmoothCoordinateInverse P) (r : ℝ) (q : ℝ × ℝ × ℂ) : discChart P r q 0 = q.2.2 := by
  simp [discChart, h.complexCoordinateInv_complexCoordinate]

theorem latticePoint_sub (l : ℝ) (j k j' k' : ℤ) : rectangularLatticePoint l j k - rectangularLatticePoint l j' k' = rectangularLatticePoint l (j - j') (k - k') := by
  simp only [rectangularLatticePoint]; push_cast; ring

theorem eq_zero_of_norm_latticePoint_lt_one {l : ℝ} (hl : 1 ≤ l) {j k : ℤ} (h : ‖rectangularLatticePoint l j k‖ < 1) : j = 0 ∧ k = 0 := by
  have hre : (rectangularLatticePoint l j k).re = j * l := by simp [rectangularLatticePoint]
  have him : (rectangularLatticePoint l j k).im = k * (2 * π) := by simp [rectangularLatticePoint]
  have h1 := Complex.abs_re_le_norm (rectangularLatticePoint l j k)
  have h2 := Complex.abs_im_le_norm (rectangularLatticePoint l j k)
  rw [hre] at h1; rw [him] at h2
  have hpi := Real.pi_gt_three
  constructor
  · by_contra hj
    have : (1:ℝ) ≤ |(j:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < l)] at h1
    nlinarith
  · by_contra hk
    have : (1:ℝ) ≤ |(k:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * π)] at h2
    nlinarith

def sliceEmbedding : ℝ × ℂ →L[ℝ] ParameterPoint := (ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℂ) ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)

theorem norm_sliceEmbedding_le_one : ‖sliceEmbedding‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  simp [sliceEmbedding, Prod.norm_def]

theorem base_add_sliceEmbedding_apply (q : ℝ × ℝ × ℂ) (p : ℝ × ℂ) : ((q, (0:ℝ)), (0:ℂ)) + sliceEmbedding p = ((q, p.1), p.2) := by
  rcases p with ⟨σ, ξ⟩
  simp [sliceEmbedding, Prod.map]

theorem pair_zero_add_inr_apply (y : (ℝ × ℝ × ℂ) × ℝ) (ξ : ℂ) :
    (y, (0:ℂ)) + ContinuousLinearMap.inr ℝ ((ℝ × ℝ × ℂ) × ℝ) ℂ ξ = (y, ξ) := by
  simp

theorem jetBoundedOn_mono {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {C C' : ℝ} {S : Set E} {f : E → A} (h : JetBoundedOn k C S f) (hC : C ≤ C') :
    JetBoundedOn k C' S f := fun x hx => ⟨(h x hx).1, fun j hj => ((h x hx).2 j hj).trans hC⟩

end CompactRegionDiscCharts
end MonopoleEquations
