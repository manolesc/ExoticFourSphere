import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolarRotationInner
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem inner_couplingScale_inv_sqrt (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, 0 < t f) (ξ η : GaugeAlgebra) :
    ⟪InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(t f))⁻¹) ξ, InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(t f))⁻¹) η⟫ = couplingWeightedInner t ξ η := by
  rw [couplingWeightedInner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h := ht α.factor
  have hs : √(t α.factor) * √(t α.factor) = t α.factor := Real.mul_self_sqrt h.le
  have hs0 : √(t α.factor) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  simp only [InfinitesimalGaugeAlgebra.couplingScale_apply, RCLike.inner_apply, conj_trivial]
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

theorem couplingWeightedInner_comm (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ η = couplingWeightedInner t η ξ := by
  simp only [couplingWeightedInner, mul_comm]

theorem couplingWeightedInner_self_nonneg (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, 0 < t f) (ξ : GaugeAlgebra) : 0 ≤ couplingWeightedInner t ξ ξ :=
  Finset.sum_nonneg fun α _ => div_nonneg (mul_self_nonneg _) (ht _).le

theorem torusExp_zero (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [torusExp, quaternionExpJ] <;> ext <;> simp

theorem star_torusExp_neg (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (θ : ℝ) : star (torusExp y (-θ)) = torusExp y θ := by
  have hu := hA.2.2.2.2.2.2.2.2.2.1 y (-θ)
  have hadd := hA.2.2.2.2.2.2.2.2.2.2.1 y (-θ) θ
  rw [neg_add_cancel, torusExp_zero] at hadd
  calc star (torusExp y (-θ)) = star (torusExp y (-θ)) * (torusExp y (-θ) * torusExp y θ) := by rw [← hadd, mul_one]
    _ = torusExp y θ := by rw [← mul_assoc, hu.1, one_mul]

theorem torusExp_mul_toGaugeAlgebra_comm (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (θ : ℝ) :
    torusExp y θ * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ := by
  have hd := hA.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadd := hA.2.2.2.2.2.2.2.2.2.2.1
  have h1 : HasDerivAt (fun h : ℝ => torusExp y (θ + h)) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) 0 := by
    have := (hd y (θ + 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ)
    rw [add_zero, one_smul] at this
    exact this
  have h2 : HasDerivAt (fun h : ℝ => torusExp y (θ + h)) (torusExp y θ * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) 0 := by
    have := ((hd y 0).const_mul (torusExp y θ))
    rw [torusExp_zero, mul_one] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
    exact hadd y θ h
  exact h2.unique h1

theorem fderiv_adjointAction_of_commute (g : GaugeAmbientAlgebra 2 2) (Y ξ : GaugeAlgebra) (hc : g * InfinitesimalGaugeAlgebra.toGaugeAlgebra Y = InfinitesimalGaugeAlgebra.toGaugeAlgebra Y * g) :
    fderiv ℝ (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra 2 2 → GaugeAlgebra →L[ℝ] GaugeAlgebra) g (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra Y * g)) ξ = -InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.bracket Y ξ) := by
  rw [GaugeAlgebraBracketFormulas.fderiv_adjointAction_apply, GaugeAlgebraBracketFormulas.adjointAction_def, ← map_neg]
  congr 1
  have hs : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra Y) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra Y := InfinitesimalGaugeAlgebra.star_toGaugeAlgebra Y
  have hc' : InfinitesimalGaugeAlgebra.toGaugeAlgebra Y * star g = star g * InfinitesimalGaugeAlgebra.toGaugeAlgebra Y := by
    have := congrArg star hc
    simp only [star_mul, hs, neg_mul, mul_neg, neg_inj] at this
    exact this
  rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket, star_neg, star_mul, hs, mul_sub, sub_mul, ← mul_assoc g (InfinitesimalGaugeAlgebra.toGaugeAlgebra Y), hc,
    ← mul_assoc g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra Y),
    mul_assoc (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra Y), hc']
  noncomm_ring

end PolarRotationInner
end MonopoleEquations
