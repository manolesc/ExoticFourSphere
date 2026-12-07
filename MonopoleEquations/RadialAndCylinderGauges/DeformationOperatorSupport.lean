import MonopoleEquations.RadialAndCylinderGauges.DeformationOperatorContinuity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace DeformationCoercivity
open PlanarFieldEquations

theorem derivAlongReal_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] : derivAlongReal (0 : ℂ → A) = 0 := by
  funext z; simp [derivAlongReal]

theorem derivAlongImag_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] : derivAlongImag (0 : ℂ → A) = 0 := by
  funext z; simp [derivAlongImag]

theorem deformationFirstOrderPart_zero [Fact LinearizationCoordFormulas] (hm : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ) {c : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (z : ℂ) :
    deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z = 0 := by
  have F := (Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hm (fun _ => 1) c 0 z (Set.mem_univ z) (differentiableAt_of_contDiff hc z)
    (differentiableAt_const _)
  have e1 : potentialRe hyperbolicPlaneProductMetric (0 : ℂ → FieldSpace) = 0 := by funext x; simp [potentialRe]
  have e2 : potentialIm hyperbolicPlaneProductMetric (0 : ℂ → FieldSpace) = 0 := by funext x; simp [potentialIm]
  have e3 : firstFiberPotential (0 : ℂ → FieldSpace) = 0 := by funext x; simp [firstFiberPotential]
  have e4 : secondFiberPotential (0 : ℂ → FieldSpace) = 0 := by funext x; simp [secondFiberPotential]
  have e5 : spinorField (0 : ℂ → FieldSpace) = 0 := by funext x; simp [spinorField]
  have h0 : (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).fst.fst = 0 := by
    have := F.2.2.1
    simpa [exp_two_mul_logConformalFactor_eq_one, e1, e2, e3, e4, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal_zero, derivAlongImag_zero] using this
  have h11 : (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).fst.snd 1 = 0 := by
    have := F.2.2.2.1
    simpa [exp_two_mul_logConformalFactor_eq_one, e1, e2, e3, e4, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal_zero, derivAlongImag_zero] using this
  have h10 : (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).fst.snd 0 = 0 := by
    have := F.2.2.2.2.1
    simpa [exp_logConformalFactor_hyperbolicPlaneProductMetric, e1, e2, e3, e4, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal_zero, derivAlongImag_zero] using this
  have h12 : (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).fst.snd 2 = 0 := by
    have := F.2.2.2.2.2.1
    simpa [exp_logConformalFactor_hyperbolicPlaneProductMetric, e1, e2, e3, e4, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal_zero, derivAlongImag_zero] using this
  have h2 : (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).snd = 0 := by
    have := F.2.2.2.2.2.2.1
    simpa [exp_logConformalFactor_hyperbolicPlaneProductMetric, e5, e3, e4, scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, derivAlongReal_zero, derivAlongImag_zero] using this
  have h1 : (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).fst.snd = 0 := by
    refine PiLp.ext fun a => ?_
    fin_cases a
    exacts [h10, h11, h12]
  have e : deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z = WithLp.toLp 2 (WithLp.toLp 2 ((deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).fst.fst, (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).fst.snd),
    (deformationFirstOrderPart hyperbolicPlaneProductMetric c 0 z).snd) := rfl
  rw [e, h0, h1, h2]; rfl

theorem deformationMassPart_zero (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) : deformationMassPart t Φ 0 = 0 := by
  have h1 : bifundamentalDoubletFirstRep.infinitesimalActionDual Φ 0 = 0 := by refine PiLp.ext fun α => ?_; simp [QuaternionicRepresentation.infinitesimalActionDual]
  have h2 : bifundamentalDoubletFirstRep.scaledMomentMap t Φ 0 = 0 := by refine PiLp.ext fun a => ?_; simp [QuaternionicRepresentation.scaledMomentMap]
  simp only [deformationMassPart, h1, h2, WithLp.zero_fst, WithLp.zero_snd, PiLp.zero_apply, map_zero,
    ContinuousLinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
  rfl

theorem sq_norm_linearized_add_sq_norm_gauge_eq_zero_of_not_mem_tsupport [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] (hm : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ) (t : GaugeFactor 2 2 → ℝ) {v : ℂ → FieldSpace} {z : ℂ}
    (hz : z ∉ tsupport v) : ‖linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed v z‖ ^ 2 + ‖gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed v z‖ ^ 2 = 0 := by
  have hS := (Fact.out : SeedReferenceProperties)
  have hev : ∀ᶠ x in 𝓝 z, v x = (0 : ℂ → FieldSpace) x := notMem_tsupport_iff_eventuallyEq.mp hz
  have hloc := (hS.2.2.2.2.2.2 hyperbolicPlaneProductMetric hyperbolicPlaneProductMetric hyperbolicProductSeed hyperbolicProductSeed z (Eventually.of_forall fun _ => ⟨rfl, rfl, rfl, rfl⟩)).2.2.2
    t v 0 hev
  rw [hloc.1, hloc.2, norm_sq_add_norm_sq_eq_norm_sq_toLp]
  have F := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hm t hyperbolicProductSeed 0 z (Set.mem_univ z) (differentiableAt_of_contDiff hS.1 z)
    (differentiableAt_const _)).2.1
  rw [F, deformationFirstOrderPart_zero hm hS.1 z]
  simp [deformationMassPart_zero]

theorem contDiff_linearizedSpinorCurrent {c v : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (j : Fin 4) :
    ContDiff ℝ ∞ (linearizedSpinorCurrent c v j) := by
  unfold linearizedSpinorCurrent
  refine ContDiff.inner ℝ ((bifundamentalDoubletFirstRep.symbol j).contDiff.comp (contDiff_snd_of_contDiff hv)) ?_
  refine ContDiff.sum fun i _ => ?_
  exact (bifundamentalDoubletFirstRep.symbol i).contDiff.comp ((infinitesimalRepresentation.contDiff.comp (contDiff_fst_apply hv i)).clm_apply (contDiff_snd_of_contDiff hc))

theorem linearizedSpinorCurrent_eq_zero_of_eq_zero {c v : ℂ → FieldSpace} (j : Fin 4) (z : ℂ) (hz : v z = 0) : linearizedSpinorCurrent c v j z = 0 := by
  simp [linearizedSpinorCurrent, hz]

theorem contDiff_fiberWarpProduct : ContDiff ℝ ∞ hyperbolicPlaneProductMetric.fiberWarpProduct := by
  show ContDiff ℝ ∞ fun z : ℂ => Real.cosh z.re * Real.cosh z.im
  exact (Real.contDiff_cosh.comp contDiff_re).mul (Real.contDiff_cosh.comp contDiff_im)

theorem contDiff_warp_mul_exp_mul_linearizedSpinorCurrent {c v : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (j : Fin 4) :
    ContDiff ℝ ∞ (fun y => hyperbolicPlaneProductMetric.fiberWarpProduct y * Real.exp (hyperbolicPlaneProductMetric.logConformalFactor y) * linearizedSpinorCurrent c v j y) := by
  have : (fun y => hyperbolicPlaneProductMetric.fiberWarpProduct y * Real.exp (hyperbolicPlaneProductMetric.logConformalFactor y) * linearizedSpinorCurrent c v j y) = fun y => hyperbolicPlaneProductMetric.fiberWarpProduct y * linearizedSpinorCurrent c v j y := by
    funext y; simp [exp_logConformalFactor_hyperbolicPlaneProductMetric]
  rw [this]; exact contDiff_fiberWarpProduct.mul (contDiff_linearizedSpinorCurrent hc hv j)

theorem hasCompactSupport_warp_mul_exp_mul_linearizedSpinorCurrent {c v : ℂ → FieldSpace} (hv : HasCompactSupport v) (j : Fin 4) :
    HasCompactSupport (fun y => hyperbolicPlaneProductMetric.fiberWarpProduct y * Real.exp (hyperbolicPlaneProductMetric.logConformalFactor y) * linearizedSpinorCurrent c v j y) := by
  refine hv.mono fun z hz => ?_
  intro h0
  exact hz (by simp [linearizedSpinorCurrent_eq_zero_of_eq_zero j z h0])

end DeformationCoercivity
end MonopoleEquations
