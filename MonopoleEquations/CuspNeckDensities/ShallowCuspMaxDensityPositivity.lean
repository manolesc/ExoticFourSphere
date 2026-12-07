import MonopoleEquations.CuspNeckDensities.ShearedCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem PositivityHypotheses.traceSecondDeriv_cuspMaxDensity_pos_of_cuspDepth_lt (H : PositivityHypotheses P) {t τ B : ℝ} (hD : P.IsOccurringParam τ B) {x : ℂ} (hx : x ∈ P.densityDomain t) (hτ : 1 < τ)
    (hbe : P.cuspDepthOfData x < P.cuspDepthThreshold) : 0 < traceSecondDeriv (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) (P.complexCoordinate τ B x) := by
  have hB' : P.baseBound - 1 < B := by linarith [hD.1]
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := H.complexCoordinateInv_inverse_and_contDiff (τ := τ) hB'
  have hc : Tendsto (complexCoordinateInv P τ B) (𝓝 (P.complexCoordinate τ B x)) (𝓝 x) := by
    have := h3.continuous.tendsto (P.complexCoordinate τ B x); rwa [h2] at this
  have hU0 : ∀ᶠ y in 𝓝 x, P.cuspMaxDensity t τ B y = P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B y) := by
    filter_upwards [(H.continuousAt_cuspDepth hx.1).eventually (gt_mem_nhds hbe)] with y hy
    simp only [LengthIndependentData.cuspMaxDensity, if_neg (not_lt.2 hy.le)]
  have hF : (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) =ᶠ[𝓝 (P.complexCoordinate τ B x)]
      fun z => P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B (complexCoordinateInv P τ B z)) := hc.eventually hU0
  have hpole := (H.coordinateFamilySpec.mem_offPunctures_iff_mem_latticeBumpSumDomain τ B hB' x).1 hx.1
  have hpos := H.gluedDensityPos τ B hD _ hpole
  have hZX := H.complexCoordinate_eq_add_verticalShift hτ0 hB' x
  rw [(H.sumSecondDerivProperties.traceSecondDeriv_congr_of_eventuallyEq hF).1]
  have ns : (∀ᶠ y in 𝓝 x, verticalShift P τ y = verticalShift P τ x) →
      0 < traceSecondDeriv (fun z => P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B (complexCoordinateInv P τ B z))) (P.complexCoordinate τ B x) := by
    intro hph
    have htr := H.eventually_deformedCoordinateAtBaseModulus_inv_eq_sub hτ0 hB' hph
    have hG : (fun z => P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B (complexCoordinateInv P τ B z))) =ᶠ[𝓝 (P.complexCoordinate τ B x)]
        fun z => P.latticeNeckDensity τ B (z + (-((verticalShift P τ x : ℂ) * I))) := by
      filter_upwards [htr] with z hz; rw [hz, sub_eq_add_neg]
    rw [(H.sumSecondDerivProperties.traceSecondDeriv_congr_of_eventuallyEq hG).1, traceSecondDeriv_comp_add_const, hZX, add_neg_cancel_right]
    exact hpos
  rcases le_or_gt τ 5 with h5 | h5
  · exact ns (Eventually.of_forall fun y => by rw [verticalShift_eq_zero_of_le h5, verticalShift_eq_zero_of_le h5])
  have hP0 := H.le_halfBaseModulus
  rcases exists_mem_Ioo_or_exists_abs_sub_mul_le (u := (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re) (s0 := P.basePuncture) (by linarith) H.basePuncture_pos_and_le_exp.1.le with
    ⟨j, hj1, hj2⟩ | ⟨j, hj⟩
  · exact ns (H.verticalShift_eventually_eq_of_mem_Ioo (by linarith) j hj1 hj2)
  have hb : smoothStep (τ - 4) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hσ : smoothStep (τ - 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hmid := H.re_deformedCoordinateAtBaseModulus_of_abs_sub_le h5.le hD j hj
  have hBpos : 0 < B := by have := hD.1; have := H.isAdmissible.ten_mul_radius_le_stretchThreshold; have := H.bumpRadius_pos; linarith
  have hs0' : P.basePuncture ≤ P.halfBaseModulus := by have := H.basePuncture_le; linarith
  set SR : Set ℂ := {w : ℂ | |w.re - j * P.neckPeriod τ B| < B / 2 - P.bumpRadius} with hSR
  have hSRo : IsOpen SR := isOpen_lt (by fun_prop) continuous_const
  have hUgK : ∀ w ∈ SR, P.latticeNeckDensity τ B w = smoothStep (τ - 3) * periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (w.re - P.neckPeriod τ B / 2) + P.massConst := by
    intro w hw
    simp only [LengthIndependentData.latticeNeckDensity, (latticeBumpSum_eq_zero_of_abs_re_sub_neckPeriod_lt P H.latticeBumpSumProperties H.isAdmissible hb hσ H.basePuncture_pos_and_le_exp.1 hs0' hBpos j w hw).2, zero_add]
  have hReZ : ∀ y, (P.complexCoordinate τ B y).re = (P.deformedCoordinateAtBaseModulus τ B y).re := fun y => by rw [H.complexCoordinate_eq_add_verticalShift hτ0 hB' y]; simp
  have hX0SR : P.deformedCoordinateAtBaseModulus τ B x ∈ SR := by simp only [hSR, Set.mem_setOf_eq]; linarith
  have hZSR : P.complexCoordinate τ B x ∈ SR := by simp only [hSR, Set.mem_setOf_eq]; rw [hReZ]; linarith
  have hG : (fun z => P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B (complexCoordinateInv P τ B z))) =ᶠ[𝓝 (P.complexCoordinate τ B x)] P.latticeNeckDensity τ B := by
    filter_upwards [hSRo.mem_nhds hZSR] with z hz
    have hre : (P.deformedCoordinateAtBaseModulus τ B (complexCoordinateInv P τ B z)).re = z.re := by rw [← hReZ, h1]
    have hz' : P.deformedCoordinateAtBaseModulus τ B (complexCoordinateInv P τ B z) ∈ SR := by simp only [hSR, Set.mem_setOf_eq]; rw [hre]; exact hz
    rw [hUgK _ hz', hUgK _ hz, hre]
  rw [(H.sumSecondDerivProperties.traceSecondDeriv_congr_of_eventuallyEq hG).1]
  have hG2 : P.latticeNeckDensity τ B =ᶠ[𝓝 (P.deformedCoordinateAtBaseModulus τ B x)] fun w => P.latticeNeckDensity τ B (w + (verticalShift P τ x : ℂ) * I) := by
    filter_upwards [hSRo.mem_nhds hX0SR] with w hw
    have hre : (w + (verticalShift P τ x : ℂ) * I).re = w.re := by simp
    have hw' : w + (verticalShift P τ x : ℂ) * I ∈ SR := by simp only [hSR, Set.mem_setOf_eq]; rw [hre]; exact hw
    rw [hUgK _ hw, hUgK _ hw', hre]
  have := (H.sumSecondDerivProperties.traceSecondDeriv_congr_of_eventuallyEq hG2).1
  rw [traceSecondDeriv_comp_add_const, ← hZX] at this
  rw [← this]; exact hpos

end MonopoleEquations.DensityPositivity
