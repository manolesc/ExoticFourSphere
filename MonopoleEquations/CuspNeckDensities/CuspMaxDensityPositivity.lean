import MonopoleEquations.CuspNeckDensities.CuspDensityPositivity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem PositivityHypotheses.traceSecondDeriv_cuspMaxDensity_comp_pos (H : PositivityHypotheses P) {t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B) {x : ℂ} (hx : x ∈ P.densityDomain t)
    (hτ : 1 < τ) (hbe : P.cuspDepthThreshold ≤ P.cuspDepthOfData x) (hFs : IsSmoothNear (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) (P.complexCoordinate τ B x)) :
    0 < traceSecondDeriv (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) (P.complexCoordinate τ B x) := by
  have hB' : P.baseBound - 1 < B := by linarith [hD.1]
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := H.complexCoordinateInv_inverse_and_contDiff (τ := τ) hB'
  have hc : Tendsto (complexCoordinateInv P τ B) (𝓝 (P.complexCoordinate τ B x)) (𝓝 x) := by
    have := h3.continuous.tendsto (P.complexCoordinate τ B x); rwa [h2] at this
  have hbs := H.initialDepth_add_twelve_le_cuspDepthThreshold
  have hs1 := H.isAdmissible.twenty_le_initialDepth
  have hbe0 : P.cuspDepthOfData x ≠ 0 := by intro h; linarith
  have hph : ∀ᶠ y in 𝓝 x, verticalShift P τ y = verticalShift P τ x := by
    rcases le_or_gt τ 5 with h5 | h5
    · exact Eventually.of_forall fun y => by rw [verticalShift_eq_zero_of_le h5, verticalShift_eq_zero_of_le h5]
    · obtain ⟨j, hj1, hj2⟩ := H.exists_int_re_shearedCoordinate_mem_strip (τ := τ) (by linarith) hx.1 hbe0
      exact H.verticalShift_eventually_eq_of_mem_Ioo (by linarith) j hj1 hj2
  have htr := H.eventually_deformedCoordinateAtBaseModulus_inv_eq_sub hτ0 hB' hph
  obtain ⟨D, hDev⟩ := H.eventually_latticeReduce_twistedCoordinate_eq (τ := τ) hB' hx.1 hbe0
  have hZX := H.complexCoordinate_eq_add_verticalShift hτ0 hB' x
  have hw0 : P.complexCoordinate τ B x + (-((verticalShift P τ x : ℂ) * I) - D) = latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x) := by
    rw [hDev.self_of_nhds, hZX]; ring
  have hx0 : P.complexCoordinate τ B x + -((verticalShift P τ x : ℂ) * I) = P.deformedCoordinateAtBaseModulus τ B x := by rw [hZX]; ring
  obtain ⟨hUcs, hUcp⟩ := H.cuspDensity_smooth_and_traceSecondDeriv_pos (τ := τ) ht hx hbe
  have hpole := (H.coordinateFamilySpec.mem_offPunctures_iff_mem_latticeBumpSumDomain τ B hB' x).1 hx.1
  have hUgp := H.gluedDensityPos τ B hD _ hpole
  have hUgs := H.isSmoothNear_latticeNeckDensity hD hpole
  have hA1 : IsSmoothNear (fun z => cuspDensity P.constants P.baseModulus t (z + (-((verticalShift P τ x : ℂ) * I) - D))) (P.complexCoordinate τ B x) :=
    isSmoothNear_comp_add_const (by rw [hw0]; exact hUcs)
  have hA2 : IsSmoothNear (fun z => P.latticeNeckDensity τ B (z + -((verticalShift P τ x : ℂ) * I))) (P.complexCoordinate τ B x) :=
    isSmoothNear_comp_add_const (by rw [hx0]; exact hUgs)
  have hA1p : 0 < traceSecondDeriv (fun z => cuspDensity P.constants P.baseModulus t (z + (-((verticalShift P τ x : ℂ) * I) - D))) (P.complexCoordinate τ B x) := by
    rw [traceSecondDeriv_comp_add_const, hw0]; exact hUcp
  have hA2p : 0 < traceSecondDeriv (fun z => P.latticeNeckDensity τ B (z + -((verticalShift P τ x : ℂ) * I))) (P.complexCoordinate τ B x) := by
    rw [traceSecondDeriv_comp_add_const, hx0]; exact hUgp
  have hrep : ∀ᶠ z in 𝓝 (P.complexCoordinate τ B x), P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z) =
      if P.cuspDepthThreshold < P.cuspDepthOfData (complexCoordinateInv P τ B z) then regularizedMax P.cutoff (cuspDensity P.constants P.baseModulus t (z + (-((verticalShift P τ x : ℂ) * I) - D)))
        (P.latticeNeckDensity τ B (z + -((verticalShift P τ x : ℂ) * I))) else P.latticeNeckDensity τ B (z + -((verticalShift P τ x : ℂ) * I)) := by
    filter_upwards [htr, hc.eventually hDev] with z hz hz2
    simp only [LengthIndependentData.cuspMaxDensity]
    rw [hz2, hz]
    have e1 : z - (verticalShift P τ x : ℂ) * I - D = z + (-((verticalShift P τ x : ℂ) * I) - D) := by ring
    have e2 : z - (verticalShift P τ x : ℂ) * I = z + -((verticalShift P τ x : ℂ) * I) := by ring
    rw [e1, e2]
  have hfr : ∃ᶠ z in 𝓝 (P.complexCoordinate τ B x), P.cuspDepthOfData (complexCoordinateInv P τ B z) ≠ P.cuspDepthThreshold := by
    intro hall
    apply H.not_eventually_cuspDepth_eq_threshold hx.1 hbe
    have hZc : Tendsto (P.complexCoordinate τ B) (𝓝 x) (𝓝 (P.complexCoordinate τ B x)) := h4.continuous.tendsto x
    filter_upwards [hZc.eventually hall] with y hy
    rw [h2] at hy; push Not at hy; exact hy
  have hSfev : ∀ᶠ z in 𝓝 (P.complexCoordinate τ B x), complexCoordinateInv P τ B z ∈ offPunctures P.baseModulus := hc.eventually (H.isOpen_offPunctures.mem_nhds hx.1)
  have hev : ∀ᶠ z in 𝓝 (P.complexCoordinate τ B x), P.cuspDepthOfData (complexCoordinateInv P τ B z) ≠ P.cuspDepthThreshold →
      min (traceSecondDeriv (fun z => cuspDensity P.constants P.baseModulus t (z + (-((verticalShift P τ x : ℂ) * I) - D))) z)
        (traceSecondDeriv (fun z => P.latticeNeckDensity τ B (z + -((verticalShift P τ x : ℂ) * I))) z) ≤
      traceSecondDeriv (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) z := by
    filter_upwards [hrep.eventually_nhds, Filter.Eventually.eventually_nhds hA1,
      Filter.Eventually.eventually_nhds hA2, hSfev] with z hrz hA1z hA2z hSz hne
    have hcz : ContinuousAt (fun z => P.cuspDepthOfData (complexCoordinateInv P τ B z)) z :=
      (H.continuousAt_cuspDepth hSz).comp h3.continuous.continuousAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hF : (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) =ᶠ[𝓝 z]
          fun z => P.latticeNeckDensity τ B (z + -((verticalShift P τ x : ℂ) * I)) := by
        filter_upwards [hrz, hcz.eventually (gt_mem_nhds hlt)] with w hw1 hw2
        rw [hw1, if_neg (not_lt.2 hw2.le)]
      rw [(H.sumSecondDerivProperties.traceSecondDeriv_congr_of_eventuallyEq hF).1]; exact min_le_right _ _
    · have hF : (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) =ᶠ[𝓝 z]
          fun w => regularizedMax P.cutoff (cuspDensity P.constants P.baseModulus t (w + (-((verticalShift P τ x : ℂ) * I) - D)))
            (P.latticeNeckDensity τ B (w + -((verticalShift P τ x : ℂ) * I))) := by
        filter_upwards [hrz, hcz.eventually (lt_mem_nhds hgt)] with w hw1 hw2
        rw [hw1, if_pos hw2]
      rw [(H.sumSecondDerivProperties.traceSecondDeriv_congr_of_eventuallyEq hF).1]
      exact (H.regularizedMaxSecondDerivSumGeMin.2 P.cutoff H.isAdmissible.isSmoothPositivePart (u := fun z => cuspDensity P.constants P.baseModulus t (z + (-((verticalShift P τ x : ℂ) * I) - D)))
        (v := fun z => P.latticeNeckDensity τ B (z + -((verticalShift P τ x : ℂ) * I))) hA1z hA2z).2
  have := min_traceSecondDeriv_le_of_frequently (continuousAt_traceSecondDeriv_of_isSmoothNear H.sumSecondDerivProperties hFs) (continuousAt_traceSecondDeriv_of_isSmoothNear H.sumSecondDerivProperties hA1) (continuousAt_traceSecondDeriv_of_isSmoothNear H.sumSecondDerivProperties hA2) _ hfr hev
  exact lt_of_lt_of_le (lt_min hA1p hA2p) this

end MonopoleEquations.DensityPositivity
