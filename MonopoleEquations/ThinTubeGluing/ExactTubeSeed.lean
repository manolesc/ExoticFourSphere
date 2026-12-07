import MonopoleEquations.ThinTubeGluing.QuarterTwistCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricOutsideDisc
open PlanarFieldEquations

theorem seedPotential_const_eq_hyperbolicProductSeed_fst [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] {x : RealFourSpace} (hx : planeComplexCoord x ∈ outsideUnitDisc) (f₀ : ℝ) :
    seedPotential (warpedMetric 0).orthonormalFrame (fun _ => f₀) x = (hyperbolicProductSeed (planeComplexCoord x)).fst := by
  simp only [seedPotential, quarterComplexGradient_const, connectionFormICoeff_warpedMetric_zero_eq hx, hyperbolicProductSeed]
  ext i : 1
  fin_cases i <;> simp [diagonalImagUnit, diagonalBasisSum]

theorem fieldEquations_hyperbolicProductSeed_eq_zero [Fact SeedReferenceProperties] {x : RealFourSpace} (hx : planeComplexCoord x ∈ outsideUnitDisc) : fieldEquations firstRepCouplings (warpedMetric 0) hyperbolicProductSeed (planeComplexCoord x) = 0 := by
  have h := (((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 (warpedMetric 0) hyperbolicPlaneProductMetric hyperbolicProductSeed hyperbolicProductSeed (planeComplexCoord x)
    ((warpedMetric_zero_eventuallyEq hx).mono fun w hw => ⟨hw.1, hw.2.1, hw.2.2, rfl⟩)).1 firstRepCouplings).1
  rw [h]
  exact ((Fact.out : SeedReferenceProperties).2.2.2.2.1 1 3 (planeComplexCoord x)).1

end WarpedMetricOutsideDisc
open WarpedMetricOutsideDisc PlanarFieldEquations

theorem exactTubeSeedProperties_holds [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] : ExactTubeSeedProperties := by
  intro x hx
  have hx' : planeComplexCoord x ∈ outsideUnitDisc := hx
  exact ⟨connectionFormJKPart_warpedMetric_zero_eq_zero hx', fun f₀ => ⟨quarterTwistSelfDualCurvature_eq_unitSelfDualI hx' f₀, congrFun (quarterComplexGradient_const _ _) x, seedPotential_const_eq_hyperbolicProductSeed_fst hx' f₀⟩, fieldEquations_hyperbolicProductSeed_eq_zero hx'⟩

instance instFactExactTubeSeedProperties [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] :
    Fact ExactTubeSeedProperties := ⟨exactTubeSeedProperties_holds⟩

end MonopoleEquations
