import MonopoleEquations.CuspNeckDensities.CuspMaxDensityPositivity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem PositivityHypotheses.traceSecondDerivDensityPos (H : PositivityHypotheses P) : P.TraceSecondDerivDensityPos := by
  intro t τ B ht hD x hx
  have hB' : P.baseBound - 1 < B := by linarith [hD.1]
  obtain ⟨h1, h2, h3, h4⟩ := H.complexCoordinateInv_inverse_and_contDiff (τ := τ) hB'
  have hUt : P.densityInComplexCoordinate t τ B = fun z => P.density t τ B (complexCoordinateInv P τ B z) := rfl
  have hUs : IsSmoothNear (P.densityInComplexCoordinate t τ B) (P.complexCoordinate τ B x) := by
    have := H.isSmoothNear_density (τ := τ) ht hB' hx
    rw [hUt]
    exact SmoothAt.comp (f := P.density t τ B) (u := complexCoordinateInv P τ B) (by rw [h2]; exact this)
      (Eventually.of_forall fun _ => h3.contDiffAt)
  have hl10 : (10 : ℝ) < P.rampedModulus τ := by linarith [(H.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1, H.le_baseModulus]
  have hUA : τ ≤ 2 → 0 < traceSecondDeriv (initialDensity P.constants (P.rampedModulus τ) t) (P.complexCoordinate τ B x) ∧ IsSmoothNear (initialDensity P.constants (P.rampedModulus τ) t) (P.complexCoordinate τ B x) := by
    intro hτ2
    have hZx : P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) 1 x := (H.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ B hB' x).1 hτ2
    have hS : P.complexCoordinate τ B x ∈ offPunctures (P.rampedModulus τ) := by
      rw [hZx]; exact ((H.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint (P.rampedModulus τ) 1 hl10 x 0 0).2.2.2.2.2.1).2 hx.1
    have hbeW : cuspDepth P.constants (P.rampedModulus τ) (P.complexCoordinate τ B x) = P.cuspDepthOfData x := by rw [hZx]; exact (H.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate _ 1 hl10 x).2.2
    have ht1 : |t| * (P.constants.lengthOffset + cuspDepth P.constants (P.rampedModulus τ) (P.complexCoordinate τ B x)) < 1 := by rw [hbeW]; exact hx.2
    refine ⟨H.traceSecondDerivInitialDensityPos t (P.rampedModulus τ) ht (H.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1 _ hS ?_, ?_⟩
    · rw [abs_of_nonneg ht.1] at ht1; exact ht1
    · have hq : ((P.rampedModulus τ, t, P.complexCoordinate τ B x) : ℝ × ℝ × ℂ) ∈ {q : ℝ × ℝ × ℂ | P.baseModulus / 2 < q.1 ∧ q.2.2 ∈ offPunctures q.1 ∧
          |q.2.1| * (P.constants.lengthOffset + cuspDepth P.constants q.1 q.2.2) < 1} :=
        ⟨by linarith [(H.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1, H.le_baseModulus], hS, ht1⟩
      have := isSmoothNear_of_contDiffOn H.initialDensityProperties.isOpen_initialDensity_domain H.initialDensityProperties.contDiffOn_initialDensity hq
      exact SmoothAt.comp (f := fun q : ℝ × ℝ × ℂ => initialDensity P.constants q.1 q.2.1 q.2.2)
        (u := fun z : ℂ => ((P.rampedModulus τ, t, z) : ℝ × ℝ × ℂ)) this (Eventually.of_forall fun _ => by fun_prop)
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have hy : smoothStep (τ - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hZ : ∀ z, P.twistedCoordinate (P.rampedModulus τ) 1 (complexCoordinateInv P τ B z) = z := fun z => by
      rw [← (H.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ B hB' _).1 (by linarith), h1]
    have hfun : P.densityInComplexCoordinate t τ B = initialDensity P.constants (P.rampedModulus τ) t := by
      funext z; rw [hUt]; simp only [LengthIndependentData.density, hy, hZ]; ring
    rw [hfun]; exact (hUA (by linarith)).1
  have hFpos : IsSmoothNear (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) (P.complexCoordinate τ B x) →
      0 < traceSecondDeriv (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) (P.complexCoordinate τ B x) := fun hFs => by
    rcases lt_or_ge (P.cuspDepthOfData x) P.cuspDepthThreshold with h | h
    · exact H.traceSecondDeriv_cuspMaxDensity_pos_of_cuspDepth_lt hD hx hτ1 h
    · exact H.traceSecondDeriv_cuspMaxDensity_comp_pos ht hD hx hτ1 h hFs
  rcases le_or_gt 2 τ with hτ2 | hτ2
  · have hy : smoothStep (τ - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hfun : P.densityInComplexCoordinate t τ B = fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z) := by
      funext z; rw [hUt]; simp only [LengthIndependentData.density, hy]; ring
    rw [hfun] at hUs ⊢; exact hFpos hUs
  · obtain ⟨hUAp, hUAs⟩ := hUA hτ2.le
    have hZ : ∀ z, P.twistedCoordinate (P.rampedModulus τ) 1 (complexCoordinateInv P τ B z) = z := fun z => by
      rw [← (H.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ B hB' _).1 hτ2.le, h1]
    set y := smoothStep (τ - 1) with hydef
    have hy0 : 0 < y := Real.smoothTransition.pos_of_pos (by linarith)
    have hy1 : y ≤ 1 := Real.smoothTransition.le_one _
    have hfun : P.densityInComplexCoordinate t τ B = fun z => (1 - y) * initialDensity P.constants (P.rampedModulus τ) t z + y * P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z) := by
      funext z; rw [hUt]; simp only [LengthIndependentData.density, hZ, hydef]
    have hF : (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) = fun z => y⁻¹ * (P.densityInComplexCoordinate t τ B z - (1 - y) * initialDensity P.constants (P.rampedModulus τ) t z) := by
      funext z; rw [hfun]; field_simp; ring
    have hFs : IsSmoothNear (fun z => P.cuspMaxDensity t τ B (complexCoordinateInv P τ B z)) (P.complexCoordinate τ B x) := by
      rw [hF]
      exact SmoothAt.mul (isSmoothNear_const _ _) (SmoothAt.sub hUs (SmoothAt.mul (isSmoothNear_const _ _) hUAs))
    have hp := hFpos hFs
    rw [hfun, (H.sumSecondDerivProperties.traceSecondDeriv_add_sub (SmoothAt.mul (isSmoothNear_const _ _) hUAs) (SmoothAt.mul (isSmoothNear_const _ _) hFs)).1,
      H.sumSecondDerivProperties.traceSecondDeriv_const_mul _ hUAs, H.sumSecondDerivProperties.traceSecondDeriv_const_mul _ hFs]
    have : 0 ≤ 1 - y := by linarith
    nlinarith

end MonopoleEquations.DensityPositivity
