import MonopoleEquations.APrioriEstimates.InfinitesimalActionNormBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PerturbedConnectionInequality

theorem scaledMomentMap_apply (v w : RepresentationSpace) (b : Fin 3) :
    bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w b = InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b v w) := rfl

theorem infinitesimalAction_add_quaternionMul_basePoint_add {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)} {Am : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m : ℝ}
    (hS : SeedCoordinates η Am m) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (firstRepBasePointAtOne + v) + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (firstRepBasePointAtOne + v) = bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit v + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v := by
  rw [map_add, map_add]
  calc _ = (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) firstRepBasePointAtOne + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit firstRepBasePointAtOne) + (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit v + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v) := by
        abel
    _ = _ := by rw [hS.reducedConnection_seed_eq_zero, zero_add]

theorem le_inner_momentMap_quadratic_remainder (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {v : RepresentationSpace} (hv1 : ‖v‖ ≤ 1) (a : Fin 3) :
    2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v), bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v⟫ - momentMapBoundConstant * ‖v‖ ^ 3 ≤
      ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a (firstRepBasePointAtOne + v) v,
        bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) a - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne a⟫ := by
  have hD : bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) a - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne a =
      InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ((2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap a v v) := by
    rw [scaledMomentMap_apply, scaledMomentMap_apply, ← map_sub]
    congr 1
    simp only [map_add, ContinuousLinearMap.add_apply]
    rw [hV.polarizedMomentMap_comm a v firstRepBasePointAtOne]
    module
  have hm : bifundamentalDoubletFirstRep.polarizedMomentMap a (firstRepBasePointAtOne + v) v = bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap a v v := by
    rw [map_add, ContinuousLinearMap.add_apply]
  rw [hD, hm]
  have hp := norm_polarizedMomentMap_le a firstRepBasePointAtOne v
  have hr := norm_polarizedMomentMap_le a v v
  have hexp : ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap a v v,
      InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ((2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap a v v)⟫ =
      2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v), bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v⟫ +
      (⟪bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v, InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a v v)⟫ +
        ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a v v, InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ((2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap a v v)⟫) := by
    rw [inner_add_left, map_add (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings) ((2 : ℝ) • _), inner_add_right, map_smul,
      inner_smul_right, real_inner_comm (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v))]
    ring
  rw [hexp]
  set P := ‖bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v‖
  set R := ‖bifundamentalDoubletFirstRep.polarizedMomentMap a v v‖
  have hP0 : 0 ≤ P := norm_nonneg _
  have hR0 : 0 ≤ R := norm_nonneg _
  have hT0 : 0 ≤ couplingScaleNorm := norm_nonneg _
  have hM0 : 0 ≤ polarizedMomentMapNormSum := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn0 : 0 ≤ ‖v‖ := norm_nonneg _
  have k1 : |⟪bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v, InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a v v)⟫| ≤ P * (couplingScaleNorm * R) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_couplingScale_le _) hP0)
  have k2 : |⟪bifundamentalDoubletFirstRep.polarizedMomentMap a v v, InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ((2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap a v v)⟫| ≤
      R * (couplingScaleNorm * (2 * P + R)) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ hR0)
    refine (norm_couplingScale_le _).trans (mul_le_mul_of_nonneg_left ?_ hT0)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
  have kP : P ≤ polarizedMomentMapNormSum * ‖firstRepBasePointAtOne‖ * ‖v‖ := hp
  have kR : R ≤ polarizedMomentMapNormSum * ‖v‖ * ‖v‖ := hr
  have kPR : P * R ≤ (polarizedMomentMapNormSum * ‖firstRepBasePointAtOne‖ * ‖v‖) * (polarizedMomentMapNormSum * ‖v‖ * ‖v‖) := mul_le_mul kP kR hR0 (by positivity)
  have kRR : R * R ≤ (polarizedMomentMapNormSum * ‖v‖ * ‖v‖) * (polarizedMomentMapNormSum * ‖v‖ * ‖v‖) := mul_le_mul kR kR hR0 (by positivity)
  have kv : ‖v‖ ^ 4 ≤ ‖v‖ ^ 3 := by
    have : ‖v‖ ^ 4 = ‖v‖ ^ 3 * ‖v‖ := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hv1
  have kE : couplingScaleNorm * (3 * (P * R) + R * R) ≤ momentMapBoundConstant * ‖v‖ ^ 3 := by
    have h3 : 3 * (P * R) + R * R ≤ polarizedMomentMapNormSum ^ 2 * (3 * ‖firstRepBasePointAtOne‖ + 1) * ‖v‖ ^ 3 := by
      have : polarizedMomentMapNormSum ^ 2 * ‖v‖ ^ 4 ≤ polarizedMomentMapNormSum ^ 2 * ‖v‖ ^ 3 := mul_le_mul_of_nonneg_left kv (by positivity)
      nlinarith
    calc couplingScaleNorm * (3 * (P * R) + R * R) ≤ couplingScaleNorm * (polarizedMomentMapNormSum ^ 2 * (3 * ‖firstRepBasePointAtOne‖ + 1) * ‖v‖ ^ 3) :=
          mul_le_mul_of_nonneg_left h3 hT0
      _ = momentMapBoundConstant * ‖v‖ ^ 3 := by simp only [momentMapBoundConstant]; ring
  have := abs_le.1 k1
  have := abs_le.1 k2
  nlinarith

theorem le_inner_quaternionMul_curvature_component {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)} {Am : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m : ℝ}
    (hS : SeedCoordinates η Am m) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {v : RepresentationSpace} (hv1 : ‖v‖ ≤ 1) {lam2 : ℝ} (hl : 0 ≤ lam2)
    (ph : SelfDualTensor ℝ) (F : SelfDualTensor RankTwoGaugeAlgebra)
    (hF : ∀ b, F b = ph b • diagonalImagUnit +
      lam2 • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) b - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b)) (a : Fin 3) :
    lam2 * (2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v), bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne v⟫ - momentMapBoundConstant * ‖v‖ ^ 3) -
      diagonalActionBoundConstant * ‖ph‖ * ‖v‖ ^ 2 ≤
    ⟪v, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) (bifundamentalDoubletFirstRep.infinitesimalAction (F a) (firstRepBasePointAtOne + v) + ph a • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (firstRepBasePointAtOne + v))⟫ := by
  have hX : bifundamentalDoubletFirstRep.infinitesimalAction (F a) (firstRepBasePointAtOne + v) + ph a • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (firstRepBasePointAtOne + v) =
      ph a • (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit v + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v) + lam2 • bifundamentalDoubletFirstRep.infinitesimalAction
        (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) a - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne a) (firstRepBasePointAtOne + v) := by
    rw [hF a, map_add bifundamentalDoubletFirstRep.infinitesimalAction (ph a • diagonalImagUnit), ContinuousLinearMap.add_apply,
      map_smul bifundamentalDoubletFirstRep.infinitesimalAction (ph a) diagonalImagUnit, map_smul bifundamentalDoubletFirstRep.infinitesimalAction lam2, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, ← infinitesimalAction_add_quaternionMul_basePoint_add hS v]
    module
  rw [hX, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  have hq : ∀ w : RepresentationSpace, ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) w‖ = ‖w‖ := fun w => by rw [hV.norm_quaternionMul, norm_imaginaryUnits, one_mul]
  have hW : ‖bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit v + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v‖ ≤ diagonalActionBoundConstant * ‖v‖ := by
    calc _ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit v‖ + ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v‖ := norm_add_le _ _
      _ ≤ infinitesimalActionNorm * ‖diagonalImagUnit‖ * ‖v‖ + ‖v‖ := by
          rw [hV.norm_quaternionMul, norm_imaginaryUnits, one_mul]; gcongr; exact norm_infinitesimalAction_le _ _
      _ = diagonalActionBoundConstant * ‖v‖ := by simp only [diagonalActionBoundConstant]; ring
  have h1 : |ph a * ⟪v, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit v + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v)⟫| ≤
      diagonalActionBoundConstant * ‖ph‖ * ‖v‖ ^ 2 := by
    rw [abs_mul]
    have h0 := abs_real_inner_le_norm v (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit v + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v))
    rw [hq] at h0
    calc |ph a| * |⟪v, _⟫| ≤ ‖ph‖ * (‖v‖ * (diagonalActionBoundConstant * ‖v‖)) :=
          mul_le_mul (abs_apply_le_norm ph a) (h0.trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _)))
            (abs_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have h2 : ⟪v, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) (bifundamentalDoubletFirstRep.infinitesimalAction
        (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) a - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne a) (firstRepBasePointAtOne + v))⟫ =
      ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a (firstRepBasePointAtOne + v) v,
        bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) a - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne a⟫ := by
    rw [QuaternionicRepresentation.inner_polarizedMomentMap, real_inner_comm]
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left (le_inner_momentMap_quadratic_remainder hV hv1 a) hl
  have := abs_le.1 h1
  linarith

theorem le_inner_sum_quaternionMul_curvature {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)} {Am : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m : ℝ}
    (hS : SeedCoordinates η Am m) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {v : RepresentationSpace} (hv : v ∈ normalSlice) (hv1 : ‖v‖ ≤ 1) {lam2 : ℝ}
    (hl : 0 ≤ lam2) (ph : SelfDualTensor ℝ) (F : SelfDualTensor RankTwoGaugeAlgebra)
    (hF : ∀ b, F b = ph b • diagonalImagUnit +
      lam2 • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) b - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b)) :
    lam2 * (2 * m * ‖v‖ ^ 2 - 3 * momentMapBoundConstant * ‖v‖ ^ 3) - 3 * diagonalActionBoundConstant * ‖ph‖ * ‖v‖ ^ 2 ≤
    ⟪v, ∑ a, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) (bifundamentalDoubletFirstRep.infinitesimalAction (F a) (firstRepBasePointAtOne + v) + ph a • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (firstRepBasePointAtOne + v))⟫ := by
  rw [inner_sum, Fin.sum_univ_three]
  have t0 := le_inner_quaternionMul_curvature_component hS hV hv1 hl ph F hF 0
  have t1 := le_inner_quaternionMul_curvature_component hS hV hv1 hl ph F hF 1
  have t2 := le_inner_quaternionMul_curvature_component hS hV hv1 hl ph F hF 2
  have hp := hS.sq_norm_le_sum_inner_polarizedMomentMap v hv
  rw [Fin.sum_univ_three] at hp
  have := mul_le_mul_of_nonneg_left hp hl
  nlinarith

end PerturbedConnectionInequality
end MonopoleEquations
