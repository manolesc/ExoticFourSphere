import MonopoleEquations.APrioriEstimates.NonlinearCurrentBoundConstants
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PerturbationNonlinearCurrent

theorem momentMap_basePoint_add (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hmu : ∀ b : Fin 3, b ≠ 0 → bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne = 0) (b : Fin 3) (hb : b ≠ 0)
    (φ : RepresentationSpace) : bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b = (2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ + bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ := by
  unfold QuaternionicRepresentation.momentMap
  simp only [map_add, ContinuousLinearMap.add_apply, hmu b hb]
  rw [hV.polarizedMomentMap_comm b φ firstRepBasePointAtOne]; module

theorem momentMap_basePoint_sub (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hmu : ∀ b : Fin 3, b ≠ 0 → bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne = 0) (b : Fin 3) (hb : b ≠ 0)
    (φ : RepresentationSpace) : bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne - φ) b = -((2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ) + bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ := by
  unfold QuaternionicRepresentation.momentMap
  simp only [map_sub, ContinuousLinearMap.sub_apply, hmu b hb]
  rw [hV.polarizedMomentMap_comm b φ firstRepBasePointAtOne]; module

theorem norm_polarizedMomentMap_basePoint_add_le (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hmu : ∀ b : Fin 3, b ≠ 0 → bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne = 0) (b : Fin 3) (hb : b ≠ 0)
    (φ : RepresentationSpace) (hφ : ‖φ‖ ≤ 1) : ‖bifundamentalDoubletFirstRep.polarizedMomentMap b (firstRepBasePointAtOne + φ) (firstRepBasePointAtOne + φ)‖ ≤ polarizedMomentMapNormSum * (2 * ‖firstRepBasePointAtOne‖ + 1) * ‖φ‖ := by
  have h := momentMap_basePoint_add hV hmu b hb φ
  unfold QuaternionicRepresentation.momentMap at h
  rw [h]
  have h1 := norm_polarizedMomentMap_le b hb firstRepBasePointAtOne φ
  have h2 := norm_polarizedMomentMap_le b hb φ φ
  have hC := polarizedMomentMapNormSum_nonneg
  have h3 : polarizedMomentMapNormSum * ‖φ‖ * ‖φ‖ ≤ polarizedMomentMapNormSum * ‖φ‖ := by
    have : 0 ≤ polarizedMomentMapNormSum * ‖φ‖ := by positivity
    nlinarith
  calc ‖(2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ + bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ‖ ≤ ‖(2 : ℝ) • bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ‖ + ‖bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ‖ :=
        norm_add_le _ _
    _ = 2 * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ‖ + ‖bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ‖ := by rw [norm_smul]; norm_num
    _ ≤ 2 * (polarizedMomentMapNormSum * ‖firstRepBasePointAtOne‖ * ‖φ‖) + polarizedMomentMapNormSum * ‖φ‖ := by linarith
    _ = polarizedMomentMapNormSum * (2 * ‖firstRepBasePointAtOne‖ + 1) * ‖φ‖ := by ring

theorem norm_selfDualCurrentNonlinearPart_le (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hmu : ∀ b : Fin 3, b ≠ 0 → bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne = 0)
    (B : CotangentTensor RepresentationSpace) (a : CotangentTensor RankTwoGaugeAlgebra) (φ : RepresentationSpace) (w : ℝ) (hw : 0 ≤ w) (hφ : ‖φ‖ ≤ 1) :
    ‖selfDualCurrentNonlinearPart w (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) B φ‖ ≤ currentBoundConstant * w * (‖a‖ + ‖B‖) * ‖φ‖ := by
  have heq : selfDualCurrentNonlinearPart w (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) B φ = w • ((bifundamentalDoubletFirstRep.selfDualCurrent 1 B φ + bifundamentalDoubletFirstRep.selfDualCurrent 2 B φ) +
      (bifundamentalDoubletFirstRep.selfDualCurrent 1 (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) + bifundamentalDoubletFirstRep.selfDualCurrent 2 (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ))) := by
    simp only [selfDualCurrentNonlinearPart, selfDualCurrent_add_left, selfDualCurrent_add_right]; congr 1; abel
  have hc : 0 ≤ polarizedMomentMapNormSum * (2 * ‖firstRepBasePointAtOne‖ + 1) := by have := polarizedMomentMapNormSum_nonneg; positivity
  have hJB := fun b => (hW.algebraic_identities B φ hV).2.2.1 b
  have hJR : ∀ b : Fin 3, b ≠ 0 → ‖bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ)‖ ≤
      8 * (polarizedMomentMapNormSum * (2 * ‖firstRepBasePointAtOne‖ + 1) * ‖φ‖ * ‖a‖) := fun b hb =>
    (norm_selfDualCurrent_infinitesimalAction_le b a (firstRepBasePointAtOne + φ)).trans (by gcongr; exact norm_polarizedMomentMap_basePoint_add_le hV hmu b hb φ hφ)
  have h1 := hJR 1 (by decide)
  have h2 := hJR 2 (by decide)
  have hS : ‖(bifundamentalDoubletFirstRep.selfDualCurrent 1 B φ + bifundamentalDoubletFirstRep.selfDualCurrent 2 B φ) +
      (bifundamentalDoubletFirstRep.selfDualCurrent 1 (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) + bifundamentalDoubletFirstRep.selfDualCurrent 2 (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ))‖ ≤
      2 * (‖B‖ * ‖φ‖) + 16 * (polarizedMomentMapNormSum * (2 * ‖firstRepBasePointAtOne‖ + 1) * ‖φ‖ * ‖a‖) := by
    refine (norm_add_le _ _).trans ?_
    have := add_le_add (norm_add_le (bifundamentalDoubletFirstRep.selfDualCurrent 1 B φ) (bifundamentalDoubletFirstRep.selfDualCurrent 2 B φ))
      (norm_add_le (bifundamentalDoubletFirstRep.selfDualCurrent 1 (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ)) (bifundamentalDoubletFirstRep.selfDualCurrent 2 (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ)))
    linarith [hJB 1, hJB 2]
  rw [heq, norm_smul, Real.norm_of_nonneg hw]
  have h3 := mul_le_mul_of_nonneg_left hS hw
  have h4 : 0 ≤ w * ‖a‖ * ‖φ‖ := by positivity
  have h5 : 0 ≤ polarizedMomentMapNormSum * (2 * ‖firstRepBasePointAtOne‖ + 1) * (w * ‖B‖ * ‖φ‖) := by positivity
  unfold currentBoundConstant
  nlinarith

end PerturbationNonlinearCurrent
end MonopoleEquations
