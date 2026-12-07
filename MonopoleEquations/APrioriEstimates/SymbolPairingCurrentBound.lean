import MonopoleEquations.APrioriEstimates.SelfDualCurrentNormBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedCurrentDivergence

theorem contDiffOn_symbolPairingCurrent {U : Set RealFourSpace} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} (ha : ContDiffOn ℝ ∞ a U)
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (fun y => symbolPairingCurrent (a y) (φ y)) U :=
  contDiffOn_toLp fun i => ((bifundamentalDoubletFirstRep.symbol i).contDiff.comp_contDiffOn hφ).inner ℝ
    (ContDiffOn.sum fun j _ => (bifundamentalDoubletFirstRep.symbol j).contDiff.comp_contDiffOn
      ((bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_piLp_iff.mp ha j)).clm_apply contDiffOn_const))

@[irreducible] def momentMapNormSum : ℝ := ∑ b : Fin 3, ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) b‖

theorem norm_polarizedMomentMap_le (b : Fin 3) (u w : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.polarizedMomentMap b u w‖ ≤ momentMapNormSum * ‖u‖ * ‖w‖ := by
  have h1 : ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) b‖ ≤ momentMapNormSum := by
    unfold momentMapNormSum
    exact Finset.single_le_sum (f := fun b : Fin 3 => ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) b‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  calc ‖bifundamentalDoubletFirstRep.polarizedMomentMap b u w‖ ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) b‖ * ‖u‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ momentMapNormSum * ‖u‖ * ‖w‖ := by gcongr

theorem momentMapNormSum_nonneg : 0 ≤ momentMapNormSum := by unfold momentMapNormSum; exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_symbolPairingCurrent_le (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (a : CotangentTensor RankTwoGaugeAlgebra) {v : RepresentationSpace} (hv : v ∈ normalSlice) :
    ‖symbolPairingCurrent a v‖ ≤ 3 * ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖ * ‖firstRepBasePointAtOne‖ * ‖a‖ * ‖v‖ := by
  rw [← neg_neg (symbolPairingCurrent a v), ← selfDualCurrentSum_basePoint_eq_neg_symbolPairingCurrent hW hV a hv, norm_neg]
  have hJ := (hW.algebraic_identities (infinitesimalActionTensor a firstRepBasePointAtOne) v hV).2.2.1
  have hR := norm_infinitesimalActionTensor_le a firstRepBasePointAtOne
  have h0 := norm_nonneg v
  unfold selfDualCurrentSum
  refine (norm_add_le _ _).trans ?_
  have h12 := norm_add_le (bifundamentalDoubletFirstRep.selfDualCurrent 1 (infinitesimalActionTensor a firstRepBasePointAtOne) v) (bifundamentalDoubletFirstRep.selfDualCurrent 2 (infinitesimalActionTensor a firstRepBasePointAtOne) v)
  have hRv : ‖infinitesimalActionTensor a firstRepBasePointAtOne‖ * ‖v‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖ * ‖firstRepBasePointAtOne‖ * ‖a‖ * ‖v‖ :=
    mul_le_mul_of_nonneg_right hR h0
  linarith [hJ 0, hJ 1, hJ 2]

theorem polarizedMomentMapJKNorm_le (v : RepresentationSpace) : polarizedMomentMapJKNorm v ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v‖ + ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v‖ := by
  unfold polarizedMomentMapJKNorm
  calc √(‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v‖ ^ 2 + ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v‖ ^ 2)
      ≤ √((‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v‖ + ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v‖) ^ 2) := Real.sqrt_le_sqrt (by
        nlinarith [norm_nonneg (bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v), norm_nonneg (bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v)])
    _ = _ := Real.sqrt_sq (by positivity)

theorem norm_polarizedMomentMap_le_polarizedMomentMapJKNorm (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v‖ ≤ polarizedMomentMapJKNorm v ∧ ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v‖ ≤ polarizedMomentMapJKNorm v := by
  unfold polarizedMomentMapJKNorm
  constructor
  · calc ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v‖ = √(‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v‖])
  · calc ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v‖ = √(‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne v‖])

theorem norm_fieldStrengthQuadraticPart_le (a : CotangentTensor RankTwoGaugeAlgebra) : ‖fieldStrengthQuadraticPart a‖ ≤ ‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * ‖a‖ * ‖a‖ := by
  refine norm_le_mul_of_forall_norm_le_mul (fieldStrengthQuadraticPart a) a _ (by positivity) fun i => ?_
  have : ‖fieldStrengthQuadraticPart a i‖ ≤ (‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * ‖a i‖) * ‖a‖ :=
    norm_le_mul_of_forall_norm_le_mul (fieldStrengthQuadraticPart a i) a _ (by positivity) fun j => ContinuousLinearMap.le_opNorm₂ _ _ _
  calc ‖fieldStrengthQuadraticPart a i‖ ≤ (‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * ‖a i‖) * ‖a‖ := this
    _ = ‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * ‖a‖ * ‖a i‖ := by ring

theorem inner_scaledMomentMap_sub_polarizedMomentMap_eq (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (b : Fin 3) (L Q : RankTwoGaugeAlgebra) (l : ℝ) (v : RepresentationSpace)
    (hL : L = l • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + v) (firstRepBasePointAtOne + v) b - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b) - Q) :
    ⟪L, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap b v firstRepBasePointAtOne⟫ =
      2 * (l * (2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v), bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v⟫ +
        ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b v v), bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v⟫) - ⟪Q, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v⟫) := by
  rw [hL]
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, map_add, ContinuousLinearMap.add_apply,
    hV.polarizedMomentMap_comm b v firstRepBasePointAtOne, inner_sub_left, inner_smul_left, inner_add_left, inner_add_right,
    RCLike.conj_to_real]
  ring

end PerturbedCurrentDivergence
end MonopoleEquations
