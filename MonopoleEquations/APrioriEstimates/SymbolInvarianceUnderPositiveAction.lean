import MonopoleEquations.APrioriEstimates.DiagonalUnitaryTransition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalTransitionInvariance

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpProj]

theorem principalSymbol_apply (γ : Fin 4 → (W →L[ℝ] W')) (w : CotangentTensor W) : principalSymbol γ w = ∑ i, γ i (w i) := by
  simp [principalSymbol, ContinuousLinearMap.sum_apply, piLpProj]

theorem inner_map_map_of_norm_map_eq {T : W →L[ℝ] W'} (h : ∀ v, ‖T v‖ = ‖v‖) (u v : W) : ⟪T u, T v⟫ = ⟪u, v⟫ :=
  (⟨T.toLinearMap, h⟩ : W →ₗᵢ[ℝ] W').inner_map_map u v

theorem sum_mul_eq_ite_of_norm_map_eq {O : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖O v‖ = ‖v‖) (i l : Fin 4) :
    ∑ j, O (EuclideanSpace.single l 1) j * O (EuclideanSpace.single i 1) j =
      if l = i then 1 else 0 := by
  have e := inner_map_map_of_norm_map_eq h (EuclideanSpace.single l 1) (EuclideanSpace.single i 1)
  rw [PiLp.inner_apply] at e
  simp only [RCLike.inner_apply, conj_trivial] at e
  rw [show (∑ j, O (EuclideanSpace.single l 1) j * O (EuclideanSpace.single i 1) j) =
    ∑ j, O (EuclideanSpace.single i 1) j * O (EuclideanSpace.single l 1) j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, e]
  rw [EuclideanSpace.inner_single_left]
  by_cases hli : l = i
  · subst hli; simp
  · simp [EuclideanSpace.single_apply, Ne.symm hli, hli]
end

theorem eq_zero_of_sq_eq_zero {t : ℝ} (h : t ^ 2 = 0) : t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h

theorem conjImMatrix_first_row_col_zero_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) (h0 : conjImMatrix p 0 0 = 1 ∨ conjImMatrix p 0 0 = -1) :
    conjImMatrix p 1 0 = 0 ∧ conjImMatrix p 2 0 = 0 ∧ conjImMatrix p 0 1 = 0 ∧ conjImMatrix p 0 2 = 0 := by
  have hc := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 0 0
  have hps : ‖star p‖ = 1 := by rw [norm_star]; exact hp
  have hr := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hps 0 0
  simp only [Fin.sum_univ_three, if_true, conjImMatrix_star_apply_swap] at hc hr
  have hsq : conjImMatrix p 0 0 * conjImMatrix p 0 0 = 1 := by rcases h0 with h | h <;> rw [h] <;> norm_num
  refine ⟨eq_zero_of_sq_eq_zero ?_, eq_zero_of_sq_eq_zero ?_, eq_zero_of_sq_eq_zero ?_, eq_zero_of_sq_eq_zero ?_⟩ <;>
    nlinarith [sq_nonneg (conjImMatrix p 1 0), sq_nonneg (conjImMatrix p 2 0), sq_nonneg (conjImMatrix p 0 1),
      sq_nonneg (conjImMatrix p 0 2)]

theorem sq_norm_add_sq_norm_lower_block_eq (m : Fin 3 → RankTwoGaugeAlgebra) (M : Fin 3 → Fin 3 → ℝ) (z10 : M 1 0 = 0) (z20 : M 2 0 = 0)
    (z01 : M 0 1 = 0) (z02 : M 0 2 = 0) (hc : ∀ b c, ∑ a, M a b * M a c = if b = c then 1 else 0) :
    ‖∑ b, M 1 b • m b‖ ^ 2 + ‖∑ b, M 2 b • m b‖ ^ 2 = ‖m 1‖ ^ 2 + ‖m 2‖ ^ 2 := by
  have c11 := hc 1 1
  have c12 := hc 1 2
  have c22 := hc 2 2
  simp only [Fin.sum_univ_three, z01, z02, if_true, zero_mul, zero_add] at c11 c12 c22
  simp only [show ((1 : Fin 3) = 2) = False by decide, if_false] at c12
  simp only [Fin.sum_univ_three, z10, z20, zero_smul, zero_add]
  have hcomm : ⟪m 2, m 1⟫ = ⟪m 1, m 2⟫ := real_inner_comm _ _
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (⟪m 1, m 1⟫) * c11 + (⟪m 2, m 2⟫) * c22 + (2 * ⟪m 1, m 2⟫) * c12 +
    (M 1 1 * M 1 2 + M 2 1 * M 2 2) * hcomm

variable {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}

theorem polarizedMomentMap_positiveAction (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hT : OrbitTubularNeighborhood δ₀ n) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k)
    (a : Fin 3) (φ : RepresentationSpace) : bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne (bifundamentalDoubletFirstRep.positiveAction k φ) =
      ∑ b, conjImMatrix k.1 a b • InfinitesimalGaugeAlgebra.adjointAction k.2.2 (bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ) := by
  conv_lhs => rw [← positiveAction_firstRepBasePointAtOne hE hV hT h]
  rw [positiveAction_apply, positiveAction_apply, hV.polarizedMomentMap_quaternionMul]
  simp only [hV.polarizedMomentMap_groupAction (h.snd_snd_mem_unitary hE hV)]

theorem polarizedMomentMapJKNorm_positiveAction (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hT : OrbitTubularNeighborhood δ₀ n) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k)
    (φ : RepresentationSpace) : polarizedMomentMapJKNorm (bifundamentalDoubletFirstRep.positiveAction k φ) = polarizedMomentMapJKNorm φ := by
  have hp := h.norm_fst_eq_one hE hV
  have hg := h.snd_snd_mem_unitary hE hV
  obtain ⟨z10, z20, z01, z02⟩ := conjImMatrix_first_row_col_zero_of_norm_eq_one hp (hT.diagonal_fixes_seed_and_slice k.1 hp h.normalizesImagI).2.2.1
  unfold polarizedMomentMapJKNorm
  rw [polarizedMomentMap_positiveAction hE hV hT h, polarizedMomentMap_positiveAction hE hV hT h,
    sq_norm_add_sq_norm_lower_block_eq (fun b => InfinitesimalGaugeAlgebra.adjointAction k.2.2 (bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ)) (conjImMatrix k.1) z10 z20 z01 z02
      (QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp), InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg]

theorem infinitesimalAction_adjointAction_basePoint (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hT : OrbitTubularNeighborhood δ₀ n) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k)
    (ξ : RankTwoGaugeAlgebra) : bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) firstRepBasePointAtOne = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne) := by
  conv_lhs => rw [← positiveAction_firstRepBasePointAtOne hE hV hT h]
  rw [positiveAction_apply, positiveAction_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply hV]
  congr 1
  have := congrArg (fun L => L firstRepBasePointAtOne) (hV.groupAction_mul_infinitesimalAction (h.snd_snd_mem_unitary hE hV) ξ)
  simpa [ContinuousLinearMap.mul_apply] using this.symm

theorem symbol_positiveAction {k : SpinGaugeMonoid 2 2} {O : RealFourSpace →L[ℝ] RealFourSpace}
    (hspin : principalSymbol bifundamentalDoubletFirstRep.symbol ∘L pullbackTensorMap O (bifundamentalDoubletFirstRep.positiveAction k) = bifundamentalDoubletFirstRep.negativeAction k ∘L principalSymbol bifundamentalDoubletFirstRep.symbol)
    (hO : ∀ v, ‖O v‖ = ‖v‖) (i : Fin 4) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.positiveAction k v) = bifundamentalDoubletFirstRep.negativeAction k (∑ j, O (EuclideanSpace.single i 1) j • bifundamentalDoubletFirstRep.symbol j v) := by
  have e := congrArg (fun L => L (WithLp.toLp 2 fun j => O (EuclideanSpace.single i 1) j • v : CotangentTensor RepresentationSpace))
    hspin
  simp only [ContinuousLinearMap.comp_apply] at e
  rw [principalSymbol_apply, principalSymbol_apply] at e
  simp only [cotangentTensorMap_apply, PiLp.toLp_apply, map_smul, smul_smul, ← Finset.sum_smul, sum_mul_eq_ite_of_norm_map_eq hO,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at e
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)] at e
  simpa using e

theorem symbolPairingCurrent_cotangentTensorMap_positiveAction (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hT : OrbitTubularNeighborhood δ₀ n) {k : SpinGaugeMonoid 2 2}
    (h : IsDiagonalUnitaryTransition k) {O : RealFourSpace →L[ℝ] RealFourSpace}
    (hspin : principalSymbol bifundamentalDoubletFirstRep.symbol ∘L pullbackTensorMap O (bifundamentalDoubletFirstRep.positiveAction k) = bifundamentalDoubletFirstRep.negativeAction k ∘L principalSymbol bifundamentalDoubletFirstRep.symbol)
    (hO : ∀ v, ‖O v‖ = ‖v‖) (a' : CotangentTensor RankTwoGaugeAlgebra) (φ' : RepresentationSpace) :
    symbolPairingCurrent (pullbackTensorMap O (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a') (bifundamentalDoubletFirstRep.positiveAction k φ') = pullbackTensorMap O 1 (symbolPairingCurrent a' φ') := by
  have hT' : (WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.infinitesimalAction (pullbackTensorMap O (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a' j) firstRepBasePointAtOne : CotangentTensor RepresentationSpace) =
      pullbackTensorMap O (bifundamentalDoubletFirstRep.positiveAction k) (WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.infinitesimalAction (a' j) firstRepBasePointAtOne) := by
    refine PiLp.ext fun j => ?_
    simp only [PiLp.toLp_apply, cotangentTensorMap_apply, map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, infinitesimalAction_adjointAction_basePoint hE hV hT h]
  have hS' : ∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (pullbackTensorMap O (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a' j) firstRepBasePointAtOne) =
      bifundamentalDoubletFirstRep.negativeAction k (∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (a' j) firstRepBasePointAtOne)) := by
    have e := congrArg (fun L => L (WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.infinitesimalAction (a' j) firstRepBasePointAtOne : CotangentTensor RepresentationSpace)) hspin
    simp only [ContinuousLinearMap.comp_apply] at e
    rw [← hT', principalSymbol_apply, principalSymbol_apply] at e
    simpa using e
  have hM : ∀ v, ‖bifundamentalDoubletFirstRep.negativeAction k v‖ = ‖v‖ := (hE.norm_action_of_mem_unitary hV h.mem_unitary).2.1
  refine PiLp.ext fun i => ?_
  simp only [symbolPairingCurrent, PiLp.toLp_apply]
  rw [hS', cotangentTensorMap_apply, symbol_positiveAction hspin hO, inner_map_map_of_norm_map_eq hM, sum_inner]
  simp only [real_inner_smul_left, ContinuousLinearMap.one_apply, smul_eq_mul, PiLp.toLp_apply]

end DiagonalTransitionInvariance
end MonopoleEquations
