import MonopoleEquations.GaugeRepresentations.NormalSliceOrbitInverseBounds
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace QuaternionicOrbitMapInverse
open FirstRepOrbitMapInjectivity

theorem half_norm_sq_le_inner_couplingScale (u : InfinitesimalGaugeAlgebra 2 2) : 1 / 2 * ‖u‖ ^ 2 ≤ ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings u, u⟫ := by
  rw [InfinitesimalGaugeAlgebra.inner_couplingScale_self, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  have ht : 1 / 2 ≤ firstRepCouplings α.factor := by
    rcases α with ⟨a, k⟩ | b
    · fin_cases a <;> simp [firstRepCouplings, doubletCouplings, GaugeAlgebraBasisIndex.factor] <;> norm_num
    · fin_cases b <;> simp [firstRepCouplings, doubletCouplings, GaugeAlgebraBasisIndex.factor] <;> norm_num
  nlinarith [sq_nonneg (u α)]

theorem sum_norm_sq_orbitMapInverse_le (φ : RepresentationSpace) : ∑ m, ‖orbitMapInverse φ m‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  have h := sum_norm_sq_le_norm_sq_quaternionicOrbitMap_firstRepBasePoint (σ := 1) (Or.inl rfl) (orbitMapInverse φ)
  have e : bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint 1) (orbitMapInverse φ) = φ := quaternionicOrbitMap_orbitMapInverse φ
  rwa [e] at h

theorem inner_le_norm_sq_add_norm_sq_div_two (u w : InfinitesimalGaugeAlgebra 2 2) : ⟪u, w⟫ ≤ (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have := norm_sub_sq_real u w
  nlinarith [sq_nonneg ‖u - w‖]

theorem half_norm_sq_le_sum_inner_scaled_momentMap_of_mem_normalSlice (φ : RepresentationSpace) (hφ : φ ∈ normalSlice) :
    1 / 2 * ‖φ‖ ^ 2 ≤ ∑ a, ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne φ), bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne φ⟫ := by
  have hp := sum_inner_polarizedMomentMap_eq_norm_sq_of_mem φ hφ
  have hs := sum_norm_sq_orbitMapInverse_le φ
  rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three] at hp ⊢
  have i0 := inner_le_norm_sq_add_norm_sq_div_two (bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne φ) (orbitMapInverse φ (0 : Fin 3).succ)
  have i1 := inner_le_norm_sq_add_norm_sq_div_two (bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ) (orbitMapInverse φ (1 : Fin 3).succ)
  have i2 := inner_le_norm_sq_add_norm_sq_div_two (bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ) (orbitMapInverse φ (2 : Fin 3).succ)
  have s0 := half_norm_sq_le_inner_couplingScale (bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne φ)
  have s1 := half_norm_sq_le_inner_couplingScale (bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ)
  have s2 := half_norm_sq_le_inner_couplingScale (bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ)
  nlinarith [sq_nonneg ‖orbitMapInverse φ 0‖]

def actionNorm : ℝ := ‖bifundamentalDoubletFirstRep.infinitesimalAction‖

theorem actionNorm_nonneg : 0 ≤ actionNorm := norm_nonneg _

theorem norm_infinitesimalAction_le (ξ : InfinitesimalGaugeAlgebra 2 2) (w : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ w‖ ≤ actionNorm * ‖ξ‖ * ‖w‖ :=
  ContinuousLinearMap.le_opNorm₂ bifundamentalDoubletFirstRep.infinitesimalAction ξ w

def smallnessConstant : ℝ := 1 / (2 + 4 * actionNorm)

theorem smallnessConstant_pos : 0 < smallnessConstant := by unfold smallnessConstant; have := actionNorm_nonneg; positivity

theorem smallnessConstant_le_half : smallnessConstant ≤ 1 / 2 := by
  unfold smallnessConstant; have := actionNorm_nonneg
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem smallnessConstant_mul_le_one : smallnessConstant * (1 + 4 * actionNorm) ≤ 1 := by
  unfold smallnessConstant; have := actionNorm_nonneg
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith

theorem sum_quaternionCoords_star_quaternionBasis_smul (a : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (k : Fin 4) :
    ∑ i, quaternionCoords (star (quaternionBasis i)) k • a i = (if k = 0 then (1 : ℝ) else -1) • a k := by
  fin_cases k <;> simp [Fin.sum_univ_four, quaternionCoords, quaternionBasis]

theorem sum_norm_sq_le_norm_sq_sum_symbol_action_basePoint (a : Fin 4 → InfinitesimalGaugeAlgebra 2 2) : ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 + ‖a 3‖ ^ 2 ≤
    ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)‖ ^ 2 := by
  set X := ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)
  have h := sum_norm_sq_orbitMapInverse_le X
  have e : ∀ k, orbitMapInverse X k = (if k = 0 then (1 : ℝ) else -1) • a k := fun k => by
    rw [orbitMapInverse_sum_symbol, sum_quaternionCoords_star_quaternionBasis_smul]
  simp only [e, norm_smul, Fin.sum_univ_four] at h
  simpa using h

theorem smallnessConstant_mul_norm_le_of_norm_sub_le (a : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) (v : RepresentationSpace) (hv : ‖v - firstRepBasePointAtOne‖ ≤ smallnessConstant) :
    smallnessConstant * ‖a‖ ≤ ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v)‖ ∧ ∀ i, smallnessConstant * ‖a i‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ := by
  have hK := actionNorm_nonneg
  have hm := smallnessConstant_pos
  have hm1 := smallnessConstant_mul_le_one
  constructor
  · have h1 : ‖a‖ ≤ ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)‖ := by
      have h := sum_norm_sq_le_norm_sq_sum_symbol_action_basePoint (fun i => a i)
      have ha : ‖a‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 + ‖a 3‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      rw [← ha] at h
      by_contra hc; push_neg at hc
      nlinarith [norm_nonneg a, norm_nonneg (∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne))]
    have h2 : ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v) - ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)‖ ≤
        4 * (actionNorm * ‖a‖ * smallnessConstant) := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ i, ‖bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v) - bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)‖ ≤ actionNorm * ‖a‖ * smallnessConstant := by
        intro i
        rw [← map_sub, ← map_sub, QuaternionicRepresentation.symbol, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_star, norm_quaternionBasis, one_mul]
        refine (norm_infinitesimalAction_le _ _).trans ?_
        have hai : ‖a i‖ ≤ ‖a‖ := PiLp.norm_apply_le a i
        have := mul_le_mul_of_nonneg_left hai hK
        have := mul_le_mul hai hv (norm_nonneg _) (norm_nonneg a)
        nlinarith [norm_nonneg (a i), norm_nonneg (v - firstRepBasePointAtOne)]
      refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
      simp
    have h3 := norm_sub_le (∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v))
      (∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v) - ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne))
    rw [sub_sub_cancel] at h3
    nlinarith [norm_nonneg a, mul_nonneg hK (norm_nonneg a)]
  · intro i
    have h1 := norm_le_norm_infinitesimalAction_basePoint (a i)
    have h2 : ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v - bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne‖ ≤ actionNorm * ‖a i‖ * smallnessConstant := by
      rw [← map_sub]
      refine (norm_infinitesimalAction_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_left hv (mul_nonneg hK (norm_nonneg _))
    have h3 := norm_sub_le (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v) (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v - bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)
    rw [sub_sub_cancel] at h3
    nlinarith [norm_nonneg (a i), mul_nonneg hK (norm_nonneg (a i))]

end QuaternionicOrbitMapInverse
end MonopoleEquations
