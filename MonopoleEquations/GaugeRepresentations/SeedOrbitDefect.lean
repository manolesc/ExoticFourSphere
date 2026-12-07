import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.SeedOrbitDefect
open MonopoleEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem firstRepBasePointAtOne_eq : firstRepBasePointAtOne = firstRepBasePoint 1 := rfl

theorem quaternionMul_groupAction_diag_j_firstRepBasePointAtOne : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction (![imaginaryUnits 1, imaginaryUnits 1], 1) firstRepBasePointAtOne) = firstRepBasePointAtOne := by
  refine PiLp.ext fun i => ?_
  rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> fin_cases k <;>
      simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, bifundamentalMatrix, doubletMatrix, firstRepBasePointAtOne, firstRepBasePoint,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, complexMulMatrix_one, conjImMatrix, imCoords, imaginaryUnits] <;>
      (ext <;> simp)
  · fin_cases b <;>
      simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, bifundamentalMatrix, doubletMatrix, firstRepBasePointAtOne, firstRepBasePoint,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, complexMulMatrix_one, conjImMatrix, imCoords, imaginaryUnits] <;>
      (ext <;> simp)

theorem normalizesImagI_of_conjImMatrix_eq_zero {p : ℍ} (h1 : conjImMatrix p 0 1 = 0) (h2 : conjImMatrix p 0 2 = 0) : NormalizesImagI p := by
  simp [conjImMatrix, imCoords, imaginaryUnits] at h1 h2
  unfold NormalizesImagI
  by_cases h : p.re ^ 2 + p.imI ^ 2 = 0
  · right; constructor <;> nlinarith [sq_nonneg p.re, sq_nonneg p.imI]
  · left
    have hc : p.imJ * (p.re ^ 2 + p.imI ^ 2) = 0 := by
      linear_combination (p.re / 2) * h2 + (p.imI / 2) * h1
    have hd : p.imK * (p.re ^ 2 + p.imI ^ 2) = 0 := by
      linear_combination (p.imI / 2) * h2 - (p.re / 2) * h1
    exact ⟨(mul_eq_zero.1 hc).resolve_right h, (mul_eq_zero.1 hd).resolve_right h⟩

theorem quaternionMul_groupAction_diag_firstRepBasePointAtOne {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) firstRepBasePointAtOne) = firstRepBasePointAtOne := by
  rcases hN with ⟨hJ, hK⟩ | ⟨hR, hI⟩
  · exact (MonopoleEquations.QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.2.2.2 p hp hJ hK
  · obtain ⟨p', hpp, hn', hJ', hK'⟩ : ∃ p' : ℍ, p = imaginaryUnits 1 * p' ∧ ‖p'‖ = 1 ∧ p'.imJ = 0 ∧ p'.imK = 0 := by
      refine ⟨-(imaginaryUnits 1 * p), ?_, ?_, ?_, ?_⟩
      · rw [mul_neg, ← mul_assoc, imaginaryUnits_mul_self]; simp
      · rw [norm_neg, norm_mul, norm_imaginaryUnits, hp, one_mul]
      · simp [imaginaryUnits, hR, hI]
      · simp [imaginaryUnits, hR, hI]
    subst hpp
    have h1 : bifundamentalDoubletFirstRep.quaternionMul p' (bifundamentalDoubletFirstRep.groupAction (![p', p'], 1) firstRepBasePointAtOne) = firstRepBasePointAtOne :=
      (MonopoleEquations.QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.2.2.2 p' hn' hJ' hK'
    have hg : ((![imaginaryUnits 1 * p', imaginaryUnits 1 * p'], 1) : GaugeAmbientAlgebra 2 2) = (![imaginaryUnits 1, imaginaryUnits 1], 1) * (![p', p'], 1) := by
      refine Prod.ext (funext fun a => ?_) (funext fun b => by simp)
      fin_cases a <;> rfl
    have hc : bifundamentalDoubletFirstRep.groupAction (![imaginaryUnits 1, imaginaryUnits 1], 1) (bifundamentalDoubletFirstRep.quaternionMul p' (bifundamentalDoubletFirstRep.groupAction (![p', p'], 1) firstRepBasePointAtOne)) =
        bifundamentalDoubletFirstRep.quaternionMul p' (bifundamentalDoubletFirstRep.groupAction (![imaginaryUnits 1, imaginaryUnits 1], 1) (bifundamentalDoubletFirstRep.groupAction (![p', p'], 1) firstRepBasePointAtOne)) := by
      rw [← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply]
    rw [hg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]
    simp only [ContinuousLinearMap.mul_apply]
    rw [← hc, h1, quaternionMul_groupAction_diag_j_firstRepBasePointAtOne]

theorem diag_mem_unitary_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : ((![p, p], 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simpa using hp
  · simp

theorem mem_seedOrbit_of_doubletFirstDefect_eq_zero (v : RepresentationSpace) (hq : doubletFirstDefect 1 3 v = 0) (hn : ‖v‖ ^ 2 = 3)
    (hw : ∀ k : Fin 3, bifundamentalDoubletFirstRep.quaternionMul (unitSelfDualI k • imaginaryUnits 0) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v k)) v = 0) :
    v ∈ seedOrbit := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨p, g, c, hp, hg, hc, hnc, hpg, hwk⟩ :=
    MonopoleEquations.QuaternionicRepresentationFacts.parallelFirstRepIsBasePoint 1 3 v (fun k => unitSelfDualI k • imaginaryUnits 0) le_rfl (by norm_num) hv0 hq hw
  have hc1 : c = 1 := by nlinarith
  subst hc1
  have hX : star p * imaginaryUnits 0 * p ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_mul, norm_mul, Quaternion.norm_star, hp, norm_imaginaryUnits] at this
    simp at this
  have hz : ∀ k : Fin 3, k ≠ 0 → conjImMatrix p 0 k = 0 := by
    intro k hk
    have h := hwk k
    have e : (unitSelfDualI k : ℝ) = 0 := by fin_cases k <;> simp [unitSelfDualI] at hk ⊢
    simp only at h
    rw [e, zero_smul, one_pow, one_mul, eq_comm, smul_eq_zero] at h
    exact h.resolve_right hX
  have hN := normalizesImagI_of_conjImMatrix_eq_zero (hz 1 (by decide)) (hz 2 (by decide))
  have hd := quaternionMul_groupAction_diag_firstRepBasePointAtOne hp hN
  refine ⟨star g * (![p, p], 1), mul_mem (Unitary.star_mem hg) (diag_mem_unitary_of_norm_eq_one hp), ?_⟩
  have inv : ∀ x, bifundamentalDoubletFirstRep.quaternionMul (star p) (bifundamentalDoubletFirstRep.quaternionMul p x) = x := by
    intro x
    rw [← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]
    rfl
  have e1 : bifundamentalDoubletFirstRep.groupAction g v = bifundamentalDoubletFirstRep.quaternionMul (star p) firstRepBasePointAtOne := by
    rw [← inv (bifundamentalDoubletFirstRep.groupAction g v), hpg, one_smul, firstRepBasePointAtOne_eq]
  have e2 : bifundamentalDoubletFirstRep.groupAction (![p, p], 1) firstRepBasePointAtOne = bifundamentalDoubletFirstRep.quaternionMul (star p) firstRepBasePointAtOne := by
    rw [← inv (bifundamentalDoubletFirstRep.groupAction _ firstRepBasePointAtOne), hd]
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, ContinuousLinearMap.mul_apply, e2, ← e1, ← ContinuousLinearMap.mul_apply,
    bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self hg]
  rfl

def curvatureEquationDefect (v : RepresentationSpace) (k : Fin 3) : RepresentationSpace :=
  bifundamentalDoubletFirstRep.quaternionMul (unitSelfDualI k • imaginaryUnits 0) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v k)) v

def totalDefect (v : RepresentationSpace) : ℝ := |bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings 1 3) v - ‖v‖ ^ 4 / 3| + |‖v‖ ^ 2 - 3| + ∑ k : Fin 3, ‖curvatureEquationDefect v k‖

theorem continuous_totalDefect : Continuous totalDefect := by
  unfold totalDefect curvatureEquationDefect
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · exact ((bifundamentalDoubletFirstRep.contDiff_weightedMomentMapNormSq _).continuous.sub ((continuous_norm.pow 4).div_const _)).abs
  · exact ((continuous_norm.pow 2).sub continuous_const).abs
  · refine continuous_finset_sum _ fun k _ => (Continuous.add ?_ ?_).norm
    · exact (bifundamentalDoubletFirstRep.quaternionMul _).continuous
    · exact ((bifundamentalDoubletFirstRep.infinitesimalAction.continuous.comp ((InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings).continuous.comp
        (bifundamentalDoubletFirstRep.contDiff_momentMap k).continuous)).clm_apply continuous_id)

theorem totalDefect_nonneg (v : RepresentationSpace) : 0 ≤ totalDefect v := by
  unfold totalDefect; positivity

theorem totalDefect_le {η : ℝ} (v : RepresentationSpace) (h1 : doubletFirstDefect 1 3 v ≤ η) (h2 : |‖v‖ ^ 2 - 3| ≤ η)
    (h3 : ∀ k : Fin 3, ‖bifundamentalDoubletFirstRep.quaternionMul (unitSelfDualI k • imaginaryUnits 0) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v k)) v‖ ≤ η) :
    totalDefect v ≤ 5 * η := by
  obtain ⟨hd, hnn⟩ := MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 v
  have hq0 := hnn le_rfl (by norm_num)
  have e : bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings 1 3) v - ‖v‖ ^ 4 / 3 = doubletFirstDefect 1 3 v := by rw [hd]; ring
  unfold totalDefect curvatureEquationDefect
  rw [e, abs_of_nonneg hq0, Fin.sum_univ_three]
  linarith [h3 0, h3 1, h3 2]

theorem mem_seedOrbit_of_totalDefect_eq_zero (v : RepresentationSpace) (h : totalDefect v = 0) : v ∈ seedOrbit := by
  have hE : ∀ k, 0 ≤ ‖curvatureEquationDefect v k‖ := fun k => norm_nonneg _
  have ha := abs_nonneg (bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings 1 3) v - ‖v‖ ^ 4 / 3)
  have hb := abs_nonneg (‖v‖ ^ 2 - 3)
  have hS : 0 ≤ ∑ k : Fin 3, ‖curvatureEquationDefect v k‖ := Finset.sum_nonneg fun k _ => hE k
  simp only [totalDefect] at h
  have z1 : bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings 1 3) v - ‖v‖ ^ 4 / 3 = 0 := abs_eq_zero.1 (by linarith)
  have z2 : ‖v‖ ^ 2 - 3 = 0 := abs_eq_zero.1 (by linarith)
  have zk : ∀ k, curvatureEquationDefect v k = 0 := by
    intro k
    refine norm_eq_zero.1 (le_antisymm ?_ (hE k))
    have := Finset.single_le_sum (f := fun j => ‖curvatureEquationDefect v j‖) (fun j _ => hE j) (Finset.mem_univ k)
    linarith
  obtain ⟨hd, -⟩ := MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 v
  exact mem_seedOrbit_of_doubletFirstDefect_eq_zero v (by linarith) (by linarith) zk

theorem distSeedOrbit_eq_zero_of_mem {v : RepresentationSpace} (h : v ∈ seedOrbit) : distSeedOrbit v = 0 := infDist_zero_of_mem h

end MonopoleEquations.SeedOrbitDefect

namespace MonopoleEquations
open SeedOrbitDefect

theorem smallDefectNearSeedOrbit : NearSeedOrbitOfAlmostParallel := by
  intro δ hδ
  set K : Set RepresentationSpace := closedBall (0 : RepresentationSpace) 2 ∩ {v | δ ≤ distSeedOrbit v} with hKdef
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : RepresentationSpace) 2).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  have hball : ∀ v : RepresentationSpace, |‖v‖ ^ 2 - 3| ≤ 1 → v ∈ closedBall (0 : RepresentationSpace) 2 := by
    intro v h
    rw [mem_closedBall_zero_iff]
    have := (abs_le.1 h).2
    nlinarith [norm_nonneg v]
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun v _ h2 _ => ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have hv : v ∈ K := ⟨hball v h2, hc⟩
    rw [hE] at hv
    exact hv
  · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne continuous_totalDefect.continuousOn
    have hpos : 0 < totalDefect v₀ := by
      refine lt_of_le_of_ne (totalDefect_nonneg v₀) fun h => ?_
      have := distSeedOrbit_eq_zero_of_mem (mem_seedOrbit_of_totalDefect_eq_zero v₀ h.symm)
      have := hv₀.2
      simp only [Set.mem_setOf_eq] at this
      linarith
    refine ⟨min (totalDefect v₀ / 10) 1, by positivity, fun v h1 h2 h3 => ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have hv : v ∈ K := ⟨hball v (h2.trans (min_le_right _ _)), hc⟩
    have hle := hmin hv
    have := totalDefect_le v h1 h2 h3
    have := min_le_left (totalDefect v₀ / 10) 1
    simp only [Set.mem_setOf_eq] at hle
    linarith

instance instFactQuantitativeParameters : Fact NearSeedOrbitOfAlmostParallel := ⟨smallDefectNearSeedOrbit⟩

end MonopoleEquations
