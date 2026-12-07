import MonopoleEquations.GaugeRepresentations.SeedOrbitDefect
import MonopoleEquations.GaugeRepresentations.DoubletDefectGaugeBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.PointwiseGaugeDefect
open PlanarFieldEquations SeedOrbitDefect

def curvatureTerm (k : Fin 3) : ℍ := if k = 0 then imaginaryUnits 0 else 0

def curvatureEquationDefect (t₀ t' : ℝ) (v : MatterSpace) (k : Fin 3) : MatterSpace :=
  (if k = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (scaledPolarizedMomentMap (doubletCouplings t₀ t') v v k) v

theorem curvatureEquationDefect_eq (t₀ t' : ℝ) (v : MatterSpace) (k : Fin 3) :
    curvatureEquationDefect t₀ t' v k = bifundamentalDoubletFirstRep.quaternionMul (curvatureTerm k) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap v k)) v := by
  unfold curvatureEquationDefect curvatureTerm
  fin_cases k <;> simp [imaginaryUnitAction, scaledPolarizedMomentMap, QuaternionicRepresentation.momentMap]

theorem mem_seedOrbit_of_curvatureEquationDefect_eq_zero {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (v : MatterSpace) (hq : doubletFirstDefect t₀ t' v = 0)
    (hn : ‖v‖ ^ 2 = 3) (hw : ∀ k, curvatureEquationDefect t₀ t' v k = 0) : v ∈ seedOrbit := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨p, g, c, hp, hg, hc, hnc, hpg, hwk⟩ :=
    MonopoleEquations.QuaternionicRepresentationFacts.parallelFirstRepIsBasePoint t₀ t' v curvatureTerm h₀ h' hv0 hq (fun k => by rw [← curvatureEquationDefect_eq]; exact hw k)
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
    have e : curvatureTerm k = 0 := by simp [curvatureTerm, hk]
    rw [e, one_pow, one_mul, eq_comm, smul_eq_zero] at h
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

def totalDefect (t₀ t' : ℝ) (v : MatterSpace) : ℝ :=
  |bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3| + |‖v‖ ^ 2 - 3| + ∑ k : Fin 3, ‖curvatureEquationDefect t₀ t' v k‖

theorem continuous_totalDefect (t₀ t' : ℝ) : Continuous (totalDefect t₀ t') := by
  have e : ∀ v, totalDefect t₀ t' v = |bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3| + |‖v‖ ^ 2 - 3| +
      ∑ k : Fin 3, ‖bifundamentalDoubletFirstRep.quaternionMul (curvatureTerm k) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap v k)) v‖ := by
    intro v; simp only [totalDefect, curvatureEquationDefect_eq]
  rw [show totalDefect t₀ t' = _ from funext e]
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · exact ((bifundamentalDoubletFirstRep.contDiff_weightedMomentMapNormSq _).continuous.sub ((continuous_norm.pow 4).div_const _)).abs
  · exact ((continuous_norm.pow 2).sub continuous_const).abs
  · refine continuous_finset_sum _ fun k _ => (Continuous.add ?_ ?_).norm
    · exact (bifundamentalDoubletFirstRep.quaternionMul _).continuous
    · exact ((bifundamentalDoubletFirstRep.infinitesimalAction.continuous.comp ((InfinitesimalGaugeAlgebra.couplingScale _).continuous.comp
        (bifundamentalDoubletFirstRep.contDiff_momentMap k).continuous)).clm_apply continuous_id)

theorem totalDefect_nonneg (t₀ t' : ℝ) (v : MatterSpace) : 0 ≤ totalDefect t₀ t' v := by
  unfold totalDefect; positivity

theorem totalDefect_le {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') {η : ℝ} (v : MatterSpace) (h1 : doubletFirstDefect t₀ t' v ≤ η)
    (h2 : |‖v‖ ^ 2 - 3| ≤ η) (h3 : ∀ k : Fin 3, ‖curvatureEquationDefect t₀ t' v k‖ ≤ η) : totalDefect t₀ t' v ≤ 5 * η := by
  obtain ⟨hd, hnn⟩ := MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' v
  have hq0 := hnn h₀ h'.le
  have e : bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3 = doubletFirstDefect t₀ t' v := by rw [hd]; ring
  unfold totalDefect
  rw [e, abs_of_nonneg hq0, Fin.sum_univ_three]
  linarith [h3 0, h3 1, h3 2]

theorem mem_seedOrbit_of_totalDefect_eq_zero {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (v : MatterSpace) (h : totalDefect t₀ t' v = 0) : v ∈ seedOrbit := by
  have hE : ∀ k, 0 ≤ ‖curvatureEquationDefect t₀ t' v k‖ := fun k => norm_nonneg _
  have ha := abs_nonneg (bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3)
  have hb := abs_nonneg (‖v‖ ^ 2 - 3)
  have hS : 0 ≤ ∑ k : Fin 3, ‖curvatureEquationDefect t₀ t' v k‖ := Finset.sum_nonneg fun k _ => hE k
  simp only [totalDefect] at h
  have z1 : bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3 = 0 := abs_eq_zero.1 (by linarith)
  have z2 : ‖v‖ ^ 2 - 3 = 0 := abs_eq_zero.1 (by linarith)
  have zk : ∀ k, curvatureEquationDefect t₀ t' v k = 0 := by
    intro k
    refine norm_eq_zero.1 (le_antisymm ?_ (hE k))
    have := Finset.single_le_sum (f := fun j => ‖curvatureEquationDefect t₀ t' v j‖) (fun j _ => hE j) (Finset.mem_univ k)
    linarith
  obtain ⟨hd, -⟩ := MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' v
  exact mem_seedOrbit_of_curvatureEquationDefect_eq_zero h₀ h' v (by linarith) (by linarith) zk

theorem nearBasePointOrbit_of_distSeedOrbit_lt {δ : ℝ} {v : MatterSpace} (h : distSeedOrbit v < δ) : NearBasePointOrbit δ v := by
  have hne : seedOrbit.Nonempty := ⟨firstRepBasePointAtOne, 1, one_mem _, by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl⟩
  obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ := (infDist_lt_iff hne).1 h
  exact ⟨g, hg, by rwa [dist_eq_norm] at hy⟩

theorem exists_nearBasePointOrbit_of_defect_le {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') : ∀ δ > 0, ∃ b > 0, ∀ v, doubletFirstDefect t₀ t' v ≤ b →
    |‖v‖ ^ 2 - 3| ≤ b →
    (∀ k : Fin 3, ‖(if k = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (scaledPolarizedMomentMap (doubletCouplings t₀ t') v v k) v‖ ≤ b) → NearBasePointOrbit δ v := by
  intro δ hδ
  set K : Set MatterSpace := closedBall (0 : MatterSpace) 2 ∩ {v | δ ≤ distSeedOrbit v} with hKdef
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : MatterSpace) 2).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  have hball : ∀ v : MatterSpace, |‖v‖ ^ 2 - 3| ≤ 1 → v ∈ closedBall (0 : MatterSpace) 2 := by
    intro v h
    rw [mem_closedBall_zero_iff]
    have := (abs_le.1 h).2
    nlinarith [norm_nonneg v]
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun v _ h2 _ => nearBasePointOrbit_of_distSeedOrbit_lt ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have hv : v ∈ K := ⟨hball v h2, hc⟩
    rw [hE] at hv
    exact hv
  · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne (continuous_totalDefect t₀ t').continuousOn
    have hpos : 0 < totalDefect t₀ t' v₀ := by
      refine lt_of_le_of_ne (totalDefect_nonneg t₀ t' v₀) fun h => ?_
      have := distSeedOrbit_eq_zero_of_mem (mem_seedOrbit_of_totalDefect_eq_zero h₀ h' v₀ h.symm)
      have := hv₀.2
      simp only [Set.mem_setOf_eq] at this
      linarith
    refine ⟨min (totalDefect t₀ t' v₀ / 10) 1, by positivity, fun v h1 h2 h3 => nearBasePointOrbit_of_distSeedOrbit_lt ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have hv : v ∈ K := ⟨hball v (h2.trans (min_le_right _ _)), hc⟩
    have hle := hmin hv
    have := totalDefect_le h₀ h' v h1 h2 h3
    have := min_le_left (totalDefect t₀ t' v₀ / 10) 1
    simp only [Set.mem_setOf_eq] at hle
    linarith

end MonopoleEquations.PointwiseGaugeDefect
