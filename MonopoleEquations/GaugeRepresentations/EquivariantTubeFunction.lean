import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.TransportedImagUnitInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantTubeFunction

def tubeCutoff (δ₀ x : ℝ) : ℝ := Real.smoothTransition (((3 * δ₀ / 2) ^ 2 - x) / ((3 * δ₀ / 2) ^ 2 - δ₀ ^ 2))

theorem contDiff_tubeCutoff (δ₀ : ℝ) : ContDiff ℝ ∞ (tubeCutoff δ₀) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem tubeCutoff_eq_one_of_le {δ₀ x : ℝ} (_h0 : 0 < δ₀) (hx : x ≤ δ₀ ^ 2) : tubeCutoff δ₀ x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by nlinarith)]; nlinarith)

theorem tubeCutoff_eq_zero_of_le {δ₀ x : ℝ} (h0 : 0 < δ₀) (hx : (3 * δ₀ / 2) ^ 2 ≤ x) : tubeCutoff δ₀ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))

theorem abs_tubeCutoff_le_one (δ₀ x : ℝ) : |tubeCutoff δ₀ x| ≤ 1 := by
  unfold tubeCutoff
  exact abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (((3 * δ₀ / 2) ^ 2 - x) / ((3 * δ₀ / 2) ^ 2 - δ₀ ^ 2))],
    Real.smoothTransition.le_one _⟩

def equivariantTubeFunction (δ₀ : ℝ) (v : RepresentationSpace) : InfinitesimalGaugeAlgebra 2 2 := tubeCutoff δ₀ (distSeedOrbit v ^ 2) • transportedImagUnit (3 * δ₀) v

theorem norm_diagonalImagUnit_le : ‖diagonalImagUnit‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  simp [InfinitesimalGaugeAlgebra.basisVector]; norm_num

theorem norm_transportedImagUnit_le (δ : ℝ) (v : RepresentationSpace) : ‖transportedImagUnit δ v‖ ≤ 2 := by
  unfold transportedImagUnit
  split_ifs with h
  · rw [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (Unitary.star_mem h.choose_spec.1)]; exact norm_diagonalImagUnit_le
  · simp

theorem norm_equivariantTubeFunction_le (δ₀ : ℝ) (v : RepresentationSpace) : ‖equivariantTubeFunction δ₀ v‖ ≤ 2 := by
  rw [equivariantTubeFunction, norm_smul, Real.norm_eq_abs]
  calc |tubeCutoff δ₀ (distSeedOrbit v ^ 2)| * ‖transportedImagUnit (3 * δ₀) v‖ ≤ 1 * 2 :=
        mul_le_mul (abs_tubeCutoff_le_one _ _) (norm_transportedImagUnit_le _ _) (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

theorem equivariantTubeFunction_eq_zero_of_le_distSeedOrbit {δ₀ : ℝ} (h0 : 0 < δ₀) {v : RepresentationSpace} (hv : 3 * δ₀ / 2 ≤ distSeedOrbit v) : equivariantTubeFunction δ₀ v = 0 := by
  rw [equivariantTubeFunction, tubeCutoff_eq_zero_of_le h0 (pow_le_pow_left₀ (by linarith) hv 2), zero_smul]

theorem contDiff_equivariantTubeFunction {δ₀ : ℝ} (hS3 : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne (3 * δ₀)) : ContDiff ℝ ∞ (equivariantTubeFunction δ₀) := by
  have h0 : 0 < δ₀ := by have := hS3.radius_pos; linarith
  refine contDiff_iff_contDiffAt.2 fun v₀ => ?_
  by_cases h : distSeedOrbit v₀ < 2 * δ₀
  · obtain ⟨W, γ, hW, hv, hγ, hwit⟩ := hS3.exists_smooth_gauge_into_slice v₀ (by change distSeedOrbit v₀ < 3 * δ₀; linarith)
    have hA : ContDiffOn ℝ ∞ (fun v => bifundamentalDoubletFirstRep.groupAction (γ v) v) W :=
      (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn hγ).clm_apply contDiffOn_id
    have h2 : ContDiffOn ℝ ∞ (fun v => ‖bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne‖ ^ 2) W :=
      ContDiffOn.norm_sq ℝ (hA.sub contDiffOn_const)
    have h3 := (contDiff_tubeCutoff δ₀).comp_contDiffOn h2
    have hs : ContDiffOn ℝ ∞ (fun v => star (γ v)) W :=
      (QuaternionStarNorm.starContinuousLinearMap (r := 2) (s := 2)).contDiff.comp_contDiffOn hγ
    have h4 : ContDiffOn ℝ ∞ (fun v => InfinitesimalGaugeAlgebra.adjointAction (star (γ v)) diagonalImagUnit) W :=
      (InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hs).clm_apply contDiffOn_const
    have hF := (h3.smul h4).contDiffAt (hW.mem_nhds hv)
    refine hF.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hv) fun v hvW => ?_)
    have hw : IsSliceWitness (3 * δ₀) v (γ v) := hwit v hvW
    change equivariantTubeFunction δ₀ v = tubeCutoff δ₀ (‖bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne‖ ^ 2) • InfinitesimalGaugeAlgebra.adjointAction (star (γ v)) diagonalImagUnit
    rw [equivariantTubeFunction, distSeedOrbit_eq_norm_of_isSliceWitness hS3 hw, transportedImagUnit_eq_of_isSliceWitness hS3 hw]
  · replace h := not_lt.1 h
    have hO : IsOpen {v : RepresentationSpace | 3 * δ₀ / 2 < distSeedOrbit v} := (continuous_infDist_pt _).isOpen_preimage _ isOpen_Ioi
    have hm : v₀ ∈ {v : RepresentationSpace | 3 * δ₀ / 2 < distSeedOrbit v} := by change 3 * δ₀ / 2 < distSeedOrbit v₀; linarith
    refine (contDiffAt_const (c := (0 : InfinitesimalGaugeAlgebra 2 2))).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hO.mem_nhds hm) fun v hv => ?_)
    exact equivariantTubeFunction_eq_zero_of_le_distSeedOrbit h0 (le_of_lt hv)

theorem hasCompactSupport_equivariantTubeFunction {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ ≤ 1 / 10) : HasCompactSupport (equivariantTubeFunction δ₀) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : RepresentationSpace) (‖firstRepBasePointAtOne‖ + 1)) fun v hv => ?_
  refine equivariantTubeFunction_eq_zero_of_le_distSeedOrbit h0 ?_
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ := (infDist_lt_iff ⟨firstRepBasePointAtOne, firstRepBasePointAtOne_mem_seedOrbit⟩).1 (show distSeedOrbit v < 1 by linarith)
  apply hv
  rw [mem_closedBall, dist_zero_right]
  rw [dist_eq_norm] at hy
  have := norm_sub_norm_le v (bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne)
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg] at this
  linarith

theorem orbitTubularNeighborhood_equivariantTubeFunction {δ₀ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ₀) (hS3 : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne (3 * δ₀)) (hδ : δ₀ ≤ 1 / 10) :
    OrbitTubularNeighborhood δ₀ (equivariantTubeFunction δ₀) where
  radius_pos_and_le := ⟨hS.radius_pos, hδ⟩
  contDiff := contDiff_equivariantTubeFunction hS3
  hasCompactSupport := hasCompactSupport_equivariantTubeFunction hS.radius_pos hδ
  norm_le_two := norm_equivariantTubeFunction_le δ₀
  eq_zero_of_two_mul_le_distSeedOrbit := fun v hv => equivariantTubeFunction_eq_zero_of_le_distSeedOrbit hS.radius_pos (by have := hS.radius_pos; linarith)
  apply_groupAction := fun g hg v => by rw [equivariantTubeFunction, equivariantTubeFunction, distSeedOrbit_groupAction hg, transportedImagUnit_groupAction hS3 hg, map_smul]
  apply_quaternionMul := fun p hp hN v => by rw [equivariantTubeFunction, equivariantTubeFunction, distSeedOrbit_quaternionMul hp hN, transportedImagUnit_quaternionMul hS3 hp hN, smul_comm]
  apply_bifundamentalSumConj := fun v => by rw [equivariantTubeFunction, equivariantTubeFunction, distSeedOrbit_bifundamentalSumConj, transportedImagUnit_bifundamentalSumConj hS3, map_smul]
  distSeedOrbit_invariant := fun v => ⟨fun g hg => distSeedOrbit_groupAction hg v, distSeedOrbit_bifundamentalSumConj v, fun p hp hN => distSeedOrbit_quaternionMul hp hN v⟩
  diagonal_fixes_seed_and_slice := fun p hp hN => ⟨quaternionMul_diagonal_basePoint_of_normalizesImagI hp hN, adjointAction_diagonal_diagonalImagUnit hp hN, (conjImMatrix_first_column_of_normalizesImagI hp hN).1, fun φ hφ => quaternionMul_groupAction_mem_normalSlice hp hN hφ⟩
  apply_seed_add_of_mem_normalSlice := fun φ hφ hlt => by
    have h0 := hS.radius_pos
    have hw : IsSliceWitness (3 * δ₀) (firstRepBasePointAtOne + φ) 1 :=
      ⟨one_mem _, by rw [groupAction_one_apply, add_sub_cancel_left]; exact hφ,
        by rw [groupAction_one_apply, add_sub_cancel_left]; linarith⟩
    have hd : distSeedOrbit (firstRepBasePointAtOne + φ) = ‖φ‖ := hS.infDist_orbit_eq_norm φ hφ hlt
    refine ⟨?_, hd⟩
    rw [equivariantTubeFunction, transportedImagUnit_eq_of_isSliceWitness hS3 hw, hd, tubeCutoff_eq_one_of_le h0 (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2), one_smul, star_one,
      InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  exists_smooth_local_slice_gauge := fun v₀ h => hS.exists_smooth_gauge_into_slice v₀ h
  eq_of_groupAction_seed_add_eq := fun g hg φ hφ φ' hφ' h1 h2 e => by
    obtain ⟨a, b⟩ := hS.eq_and_groupAction_eq_one_of_mem_slice g hg φ hφ φ' hφ' h1 h2 e
    exact ⟨a, b, adjointAction_eq_one_and_commute_of_groupAction_eq_one hg b⟩

end EquivariantTubeFunction
open EquivariantTubeFunction

theorem exists_orbitTubularNeighborhood [Fact ExistsSliceOfFreeOrbit] : ExistsOrbitTubularNeighborhood := by
  intro δ hδ
  obtain ⟨δ₁, h1, hS⟩ := exists_isSliceOfRadius_basePoint
  have hpos : 0 < min (min δ (1 / 10)) (δ₁ / 3) := lt_min (lt_min hδ (by norm_num)) (by linarith)
  have hle : min (min δ (1 / 10)) (δ₁ / 3) ≤ δ₁ / 3 := min_le_right _ _
  exact ⟨_, equivariantTubeFunction _, (min_le_left _ _).trans (min_le_left _ _),
    orbitTubularNeighborhood_equivariantTubeFunction (hS _ hpos (by linarith)) (hS _ (by linarith) (by linarith))
      ((min_le_left _ _).trans (min_le_right _ _))⟩

instance instFactExistsOrbitTubularNeighborhood [Fact ExistsSliceOfFreeOrbit] : Fact ExistsOrbitTubularNeighborhood := ⟨exists_orbitTubularNeighborhood⟩

end MonopoleEquations
