import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.NormalSliceSumConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantTubeFunction

theorem transportedImagUnit_map_of_isSliceWitness_map {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ) (T : RepresentationSpace → RepresentationSpace) (hdU : ∀ v, distSeedOrbit (T v) = distSeedOrbit v)
    (L : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)
    (hw : ∀ v g, IsSliceWitness δ v g → ∃ g', IsSliceWitness δ (T v) g' ∧ InfinitesimalGaugeAlgebra.adjointAction (star g') diagonalImagUnit = L (InfinitesimalGaugeAlgebra.adjointAction (star g) diagonalImagUnit))
    (v : RepresentationSpace) : transportedImagUnit δ (T v) = L (transportedImagUnit δ v) := by
  by_cases h : ∃ g, IsSliceWitness δ v g
  · obtain ⟨g, hg⟩ := h
    obtain ⟨g', hg', e⟩ := hw v g hg
    rw [transportedImagUnit_eq_of_isSliceWitness hS hg', transportedImagUnit_eq_of_isSliceWitness hS hg, e]
  · have h' : ¬ ∃ g, IsSliceWitness δ (T v) g := by rw [exists_isSliceWitness_iff_distSeedOrbit_lt hS, hdU, ← exists_isSliceWitness_iff_distSeedOrbit_lt hS]; exact h
    rw [transportedImagUnit, dif_neg h', transportedImagUnit, dif_neg h, map_zero]

theorem normalizesImagI_star {p : ℍ} (hN : NormalizesImagI p) : NormalizesImagI (star p) := by
  rcases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; simp [h1, h2]
  · right; simp [h1, h2]

theorem quaternionMul_firstRepBasePointAtOne {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) :
    bifundamentalDoubletFirstRep.quaternionMul p firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction (star ((![p, p], 1) : GaugeAmbientAlgebra 2 2)) firstRepBasePointAtOne := by
  have e := quaternionMul_diagonal_basePoint_of_normalizesImagI hp hN
  rw [← groupAction_quaternionMul_apply] at e
  calc bifundamentalDoubletFirstRep.quaternionMul p firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction (star ((![p, p], 1) : GaugeAmbientAlgebra 2 2))
        (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) (bifundamentalDoubletFirstRep.quaternionMul p firstRepBasePointAtOne)) := (groupAction_star_groupAction (diagonal_mem_unitary_of_norm_eq_one hp) _).symm
    _ = _ := by rw [e]

theorem distSeedOrbit_quaternionMul_le {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) (v : RepresentationSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.quaternionMul p v) ≤ distSeedOrbit v := by
  refine distSeedOrbit_map_le_of_isometry (bifundamentalDoubletFirstRep.quaternionMul p) (fun x => by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, hp, one_mul]) ?_ v
  rintro _ ⟨h, hh, rfl⟩
  rw [← groupAction_quaternionMul_apply, quaternionMul_firstRepBasePointAtOne hp hN, ← groupAction_mul_apply]
  exact ⟨_, mul_mem hh (Unitary.star_mem (diagonal_mem_unitary_of_norm_eq_one hp)), rfl⟩

theorem distSeedOrbit_quaternionMul {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) (v : RepresentationSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.quaternionMul p v) = distSeedOrbit v := by
  refine le_antisymm (distSeedOrbit_quaternionMul_le hp hN v) ?_
  have hs : ‖star p‖ = 1 := by rw [norm_star, hp]
  have := distSeedOrbit_quaternionMul_le hs (normalizesImagI_star hN) (bifundamentalDoubletFirstRep.quaternionMul p v)
  rwa [← quaternionMul_mul_apply, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp, quaternionMul_one_apply] at this

theorem distSeedOrbit_bifundamentalSumConj_le (v : RepresentationSpace) : distSeedOrbit (bifundamentalSumConj v) ≤ distSeedOrbit v := by
  refine distSeedOrbit_map_le_of_isometry bifundamentalSumConj norm_bifundamentalSumConj ?_ v
  rintro _ ⟨h, hh, rfl⟩
  rw [bifundamentalSumConj_groupAction, bifundamentalSumConj_firstRepBasePointAtOne, ← groupAction_mul_apply]
  exact ⟨_, mul_mem (((QuaternionicRepresentationFacts.conjFactorIsAutomorphism 2 2 0).2.1 h).2.2 hh) oneImaginaryUnitElement_mem_unitary, rfl⟩

theorem distSeedOrbit_bifundamentalSumConj (v : RepresentationSpace) : distSeedOrbit (bifundamentalSumConj v) = distSeedOrbit v := by
  refine le_antisymm (distSeedOrbit_bifundamentalSumConj_le v) ?_
  have := distSeedOrbit_bifundamentalSumConj_le (bifundamentalSumConj v); rwa [bifundamentalSumConj_bifundamentalSumConj] at this

theorem transportedImagUnit_groupAction {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    transportedImagUnit δ (bifundamentalDoubletFirstRep.groupAction g v) = InfinitesimalGaugeAlgebra.adjointAction g (transportedImagUnit δ v) := by
  refine transportedImagUnit_map_of_isSliceWitness_map hS _ (distSeedOrbit_groupAction hg) (InfinitesimalGaugeAlgebra.adjointAction g) (fun v g' hw => ⟨g' * star g, ?_, ?_⟩) v
  · refine ⟨mul_mem hw.1 (Unitary.star_mem hg), ?_⟩
    rw [groupAction_mul_apply, groupAction_star_groupAction hg]; exact hw.2
  · rw [star_mul, star_star, InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl

theorem adjointAction_star_diagonal_diagonalImagUnit {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) :
    InfinitesimalGaugeAlgebra.adjointAction (star ((![p, p], 1) : GaugeAmbientAlgebra 2 2)) diagonalImagUnit = conjImMatrix p 0 0 • diagonalImagUnit := by
  have hc : conjImMatrix p 0 0 * conjImMatrix p 0 0 = 1 := by rcases (conjImMatrix_first_column_of_normalizesImagI hp hN).1 with h | h <;> rw [h] <;> norm_num
  have e := adjointAction_star_adjointAction (diagonal_mem_unitary_of_norm_eq_one hp) diagonalImagUnit
  rw [adjointAction_diagonal_diagonalImagUnit hp hN, map_smul] at e
  conv_rhs => rw [← e]
  rw [smul_smul, hc, one_smul]

theorem transportedImagUnit_quaternionMul {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ) {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) (v : RepresentationSpace) :
    transportedImagUnit δ (bifundamentalDoubletFirstRep.quaternionMul p v) = conjImMatrix p 0 0 • transportedImagUnit δ v := by
  have hg := diagonal_mem_unitary_of_norm_eq_one hp
  have := transportedImagUnit_map_of_isSliceWitness_map hS _ (distSeedOrbit_quaternionMul hp hN) (conjImMatrix p 0 0 • ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra 2 2))
    (fun v g hw => ⟨((![p, p], 1) : GaugeAmbientAlgebra 2 2) * g, ?_, ?_⟩) v
  · simpa using this
  · have e : bifundamentalDoubletFirstRep.groupAction (((![p, p], 1) : GaugeAmbientAlgebra 2 2) * g) (bifundamentalDoubletFirstRep.quaternionMul p v) - firstRepBasePointAtOne =
        bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) (bifundamentalDoubletFirstRep.groupAction g v - firstRepBasePointAtOne)) := by
      rw [groupAction_mul_apply, groupAction_quaternionMul_apply, groupAction_quaternionMul_apply, map_sub, map_sub, quaternionMul_diagonal_basePoint_of_normalizesImagI hp hN]
    refine ⟨mul_mem hg hw.1, ?_, ?_⟩
    · rw [e]; exact quaternionMul_groupAction_mem_normalSlice hp hN hw.2.1
    · rw [e, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, hp, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg]; exact hw.2.2
  · rw [star_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, ContinuousLinearMap.mul_apply, adjointAction_star_diagonal_diagonalImagUnit hp hN, map_smul]; simp

theorem transportedImagUnit_bifundamentalSumConj {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ) (v : RepresentationSpace) :
    transportedImagUnit δ (bifundamentalSumConj v) = InfinitesimalGaugeAlgebra.conjFactorDifferential 0 (transportedImagUnit δ v) := by
  have CA := QuaternionicRepresentationFacts.conjFactorIsAutomorphism 2 2 0
  refine transportedImagUnit_map_of_isSliceWitness_map hS _ distSeedOrbit_bifundamentalSumConj (InfinitesimalGaugeAlgebra.conjFactorDifferential 0) (fun v g hw => ⟨star oneImaginaryUnitElement * GaugeAmbientAlgebra.conjFactor 0 g, ?_, ?_⟩) v
  · have e : bifundamentalDoubletFirstRep.groupAction (star oneImaginaryUnitElement * GaugeAmbientAlgebra.conjFactor 0 g) (bifundamentalSumConj v) - firstRepBasePointAtOne =
        bifundamentalDoubletFirstRep.groupAction (star oneImaginaryUnitElement) (bifundamentalSumConj (bifundamentalDoubletFirstRep.groupAction g v - firstRepBasePointAtOne)) := by
      rw [groupAction_mul_apply, ← bifundamentalSumConj_groupAction, map_sub, map_sub, bifundamentalSumConj_firstRepBasePointAtOne, groupAction_star_groupAction oneImaginaryUnitElement_mem_unitary]
    refine ⟨mul_mem (Unitary.star_mem oneImaginaryUnitElement_mem_unitary) ((CA.2.1 g).2.2 hw.1), ?_, ?_⟩
    · rw [e]; exact groupAction_bifundamentalSumConj_mem_normalSlice hw.2.1
    · rw [e, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (Unitary.star_mem oneImaginaryUnitElement_mem_unitary), norm_bifundamentalSumConj]; exact hw.2.2
  · rw [star_mul, star_star, InfinitesimalGaugeAlgebra.adjointAction_mul, ContinuousLinearMap.mul_apply, adjointAction_oneImaginaryUnitElement_diagonalImagUnit, CA.2.2.2.2.2.1,
      conjFactorDifferential_diagonalImagUnit, (CA.2.1 g).1]

end EquivariantTubeFunction
end MonopoleEquations
