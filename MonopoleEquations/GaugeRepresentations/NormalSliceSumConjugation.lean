import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.SeedOrbitSliceDistance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantTubeFunction

theorem quaternionMul_apply_apply (p : ℍ) (w : RepresentationSpace) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.quaternionMul p w i = p * w i := rfl

theorem diagonal_mem_unitary_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : ((![p, p], 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]; exact ⟨fun a => by fin_cases a <;> simpa, fun b => by simp⟩

def oneImaginaryUnitElement : GaugeAmbientAlgebra 2 2 := (![1, imaginaryUnits 0], 1)
theorem oneImaginaryUnitElement_mem_unitary : oneImaginaryUnitElement ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]; exact ⟨fun a => by fin_cases a <;> simp [oneImaginaryUnitElement, norm_imaginaryUnits], fun b => by simp [oneImaginaryUnitElement]⟩

theorem quaternionMul_diagonal_basePoint_of_re_imI_eq_zero (p : ℍ) (hp : ‖p‖ = 1) (hR : p.re = 0) (hI : p.imI = 0) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) firstRepBasePointAtOne) = firstRepBasePointAtOne := by
  have hu : p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    have := quaternion_norm_sq_eq_coords p; rw [hp, hR, hI] at this; linarith
  have hu2 : (p.imJ ^ 2 + p.imK ^ 2) ^ 2 = 1 := by rw [hu]; norm_num
  ext i : 1
  rw [quaternionMul_apply_apply]
  rcases i with ⟨a, k⟩ | b
  · rw [FirstRepBasePoint.groupAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [firstRepBasePointAtOne, FirstRepBasePoint.firstRepBasePoint_inl, conjImMatrix, imCoords, complexMulMatrix, FirstRepBasePoint.seedBifundamentalBlock, FirstRepBasePoint.seedDoubletBlock, quaternion_inner_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hR, hI] <;> ext <;> simp [hR, hI, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      first | ring1 | (right; ring1) | (left; ring1) | linear_combination hu | linear_combination hu2 | linear_combination (1 / √2) * hu2
  · rw [FirstRepBasePoint.groupAction_inr]
    fin_cases b <;> simp [firstRepBasePointAtOne, FirstRepBasePoint.apply_inr, complexMulMatrix, FirstRepBasePoint.seedBifundamentalBlock, FirstRepBasePoint.seedDoubletBlock, quaternion_inner_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hR, hI] <;> ext <;> simp [hR, hI, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      first | ring1 | (right; ring1) | (left; ring1) | linear_combination hu | linear_combination hu2

theorem quaternionMul_diagonal_basePoint_of_normalizesImagI {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) firstRepBasePointAtOne) = firstRepBasePointAtOne := by
  rcases hN with ⟨hJ, hK⟩ | ⟨hR, hI⟩
  · exact (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.2.2.2 p hp hJ hK
  · exact quaternionMul_diagonal_basePoint_of_re_imI_eq_zero p hp hR hI

theorem conjImMatrix_apply_zero (p : ℍ) (k : Fin 3) : conjImMatrix p k 0 = ![p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2,
    2 * (p.imI * p.imJ + p.re * p.imK), 2 * (p.imI * p.imK - p.re * p.imJ)] k := by
  fin_cases k <;> simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem conjImMatrix_first_column_of_normalizesImagI {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) :
    (conjImMatrix p 0 0 = 1 ∨ conjImMatrix p 0 0 = -1) ∧ ∀ k, conjImMatrix p k 0 = if k = 0 then conjImMatrix p 0 0 else 0 := by
  have hn := quaternion_norm_sq_eq_coords p; rw [hp] at hn
  rcases hN with ⟨hJ, hK⟩ | ⟨hR, hI⟩
  · refine ⟨Or.inl ?_, fun k => ?_⟩
    · rw [conjImMatrix_apply_zero]; simp [hJ, hK] at hn ⊢ <;> linarith
    · fin_cases k <;> simp [conjImMatrix_apply_zero, hJ, hK]
  · refine ⟨Or.inr ?_, fun k => ?_⟩
    · rw [conjImMatrix_apply_zero]; simp [hR, hI] at hn ⊢ <;> linarith
    · fin_cases k <;> simp [conjImMatrix_apply_zero, hR, hI]

theorem diagonalImagUnit_inl (a : Fin 2) (l : Fin 3) : diagonalImagUnit (.inl (a, l)) = if l = 0 then 1 else 0 := by
  fin_cases a <;> fin_cases l <;> simp [diagonalImagUnit, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]
theorem diagonalImagUnit_inr (b : Fin 2) : diagonalImagUnit (.inr b) = 0 := by
  simp [diagonalImagUnit, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]

theorem adjointAction_diagonalImagUnit_eq_smul (g : GaugeAmbientAlgebra 2 2) (c : ℝ) (h : ∀ a k, conjImMatrix (g.1 a) k 0 = if k = 0 then c else 0) :
    InfinitesimalGaugeAlgebra.adjointAction g diagonalImagUnit = c • diagonalImagUnit := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
    simp only [diagonalImagUnit_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      PiLp.smul_apply, smul_eq_mul, h]
    try (split_ifs <;> simp)
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]; simp [diagonalImagUnit_inr]

theorem adjointAction_diagonal_diagonalImagUnit {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) :
    InfinitesimalGaugeAlgebra.adjointAction ((![p, p], 1) : GaugeAmbientAlgebra 2 2) diagonalImagUnit = conjImMatrix p 0 0 • diagonalImagUnit :=
  adjointAction_diagonalImagUnit_eq_smul _ _ fun a k => by fin_cases a <;> exact (conjImMatrix_first_column_of_normalizesImagI hp hN).2 k

theorem adjointAction_oneImaginaryUnitElement_diagonalImagUnit : InfinitesimalGaugeAlgebra.adjointAction oneImaginaryUnitElement diagonalImagUnit = diagonalImagUnit := by
  have := adjointAction_diagonalImagUnit_eq_smul oneImaginaryUnitElement 1 fun a k => by
    fin_cases a <;> fin_cases k <;> simp [oneImaginaryUnitElement, conjImMatrix_apply_zero, conjImMatrix_one, imaginaryUnits]
  rwa [one_smul] at this

theorem conjFactorDifferential_diagonalImagUnit : InfinitesimalGaugeAlgebra.conjFactorDifferential 0 diagonalImagUnit = diagonalImagUnit := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · simp [InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale_apply, GaugeAlgebraBasisIndex.factor]
  · simp [InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale_apply, diagonalImagUnit_inr]

theorem map_mem_normalSlice_of_isometry (M : RepresentationSpace →L[ℝ] RepresentationSpace) (hM : ∀ x y, ⟪M x, M y⟫ = ⟪x, y⟫)
    (hr : ∀ ξ, ∃ ξ', M (bifundamentalDoubletFirstRep.infinitesimalAction ξ' firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne) {φ : RepresentationSpace} (hφ : φ ∈ normalSlice) :
    M φ ∈ normalSlice := by
  intro ξ
  obtain ⟨ξ', e⟩ := hr ξ
  rw [← e, hM]; exact hφ ξ'

theorem quaternionMul_groupAction_mem_normalSlice {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) {φ : RepresentationSpace} (hφ : φ ∈ normalSlice) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) φ) ∈ normalSlice := by
  have hg := diagonal_mem_unitary_of_norm_eq_one hp
  refine map_mem_normalSlice_of_isometry (bifundamentalDoubletFirstRep.quaternionMul p ∘L bifundamentalDoubletFirstRep.groupAction (![p, p], 1)) (fun x y => ?_) (fun ξ => ?_) hφ
  · simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_quaternionMul, hp, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hg]; ring
  · refine ⟨InfinitesimalGaugeAlgebra.adjointAction (star ((![p, p], 1) : GaugeAmbientAlgebra 2 2)) ξ, ?_⟩
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [groupAction_infinitesimalAction_apply hg, adjointAction_adjointAction_star hg, ← infinitesimalAction_quaternionMul_apply, quaternionMul_diagonal_basePoint_of_normalizesImagI hp hN]

theorem bifundamentalSumConj_isConjFactorLift : bifundamentalDoubletFirstRep.IsConjFactorLift 0 bifundamentalSumConj := QuaternionicRepresentationFacts.repsHaveConjFactorLift.2.1
theorem bifundamentalSumConj_groupAction (g : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) : bifundamentalSumConj (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction (GaugeAmbientAlgebra.conjFactor 0 g) (bifundamentalSumConj v) := by
  have := congrArg (fun F => F v) (bifundamentalSumConj_isConjFactorLift.mul_groupAction_eq g); simpa using this
theorem bifundamentalSumConj_infinitesimalAction (ξ : InfinitesimalGaugeAlgebra 2 2) (v : RepresentationSpace) : bifundamentalSumConj (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) = bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential 0 ξ) (bifundamentalSumConj v) := by
  have := congrArg (fun F => F v) (bifundamentalSumConj_isConjFactorLift.mul_infinitesimalAction_eq ξ); simpa using this
theorem bifundamentalSumConj_bifundamentalSumConj (v : RepresentationSpace) : bifundamentalSumConj (bifundamentalSumConj v) = v := by
  have := congrArg (fun F => F v) bifundamentalSumConj_isConjFactorLift.mul_self_eq_one; simpa using this
theorem inner_bifundamentalSumConj (x y : RepresentationSpace) : ⟪bifundamentalSumConj x, bifundamentalSumConj y⟫ = ⟪x, y⟫ := by rw [bifundamentalSumConj_isConjFactorLift.inner_apply_comm, bifundamentalSumConj_bifundamentalSumConj]
theorem norm_bifundamentalSumConj (x : RepresentationSpace) : ‖bifundamentalSumConj x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_bifundamentalSumConj]
theorem bifundamentalSumConj_firstRepBasePointAtOne : bifundamentalSumConj firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction oneImaginaryUnitElement firstRepBasePointAtOne := by
  rw [firstRepBasePointAtOne, (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.2.2.1, oneImaginaryUnitElement, QuaternionicRepresentationFacts.basePointSignFlip 1]

theorem groupAction_bifundamentalSumConj_mem_normalSlice {φ : RepresentationSpace} (hφ : φ ∈ normalSlice) : bifundamentalDoubletFirstRep.groupAction (star oneImaginaryUnitElement) (bifundamentalSumConj φ) ∈ normalSlice := by
  have hg := Unitary.star_mem oneImaginaryUnitElement_mem_unitary
  refine map_mem_normalSlice_of_isometry (bifundamentalDoubletFirstRep.groupAction (star oneImaginaryUnitElement) ∘L bifundamentalSumConj) (fun x y => ?_) (fun ξ => ?_) hφ
  · simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hg, inner_bifundamentalSumConj]
  · refine ⟨InfinitesimalGaugeAlgebra.conjFactorDifferential 0 (InfinitesimalGaugeAlgebra.adjointAction oneImaginaryUnitElement ξ), ?_⟩
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [bifundamentalSumConj_infinitesimalAction, ((QuaternionicRepresentationFacts.conjFactorIsAutomorphism 2 2 0).2.2.2.1 _).2, bifundamentalSumConj_firstRepBasePointAtOne, groupAction_infinitesimalAction_apply hg, groupAction_star_groupAction oneImaginaryUnitElement_mem_unitary]
    rw [adjointAction_star_adjointAction oneImaginaryUnitElement_mem_unitary]

end EquivariantTubeFunction
end MonopoleEquations
