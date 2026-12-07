import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
import MonopoleEquations.ConnectionsAndCurvature.TwoFormFrameComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PlurisubharmonicPotential

theorem complexStructure_apply_zero (v : RealFourSpace) : complexStructure v 0 = -v 1 := by simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem complexStructure_apply_one (v : RealFourSpace) : complexStructure v 1 = v 0 := by simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem complexStructure_apply_two (v : RealFourSpace) : complexStructure v 2 = -v 3 := by simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem complexStructure_apply_three (v : RealFourSpace) : complexStructure v 3 = v 2 := by simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]

theorem complexStructure_complexStructure (v : RealFourSpace) : complexStructure (complexStructure v) = -v := by
  ext k; fin_cases k <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]

theorem complexStructureCLM_apply (v : RealFourSpace) : complexStructureCLM v = complexStructure v := rfl

theorem complexStructure_single_zero : complexStructure (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 1 (1 : ℝ) := by ext k; fin_cases k <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, EuclideanSpace.single_apply]
theorem complexStructure_single_one : complexStructure (EuclideanSpace.single 1 (1 : ℝ)) = -EuclideanSpace.single 0 (1 : ℝ) := by ext k; fin_cases k <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, EuclideanSpace.single_apply]
theorem complexStructure_single_two : complexStructure (EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 3 (1 : ℝ) := by ext k; fin_cases k <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, EuclideanSpace.single_apply]
theorem complexStructure_single_three : complexStructure (EuclideanSpace.single 3 (1 : ℝ)) = -EuclideanSpace.single 2 (1 : ℝ) := by ext k; fin_cases k <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, EuclideanSpace.single_apply]

theorem exists_isOpen_contDiffOn_and_posDef [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] {u : RealFourSpace → ℝ} {x : RealFourSpace} (hu : IsSmoothNear u x) (hp : complexSecondDeriv u x ∈ posDefOperators) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ u U ∧ ∀ y ∈ U, complexSecondDeriv u y ∈ posDefOperators := by
  set T : Set RealFourSpace := {y | ContDiffAt ℝ ∞ u y ∧ complexSecondDeriv u y ∈ positiveDefiniteOperators}
  have hc : ContinuousAt (complexSecondDeriv u) x := ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv hu).self_of_nhds.continuousAt
  have hT : T ∈ 𝓝 x := by
    have h2 : complexSecondDeriv u ⁻¹' positiveDefiniteOperators ∈ 𝓝 x := hc.preimage_mem_nhds ((Fact.out : InverseSqrtProperties).isOpen_posSymmPart.mem_nhds hp.2)
    filter_upwards [hu, h2] with y h1 h2 using ⟨h1, h2⟩
  refine ⟨interior T, isOpen_interior, mem_interior_iff_mem_nhds.mpr hT,
    fun y hy => (interior_subset hy).1.contDiffWithinAt, fun y hy => ⟨?_, (interior_subset hy).2⟩⟩
  have hs : IsSmoothNear u y := Filter.mem_of_superset (isOpen_interior.mem_nhds hy) fun z hz => (interior_subset hz).1
  exact ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear hs).1

def conjugateDifferentialForm (u : RealFourSpace → ℝ) (y : RealFourSpace) : RealFourSpace →L[ℝ] ℝ := (-(1 / 4 : ℝ)) • (fderiv ℝ u y).comp complexStructureCLM

theorem contDiffOn_conjugateDifferentialForm {u : RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (conjugateDifferentialForm u) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by simp)
  exact (h1.clm_comp contDiffOn_const).const_smul _

theorem fderiv_conjugateDifferentialForm_apply {u : RealFourSpace → ℝ} {x : RealFourSpace} (hd : DifferentiableAt ℝ (fderiv ℝ u) x) (v w : RealFourSpace) :
    fderiv ℝ (conjugateDifferentialForm u) x v w = -(1 / 4) * fderiv ℝ (fderiv ℝ u) x v (complexStructure w) := by
  have h := (hd.hasFDerivAt.clm_comp (hasFDerivAt_const complexStructureCLM x)).const_smul (-(1 / 4 : ℝ))
  rw [show conjugateDifferentialForm u = (-(1 / 4 : ℝ)) • fun y => (fderiv ℝ u y).comp complexStructureCLM from rfl, h.fderiv]
  simp [complexStructureCLM_apply]

theorem antisymmetrize_covariantDeriv_conjugateDifferentialForm [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] {u : RealFourSpace → ℝ} {U : Set RealFourSpace} {x : RealFourSpace}
    (he : (potentialFrame u).IsSmoothOn U) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ y ∈ U, complexSecondDeriv u y ∈ posDefOperators) (hx : x ∈ U) (i j : Fin 4) :
    antisymmetrize ℝ (covariantDeriv (potentialFrame u) (Connection.cotangentTensor 0 (potentialFrame u)) (frameComponents (potentialFrame u) (conjugateDifferentialForm u)) x) i j =
      (1 / 2) * ⟪complexStructure (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫ := by
  have hα := contDiffOn_conjugateDifferentialForm hU hu
  rw [RadialHomotopyIntegral.antisymmetrize_covariantDeriv_frameComponents he hα hx i j]
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_of_isOpen hU FrameVectorFieldBracket.infty_add_one_le : ContDiffOn ℝ ∞ (fderiv ℝ u) U).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_conjugateDifferentialForm_apply hd, fderiv_conjugateDifferentialForm_apply hd]
  have hsm : IsSmoothNear u x := Filter.mem_of_superset (hU.mem_nhds hx) fun z hz => hu.contDiffAt (hU.mem_nhds hz)
  have hsym := (hu.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt FrameVectorFieldBracket.minSmoothness_two_le_infty
  have hL := hpos x hx
  have hJ := ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear hsm).2
  have hcomm := (Fact.out : InverseSqrtProperties).invSqrt_comm_of_comm (complexSecondDeriv u x) hL hJ
  have hin := ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem (complexSecondDeriv u x) hL).2.2.2.2
  have hvec : ∀ k, (potentialFrame u).basisVector k x = inverseSqrt (complexSecondDeriv u x) (EuclideanSpace.single k (1 : ℝ)) := fun k => rfl
  rw [hvec, hvec, ← hin (complexStructure (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)), hcomm, (Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq hsm, complexStructure_complexStructure]
  simp only [map_neg, ContinuousLinearMap.neg_apply]
  rw [hsym (inverseSqrt (complexSecondDeriv u x) (EuclideanSpace.single j (1 : ℝ))) (complexStructure (inverseSqrt (complexSecondDeriv u x) (EuclideanSpace.single i (1 : ℝ))))]
  ring

theorem selfDualPart_eq_and_antiSelfDualPart_eq_zero_of_eq_inner (M : CotangentTensor (CotangentTensor ℝ)) (h : ∀ i j, M i j = (1 / 2) * ⟪complexStructure (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫) :
    selfDualComponents ℝ M = unitSelfDualI ∧ antiSelfDualComponents ℝ M = 0 := by
  have hJ : ∀ i j, ⟪complexStructure (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫ = complexStructure (EuclideanSpace.single i (1 : ℝ)) j := fun i j => by simp [EuclideanSpace.inner_single_right]
  refine ⟨?_, ?_⟩ <;> ext a <;> fin_cases a <;>
    simp [selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, unitSelfDualI, h, hJ, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, EuclideanSpace.single_apply] <;> norm_num

theorem connectionFormICoeff_add_scaledComplexGradient_eq [Fact InverseSqrtProperties] [Fact ComplexSecondDerivCalculus] {u : RealFourSpace → ℝ} {U : Set RealFourSpace} {y : RealFourSpace} (c : ℝ)
    (he : (potentialFrame u).IsSmoothOn U) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ y ∈ U, complexSecondDeriv u y ∈ posDefOperators) (hy : y ∈ U)
    (hs : (potentialFrame u).connectionFormICoeff y + (potentialFrame u).scaledComplexGradient (1 / 4) (fun y => Real.log ((potentialFrame u).volumeDensity y)) y = 0) :
    (potentialFrame u).connectionFormICoeff y + (potentialFrame u).scaledComplexGradient (1 / 4) (fun y => Real.log ((potentialFrame u).volumeDensity y) - u y + c) y =
      frameComponents (potentialFrame u) (conjugateDifferentialForm u) y := by
  have hs' := eq_neg_of_add_eq_zero_left hs
  have hlv : DifferentiableAt ℝ (fun y => Real.log ((potentialFrame u).volumeDensity y)) y :=
    ((he.contDiffOn_volumeDensity.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).log (he.volumeDensity_pos hy).ne'
  have hud : DifferentiableAt ℝ u y := (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hf : fderiv ℝ (fun y => Real.log ((potentialFrame u).volumeDensity y) - u y + c) y =
      fderiv ℝ (fun y => Real.log ((potentialFrame u).volumeDensity y)) y - fderiv ℝ u y := by
    rw [fderiv_add_const]; exact (hlv.hasFDerivAt.sub hud.hasFDerivAt).fderiv
  have hsm : IsSmoothNear u y := Filter.mem_of_superset (hU.mem_nhds hy) fun z hz => hu.contDiffAt (hU.mem_nhds hz)
  have hJc : ∀ w, complexStructure (potentialFrame u y w) = potentialFrame u y (complexStructure w) := fun w =>
    ((Fact.out : InverseSqrtProperties).invSqrt_comm_of_comm _ (hpos y hy) ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear hsm).2 w).symm
  have key : ∀ k, frameComponents (potentialFrame u) (conjugateDifferentialForm u) y k = -(1 / 4) * fderiv ℝ u y (potentialFrame u y (complexStructure (EuclideanSpace.single k (1 : ℝ)))) :=
    fun k => by
      simp only [RadialHomotopyIntegral.frameComponents_apply, conjugateDifferentialForm, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, complexStructureCLM_apply, Frame.basisVector, hJc, smul_eq_mul]
  rw [hs']
  ext k
  rw [key]
  fin_cases k <;> simp [complexStructure_single_zero, complexStructure_single_one, complexStructure_single_two, complexStructure_single_three, Frame.scaledComplexGradient, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hf, Frame.basisVector] <;> ring

end PlurisubharmonicPotential
end MonopoleEquations
