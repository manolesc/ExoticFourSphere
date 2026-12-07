import MonopoleEquations.ConnectionsAndCurvature.WedgePairingExteriorDerivative
import MonopoleEquations.ConnectionsAndCurvature.AlgebraicCurvatureTensor
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WedgePairingCalculus

variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem covariantDeriv_comp {G : ℝ → ℝ} {f : RealFourSpace → ℝ} {y : RealFourSpace} (hG : DifferentiableAt ℝ G (f y))
    (hf : DifferentiableAt ℝ f y) :
    covariantDeriv e (0 : Connection ℝ) (fun z => G (f z)) y = deriv G (f y) • covariantDeriv e (0 : Connection ℝ) f y := by
  refine PiLp.ext fun i => ?_
  rw [covariantDeriv_zero_apply, PiLp.smul_apply, covariantDeriv_zero_apply, Frame.directionalDeriv_comp hG hf, fderiv_eq_smul_deriv]
  simp [mul_comm]

theorem wedgeOneForm_smul (c : ℝ) (v α : RealFourSpace) : wedgeOneForm (c • v) α = c • wedgeOneForm v α := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [wedgeOneForm_apply, PiLp.smul_apply, smul_eq_mul]
  ring

def identityTensor : CotangentTensor (CotangentTensor ℝ) := WithLp.toLp 2 fun j => EuclideanSpace.single j 1

theorem standardSymplecticForm_eq_cotangentTensorMap : standardSymplecticForm = pullbackTensorMap 1 (leftRightMulCLM (imaginaryUnits 0) 1) identityTensor := by
  refine PiLp.ext fun j => PiLp.ext fun k => ?_
  rw [cotangentTensorMap_one_apply, standardSymplecticForm_apply, show leftRightMulCLM (imaginaryUnits 0) 1 (identityTensor j) = complexStructure (identityTensor j) from rfl]
  fin_cases j <;> fin_cases k <;>
    simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, identityTensor, selfDualFormCoeff, quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]

theorem covariantDerivAlong_identityTensor_eq_zero (x : RealFourSpace) (i : Fin 4) :
    covariantDerivAlong e (((0 : Connection ℝ).cotangentTensor e).cotangentTensor e) i (fun _ => identityTensor) x = 0 := by
  refine PiLp.ext fun j => PiLp.ext fun k => ?_
  simp only [covariantDerivAlong, Frame.directionalDeriv_const, zero_add, Connection.cotangentTensor_apply, PiLp.sub_apply]
  simp [identityTensor, Pi.single_apply, e.connectionCoeff_swap_right i j k x]

theorem isClosedTwoFormOn_standardSymplecticForm (hPA : ParallelMapProperties) (hKC : ParallelComplexStructureIdentities) (he : e.IsSmoothOn U) (hK : e.HasParallelComplexStructureOn U) :
    IsClosedTwoFormOn e 0 U (fun _ => standardSymplecticForm) := by
  have hJ : IsParallel e U e.torsionFreeMetricConnection e.torsionFreeMetricConnection (fun _ => leftRightMulCLM (imaginaryUnits 0) 1) := (hKC.isParallelComplexStructure_iff e U).1 hK
  have hT : IsParallel e U (((0 : Connection ℝ).cotangentTensor e).cotangentTensor e) (((0 : Connection ℝ).cotangentTensor e).cotangentTensor e)
      (fun _ => pullbackTensorMap 1 (leftRightMulCLM (imaginaryUnits 0) 1)) := (hPA.isParallel_cotangentTensorMap he.isOpen hJ).1
  have hz : ∀ x ∈ U, ∀ i, covariantDeriv e (((0 : Connection ℝ).cotangentTensor e).cotangentTensor e) (fun _ => standardSymplecticForm) x i = 0 := by
    intro x hx i
    rw [covariantDeriv_apply, standardSymplecticForm_eq_cotangentTensorMap, show (fun _ : RealFourSpace => pullbackTensorMap 1 (leftRightMulCLM (imaginaryUnits 0) 1) identityTensor) =
      fun y => (fun _ => pullbackTensorMap 1 (leftRightMulCLM (imaginaryUnits 0) 1)) y ((fun _ => identityTensor) y) from rfl,
      hPA.covariantDerivAlong_map_eq he.isOpen hT x hx (differentiableAt_const _) i, covariantDerivAlong_identityTensor_eq_zero, map_zero]
  refine ⟨contDiffOn_const, fun x _ i j => ?_, fun x hx i j k => ?_⟩
  · rw [standardSymplecticForm_apply, standardSymplecticForm_apply]
    fin_cases i <;> fin_cases j <;>
      simp [selfDualFormCoeff, quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rw [hz x hx i, hz x hx j, hz x hx k]; simp

theorem contDiffOn_connectionFormICoeff (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
  refine contDiffOn_toLp fun i => ?_
  have h : (fun y => (e.selfDualConnectionForm y i).imI) = fun y => ⟪imaginaryUnits 0, e.selfDualConnectionForm y i⟫ := by
    funext y; rw [← QuaternionicConnectionTensor.imCoords_eq_inner]; rfl
  rw [h]
  exact contDiffOn_const.inner ℝ (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)

theorem contDiffOn_dcForm {f : RealFourSpace → ℝ} (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (dcForm e f) U :=
  (leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he contDiffOn_const hf)

theorem ddcForm_comp {f : RealFourSpace → ℝ} (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U)
    (F : ℝ → ℝ) (hF : ContDiffAt ℝ 2 F (f x)) :
    ddcForm e (fun y => F (f y)) x = deriv F (f x) • ddcForm e f x +
      deriv (deriv F) (f x) • wedgeOneForm (covariantDeriv e (0 : Connection ℝ) f x) (dcForm e f x) := by
  have hfc : ContinuousAt f x := (he.differentiableAt hf hx).continuousAt
  have hev1 : ∀ᶠ z in 𝓝 (f x), ContDiffAt ℝ 2 F z := hF.eventually (by simp)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ DifferentiableAt ℝ F (f y) := by
    filter_upwards [he.isOpen.mem_nhds hx, hfc.tendsto.eventually hev1] with y hy h2
    exact ⟨hy, h2.differentiableAt (by norm_num)⟩
  have hdc : dcForm e (fun y => F (f y)) =ᶠ[𝓝 x] fun y => deriv F (f y) • dcForm e f y := by
    filter_upwards [hev] with y ⟨hy, hFy⟩
    simp only [dcForm]
    rw [covariantDeriv_comp hFy (he.differentiableAt hf hy), complexStructure, map_smul]; rfl
  have hDF : ContDiffAt ℝ 1 (deriv F) (f x) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) (f x) := hF.fderiv_right (by norm_num)
    have h2 : deriv F = fun z => fderiv ℝ F z 1 := funext fun z => (fderiv_apply_one_eq_deriv).symm
    rw [h2]
    exact h1.clm_apply contDiffAt_const
  have hχ : DifferentiableAt ℝ (fun y => deriv F (f y)) x :=
    (hDF.differentiableAt (by norm_num)).comp x (he.differentiableAt hf hx)
  have hloc : ddcForm e (fun y => F (f y)) x = extDerivOneForm e 0 (fun y => deriv F (f y) • dcForm e f y) x := by
    simp only [ddcForm, extDerivOneForm, (covariantDeriv_congr hdc).eq_of_nhds]
  rw [hloc, extDerivOneForm_smul hχ (he.differentiableAt (contDiffOn_dcForm he hf) hx),
    covariantDeriv_comp (hDF.differentiableAt (by norm_num)) (he.differentiableAt hf hx), wedgeOneForm_smul]
  rfl

theorem scalarCurvature_conformalRescale_exp (hC : MetricConformalChange) (hSC : ScalarIdentities) {f : RealFourSpace → ℝ} (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) : ∀ x ∈ U,
    (e.conformalRescale fun y => Real.exp (f y)).scalarCurvature x = Real.exp (2 * f x) *
      (e.scalarCurvature x + 6 * divCovariantDeriv e (0 : Connection ℝ) f x - 6 * ‖covariantDeriv e (0 : Connection ℝ) f x‖ ^ 2) := by
  intro x hx
  have hφ : ContDiffOn ℝ ∞ (fun y => Real.exp (f y)) U := Real.contDiff_exp.comp_contDiffOn hf
  rw [(hC.scalarCurvature_conformalRescale he hφ (fun y _ => Real.exp_pos _) x hx).1,
    hSC.traceSecondCovariantDeriv_comp he hf x hx Real.contDiff_exp.contDiffAt,
    covariantDeriv_comp Real.differentiableAt_exp (he.differentiableAt hf hx), norm_smul, Real.norm_eq_abs,
    show Real.exp (2 * f x) = Real.exp (f x) ^ 2 by rw [two_mul, Real.exp_add, sq]]
  simp only [Real.deriv_exp, abs_of_pos (Real.exp_pos _)]
  ring

end WedgePairingCalculus
end MonopoleEquations
