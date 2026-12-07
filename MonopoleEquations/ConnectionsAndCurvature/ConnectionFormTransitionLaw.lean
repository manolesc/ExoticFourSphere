import MonopoleEquations.ConnectionsAndCurvature.TransitionFunctionDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

variable {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}

theorem connectionFormJKPart_apply (e : Frame) (y : RealFourSpace) (j : Fin 4) : e.connectionFormJKPart y j = e.selfDualConnectionForm y j - e.connectionFormICoeff y j • imaginaryUnits 0 := by
  simp [Frame.connectionFormJKPart]
theorem connectionFormICoeff_apply (e : Frame) (y : RealFourSpace) (j : Fin 4) : e.connectionFormICoeff y j = (e.selfDualConnectionForm y j).imI := by
  simp [Frame.connectionFormICoeff]
theorem selfDualConnectionForm_re (e : Frame) (y : RealFourSpace) (j : Fin 4) : (e.selfDualConnectionForm y j).re = 0 := by
  have h := congrArg (fun z : ℍ => z.re) (Frame.star_selfDualConnectionForm e y j)
  simp at h; linarith
theorem connectionFormJKPart_re (e : Frame) (y : RealFourSpace) (j : Fin 4) : (e.connectionFormJKPart y j).re = 0 := by
  rw [connectionFormJKPart_apply]; simp [imaginaryUnits, selfDualConnectionForm_re]
theorem connectionFormJKPart_imI (e : Frame) (y : RealFourSpace) (j : Fin 4) : (e.connectionFormJKPart y j).imI = 0 := by
  rw [connectionFormJKPart_apply, connectionFormICoeff_apply]; simp [imaginaryUnits]
theorem re_eq_inner_one (z : ℍ) : z.re = ⟪(1 : ℍ), z⟫ := by simp [quaternion_inner_eq_coords]
theorem imI_eq_inner_imaginaryUnits_zero (z : ℍ) : z.imI = ⟪imaginaryUnits 0, z⟫ := by simp [quaternion_inner_eq_coords, imaginaryUnits]

theorem connectionForm_decomposition_of_isTransition [Fact ConnectionTransitionCovariance] (hT : IsTransition e U e' U' ψ k) (hN : ∀ x ∈ U, NormalizesImagI (k x).1) {x : RealFourSpace}
    (hx : x ∈ U) (i : Fin 4) :
    e.connectionFormJKPart x i = ∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • ((k x).1 * e'.connectionFormJKPart (ψ x) j * star (k x).1) ∧
    e.connectionFormICoeff x i = conjImMatrix (k x).1 0 0 * ∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j * e'.connectionFormICoeff (ψ x) j -
      (e.directionalDeriv i (fun y => (k y).1) x * star (k x).1).imI := by
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  obtain ⟨hJ, hK⟩ := directionalDeriv_mul_star_imJ_imK_eq_zero hT hN hx i
  have hNx := hN x hx
  have hsp := ((Fact.out : ConnectionTransitionCovariance).connectionForm_eq_of_isTransition hT x hx i).1
  simp only [SpinGaugeMonoid.frameChange, leftRightMulCLM_star_single_apply] at hsp
  have hsum : ∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • e'.selfDualConnectionForm (ψ x) j =
      (∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j * e'.connectionFormICoeff (ψ x) j) • imaginaryUnits 0 +
        ∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • e'.connectionFormJKPart (ψ x) j := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [connectionFormJKPart_apply, smul_sub, mul_smul]; abel
  rw [hsum, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_imaginaryUnits_zero_mul_star_of_normalizesImagI hNx hp, smul_smul] at hsp
  have hKre : (∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • e'.connectionFormJKPart (ψ x) j).re = 0 := by
    rw [re_eq_inner_one, inner_sum]; simp [real_inner_smul_right, ← re_eq_inner_one, connectionFormJKPart_re]
  have hKI : (∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • e'.connectionFormJKPart (ψ x) j).imI = 0 := by
    rw [imI_eq_inner_imaginaryUnits_zero, inner_sum]; simp [real_inner_smul_right, ← imI_eq_inner_imaginaryUnits_zero, connectionFormJKPart_imI]
  obtain ⟨c1, c2⟩ := mul_mul_star_re_imI_eq_zero_of_normalizesImagI hNx hKre hKI
  have hre := selfDualConnectionForm_re e x i
  have hk : e.connectionFormJKPart x i = (k x).1 * (∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • e'.connectionFormJKPart (ψ x) j) * star (k x).1 := by
    have hDre : (e.directionalDeriv i (fun y => (k y).1) x * star (k x).1).re = 0 := by
      rw [hsp] at hre; simp [imaginaryUnits, c1] at hre ⊢; linarith
    rw [connectionFormJKPart_apply, connectionFormICoeff_apply]
    ext <;> simp [hsp, imaginaryUnits, hJ, hK, hDre, c1, c2]
  refine ⟨?_, ?_⟩
  · rw [hk, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc]
  · rw [connectionFormICoeff_apply, hsp]; simp [imaginaryUnits, c2]; ring

theorem connectionFormJKPart_eq_cotangentTensorMap_of_isTransition [Fact ConnectionTransitionCovariance] (hT : IsTransition e U e' U' ψ k) (hN : ∀ x ∈ U, NormalizesImagI (k x).1) {x : RealFourSpace}
    (hx : x ∈ U) : e.connectionFormJKPart x = pullbackTensorMap (SpinGaugeMonoid.frameChange k x)
      (ContinuousLinearMap.mulLeftRight ℝ ℍ (k x).1 (star (k x).1)) (e'.connectionFormJKPart (ψ x)) := by
  refine PiLp.ext fun i => ?_
  show _ = pullbackTensorMap (leftRightMulCLM (star (k x).1) (star (k x).2.1)) _ _ i
  rw [cotangentTensorMap_leftRightMulCLM_star_apply]; simp only [ContinuousLinearMap.mulLeftRight_apply]
  exact (connectionForm_decomposition_of_isTransition hT hN hx i).1

theorem covariantDeriv_zero_of_isTransition [Fact LocalIsometryNaturality] {f f' : RealFourSpace → ℝ} (hT : IsTransition e U e' U' ψ k) (hf' : ContDiffOn ℝ ∞ f' U')
    (hfe : ∀ x ∈ U, f x = f' (ψ x)) {x : RealFourSpace} (hx : x ∈ U) :
    covariantDeriv e (0 : Connection ℝ) f x = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) 1 (covariantDeriv e' (0 : Connection ℝ) f' (ψ x)) := by
  have hU : U ∈ 𝓝 x := hT.isLocalIsometry.source_smoothOn.isOpen.mem_nhds hx
  have hev : f =ᶠ[𝓝 x] fun y => f' (ψ y) := Filter.eventually_of_mem hU hfe
  have hd : DifferentiableAt ℝ f' (ψ x) := hT.isLocalIsometry.target_smoothOn.differentiableAt hf' (hT.isLocalIsometry.mapsTo hx)
  refine PiLp.ext fun i => ?_
  rw [cotangentTensorMap_apply]
  simp only [covariantDeriv_apply, covariantDerivAlong, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero,
    ContinuousLinearMap.one_apply]
  rw [Frame.directionalDeriv_congr hev, (Fact.out : LocalIsometryNaturality).directionalDeriv_comp hT.isLocalIsometry x hx hd i]

theorem cotangentTensorMap_leftRightMulCLM_star_one (p q : ℍ) (w : RealFourSpace) :
    pullbackTensorMap (leftRightMulCLM (star p) (star q)) (1 : ℝ →L[ℝ] ℝ) w = leftRightMulCLM p q w := by
  refine PiLp.ext fun m => ?_
  rw [cotangentTensorMap_leftRightMulCLM_star_apply]; simp [leftRightMulCLM, smul_eq_mul]

theorem leftRightMulMatrix_smul_left (c : ℝ) (a b : ℍ) (m n : Fin 4) : leftRightMulMatrix (c • a) b m n = c * leftRightMulMatrix a b m n := by
  unfold leftRightMulMatrix; rw [smul_mul_assoc, smul_mul_assoc]; fin_cases m <;> simp [quaternionCoords]

theorem leftRightMulCLM_smul_left (c : ℝ) (a b : ℍ) : leftRightMulCLM (c • a) b = c • leftRightMulCLM a b := by
  ext v m
  simp [leftRightMulCLM, leftRightMulMatrix_smul_left, Finset.mul_sum, mul_assoc]

theorem complexStructure_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) (q : ℍ) (w : RealFourSpace) :
    complexStructure (leftRightMulCLM p q w) = conjImMatrix p 0 0 • leftRightMulCLM p q (complexStructure w) := by
  have hA := (Fact.out : LeftRightMulIsDoubleCover).1
  unfold complexStructure
  rw [← ContinuousLinearMap.mul_apply, ← hA, imaginaryUnits_zero_mul_of_normalizesImagI hN hp, one_mul, leftRightMulCLM_smul_left,
    ← mul_one q, hA, mul_one]
  rfl

theorem scaledComplexGradient_eq_of_isTransition [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] {f f' : RealFourSpace → ℝ} (c : ℝ) (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) :
    e.scaledComplexGradient c f x = conjImMatrix (k x).1 0 0 • pullbackTensorMap (SpinGaugeMonoid.frameChange k x) 1 (e'.scaledComplexGradient c f' (ψ x)) := by
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  unfold Frame.scaledComplexGradient
  rw [covariantDeriv_zero_of_isTransition hT hf' hfe hx]
  rw [show SpinGaugeMonoid.frameChange k x = leftRightMulCLM (star (k x).1) (star (k x).2.1) from rfl]
  rw [cotangentTensorMap_leftRightMulCLM_star_one, cotangentTensorMap_leftRightMulCLM_star_one, complexStructure_leftRightMulCLM (hN x hx) hp, map_smul, smul_comm]

end MonopoleEquations.SelfDualCurrentCovariance
