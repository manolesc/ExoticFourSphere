import MonopoleEquations.ConnectionsAndCurvature.LeftMultiplicationQuaternionRepresentation
import MonopoleEquations.APrioriEstimates.ConformalStructureData
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurvatureTransform
open MonopoleEquations MonopoleEquations.SelfDualCurrentCovariance

variable {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}

theorem curvature_smul_const_eq_antisymmetrize {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (L : W →L[ℝ] W) (w : RealFourSpace → RealFourSpace) {x : RealFourSpace} (hw : DifferentiableAt ℝ w x) (i j : Fin 4) :
    curvature e (fun y i => w y i • L) x i j = (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) w x) i j) • L := by
  have hc : ∀ m : Fin 4, DifferentiableAt ℝ (fun y => w y m) x := fun m =>
    (piLpProj ℝ m).differentiableAt.comp x hw
  have hd : ∀ a m : Fin 4, e.directionalDeriv a (fun y => w y m • L) x = e.directionalDeriv a (fun y => w y m) x • L := by
    intro a m
    rw [Frame.directionalDeriv_smul (hc m) (differentiableAt_const L) a]; simp
  unfold curvature
  rw [hd i j, hd j i, antisymmetrize_apply, covariantDeriv_apply, covariantDeriv_apply,
    covariantDerivAlong_cotangentTensor_apply hw, covariantDerivAlong_cotangentTensor_apply hw]
  have h0 : ∀ a m : Fin 4, covariantDerivAlong e (0 : Connection ℝ) a (fun y => w y m) x = e.directionalDeriv a (fun y => w y m) x := by
    intro a m; simp [covariantDerivAlong]
  rw [h0, h0]
  have hcomm : (w x i • L) * (w x j • L) - (w x j • L) * (w x i • L) = 0 := by
    rw [smul_mul_smul, smul_mul_smul, mul_comm (w x i)]; exact sub_self _
  rw [hcomm, add_zero]
  simp_rw [← Frame.connectionCoeff_sub_swap e i j]
  simp only [sub_mul, sub_smul, Finset.sum_smul, smul_smul, Finset.sum_sub_distrib, smul_eq_mul]
  abel

theorem twistedConnection_leftMulQuaternionRep_eq (e : Frame) (A : GaugePotential r s) (θ : RealFourSpace → RealFourSpace) :
    (leftMulQuaternionRep r s).twistedConnection e A θ = fun y i => (fun z => e.connectionFormICoeff z + θ z) y i • (leftMulQuaternionRep r s).quaternionMul (imaginaryUnits 0) := by
  funext y i
  simp [QuaternionicRepresentation.twistedConnection, leftMulQuaternionRep_infinitesimalAction]

theorem differentiableAt_connectionFormICoeff_add_gradient {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (c : ℝ) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun z => e.connectionFormICoeff z + e.scaledComplexGradient c f z) x := by
  have hsig : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
    refine contDiffOn_toLp fun j => ?_
    have h1 : ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y j) U := contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm j
    refine ((contDiffOn_const (c := imaginaryUnits 0)).inner ℝ h1).congr fun y _ => ?_
    rw [← MonopoleEquations.QuaternionicConnectionTensor.imCoords_eq_inner]; rfl
  exact ((hsig.add (contDiffOn_scaledComplexGradient c he hf)).contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt
    (by simp)

theorem antisymmetrize_covariantDeriv_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties]
    [Fact SelfDualCurrentIdentities] {f f' : RealFourSpace → ℝ} (c : ℝ) (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + e.scaledComplexGradient c f y) x) i j = conjImMatrix (k x).1 0 0 *
      ∑ m, ∑ l, leftRightMulMatrix (k x).1 (k x).2.1 i m * leftRightMulMatrix (k x).1 (k x).2.1 j l *
        antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun y => e'.connectionFormICoeff y + e'.scaledComplexGradient c f' y) (ψ x)) m l := by
  have hP : (leftMulQuaternionRep r s).IsQuaternionicUnitary := leftMulQuaternionRep_isQuaternionicUnitary
  obtain ⟨hp, hq, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  have hNx := hN x hx
  obtain ⟨-, -, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI hNx hp
  have he := hT.isLocalIsometry.source_smoothOn
  have he' := hT.isLocalIsometry.target_smoothOn
  have hf : ContDiffOn ℝ ∞ f U :=
    (hf'.comp hT.isLocalIsometry.contDiffOn hT.isLocalIsometry.mapsTo).congr fun y hy => hfe y hy
  have hA : ContDiffOn ℝ ∞ (transitionPotential e ψ k (0 : GaugePotential r s)) U :=
    (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential hT contDiffOn_const
  have hθ := contDiffOn_scaledComplexGradient c he hf
  have hθ' := contDiffOn_scaledComplexGradient c he' hf'
  have cw := (Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature hP he hA hθ
  have cw' := (Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature (A := (0 : GaugePotential r s)) hP he' contDiffOn_const hθ'
  have hpar := isParallel_twistedConnection_pullback (P := leftMulQuaternionRep r s) (A := transitionPotential e ψ k 0) (A' := 0) c hP hT hN hf' hfe
    (fun _ _ => rfl)
  have hpull := ((Fact.out : LocalIsometryNaturality).isMetricOn_pullback (Γ' := (leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f'))
    hT.isLocalIsometry).1 cw'.1.contDiffOn
  have hcurv := (Fact.out : ParallelMapProperties).curvature_comp_eq_comp_curvature he hpull cw.1.contDiffOn hpar x hx i j
  have hcp := (Fact.out : NaturalUnderLocalIsometry).curvature_pullback hT.isLocalIsometry cw'.1.contDiffOn x hx i j
  rw [hcp] at hcurv
  have hψx : ψ x ∈ U' := hT.isLocalIsometry.mapsTo hx
  rw [twistedConnection_leftMulQuaternionRep_eq e (transitionPotential e ψ k 0), curvature_smul_const_eq_antisymmetrize e _ _ (differentiableAt_connectionFormICoeff_add_gradient c he hf hx)] at hcurv
  rw [twistedConnection_leftMulQuaternionRep_eq e' 0] at hcurv
  simp_rw [curvature_smul_const_eq_antisymmetrize e' _ _ (differentiableAt_connectionFormICoeff_add_gradient c he' hf' hψx)] at hcurv
  have key := congrArg (fun L : ℍ →L[ℝ] ℍ => L 1) hcurv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, QuaternionicRepresentation.positiveAction, leftMulQuaternionRep_quaternionMul, leftMulQuaternionRep_groupAction, mul_one, map_sum, map_smul] at key
  rw [imaginaryUnits_zero_mul_of_normalizesImagI hNx hp, smul_smul] at key
  simp only [smul_smul, ← Finset.sum_smul] at key
  have hne : (k x).1 * imaginaryUnits 0 ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.1 (by rw [hp]; norm_num)) (norm_ne_zero_iff.1 (by rw [norm_imaginaryUnits]; norm_num))
  have k2 := smul_left_injective ℝ hne key
  simp only [show SpinGaugeMonoid.frameChange k x = leftRightMulCLM (star (k x).1) (star (k x).2.1) from rfl, leftRightMulCLM_star_single_apply] at k2
  rw [← k2]
  linear_combination (-(antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + e.scaledComplexGradient c f y) x) i j)) * h00

def antiSelfDualCoeff (a : Fin 3) (i j : Fin 4) : ℝ := imCoords (star (quaternionBasis i) * quaternionBasis j) a

set_option maxHeartbeats 1600000 in
theorem sum_antiSelfDualCoeff_mul_leftRightMulMatrix (p q : ℍ) (a : Fin 3) (k l : Fin 4) :
    ∑ i, ∑ j, antiSelfDualCoeff a i j * leftRightMulMatrix p q i k * leftRightMulMatrix p q j l =
      (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) * ∑ b, conjImMatrix q a b * antiSelfDualCoeff b k l := by
  fin_cases a <;> fin_cases k <;> fin_cases l <;>
    simp [antiSelfDualCoeff, leftRightMulMatrix, conjImMatrix, quaternionCoords, imCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Fin.sum_univ_three, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem two_mul_selfDualPart_eq_sum (F : CotangentTensor (CotangentTensor ℝ)) (sk : ∀ i j, F j i = -F i j) (a : Fin 3) :
    2 * selfDualComponents ℝ F a = ∑ i, ∑ j, selfDualFormCoeff a i j * F i j := by
  have d : ∀ i, F i i = 0 := fun i => by linarith [sk i i]
  fin_cases a <;>
    simp [selfDualComponents, piLpCLM_apply, selfDualFormCoeff, imCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, d, sk 1 0, sk 2 0, sk 3 0, sk 2 1, sk 3 1, sk 3 2] <;> ring

theorem two_mul_antiSelfDualPart_eq_sum (F : CotangentTensor (CotangentTensor ℝ)) (sk : ∀ i j, F j i = -F i j) (a : Fin 3) :
    2 * antiSelfDualComponents ℝ F a = ∑ i, ∑ j, antiSelfDualCoeff a i j * F i j := by
  have d : ∀ i, F i i = 0 := fun i => by linarith [sk i i]
  fin_cases a <;>
    simp [antiSelfDualComponents, piLpCLM_apply, antiSelfDualCoeff, imCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, d, sk 1 0, sk 2 0, sk 3 0, sk 2 1, sk 3 1, sk 3 2] <;> ring

theorem sum_sum_mul_sum_sum_mul_mul_eq_sum_sum (w L : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, w i j * ∑ m, ∑ l, L i m * L j l * Z m l =
      ∑ m, ∑ l, (∑ i, ∑ j, w i j * L i m * L j l) * Z m l := by
  simp only [Fin.sum_univ_four]; ring

end MonopoleEquations.SelfDualCurvatureTransform
