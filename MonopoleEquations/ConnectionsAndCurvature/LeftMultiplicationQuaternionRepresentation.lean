import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionPullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

variable {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}

def leftMulQuaternionRep (r s : ℕ) : QuaternionicRepresentation r s ℍ := ⟨ContinuousLinearMap.mul ℝ ℍ, fun _ => 1⟩

@[simp] theorem leftMulQuaternionRep_quaternionMul (a v : ℍ) : (leftMulQuaternionRep r s).quaternionMul a v = a * v := rfl
@[simp] theorem leftMulQuaternionRep_groupAction (g : GaugeAmbientAlgebra r s) : (leftMulQuaternionRep r s).groupAction g = 1 := rfl

theorem leftMulQuaternionRep_isQuaternionicUnitary : (leftMulQuaternionRep r s).IsQuaternionicUnitary where
  quaternionMul_one := by ext v <;> simp
  quaternionMul_mul a b := by ext v <;> simp [mul_assoc]
  inner_quaternionMul_left a v w := by
    simp only [leftMulQuaternionRep_quaternionMul, quaternion_inner_eq_coords]
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]; ring
  contDiff_groupAction := contDiff_const
  groupAction_one := rfl
  groupAction_mul g h := by simp [leftMulQuaternionRep]
  inner_groupAction_left g v w := rfl
  groupAction_commute_quaternionMul g a := by simp [leftMulQuaternionRep]

theorem leftMulQuaternionRep_infinitesimalAction : (leftMulQuaternionRep r s).infinitesimalAction = 0 := by
  show fderiv ℝ (fun _ => (1 : ℍ →L[ℝ] ℍ)) 1 ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra = 0
  simp

theorem contDiffOn_scaledComplexGradient {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (c : ℝ) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.scaledComplexGradient c f) U := by
  have h1 : ContDiffOn ℝ ∞ (covariantDeriv e (0 : Connection ℝ) f) U := contDiffOn_covariantDeriv he contDiffOn_const hf
  exact ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn h1).const_smul (-c)

theorem sum_sum_smul_eq_of_antisymm {X : Type} [AddCommGroup X] [Module ℝ X] (R : Fin 4 → Fin 4 → X)
    (sk : ∀ a b, R b a = -R a b) (C : Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, C a b • R a b = (C 0 1 - C 1 0) • R 0 1 + (C 0 2 - C 2 0) • R 0 2 +
      (C 0 3 - C 3 0) • R 0 3 + (C 1 2 - C 2 1) • R 1 2 + (C 1 3 - C 3 1) • R 1 3 +
      (C 2 3 - C 3 2) • R 2 3 := by
  have d : ∀ a, R a a = 0 := fun a => by
    have := sk a a
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at this
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  simp only [Fin.sum_univ_four, d, smul_zero, sk 0 1, sk 0 2, sk 0 3, sk 1 2, sk 1 3, sk 2 3]
  module

theorem twistSelfDualCurvature_apply_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties]
    [Fact CurvatureIdentities] [Fact SelfDualCurrentIdentities] {f f' : RealFourSpace → ℝ} (c : ℝ) (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) : e.twistSelfDualCurvature (e.scaledComplexGradient c f) x 0 = e'.twistSelfDualCurvature (e'.scaledComplexGradient c f') (ψ x) 0 := by
  have hP : (leftMulQuaternionRep r s).IsQuaternionicUnitary := leftMulQuaternionRep_isQuaternionicUnitary
  obtain ⟨hp, hq, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  have hNx := hN x hx
  obtain ⟨h01, h02, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI hNx hp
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
  have hcurv := (Fact.out : ParallelMapProperties).curvature_comp_eq_comp_curvature he hpull cw.1.contDiffOn hpar x hx
  have hcp := (Fact.out : NaturalUnderLocalIsometry).curvature_pullback hT.isLocalIsometry cw'.1.contDiffOn x hx
  have sk := (Fact.out : CurvatureIdentities).curvature_swap e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x)
  have hX : curvature e (((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')).pullback ψ (SpinGaugeMonoid.frameChange k)) x 0 1 +
      curvature e (((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')).pullback ψ (SpinGaugeMonoid.frameChange k)) x 2 3 =
      conjImMatrix (k x).1 0 0 • (curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 0 1 +
        curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 2 3) := by
    rw [hcp 0 1, hcp 2 3, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← add_smul]
    rw [sum_sum_smul_eq_of_antisymm _ (fun a b => sk a b)]
    simp only [show SpinGaugeMonoid.frameChange k x = leftRightMulCLM (star (k x).1) (star (k x).2.1) from rfl, leftRightMulCLM_star_single_apply]
    have hw := sum_sum_selfDualFormCoeff_leftRightMulMatrix_of_norm_right (k x).1 hq 0
    have f01 := hw 0 1
    have f02 := hw 0 2
    have f03 := hw 0 3
    have f12 := hw 1 2
    have f13 := hw 1 3
    have f23 := hw 2 3
    simp [Fin.sum_univ_four, Fin.sum_univ_three, selfDualFormCoeff, imCoords, quaternionBasis, h01, h02,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at f01 f02 f03 f12 f13 f23
    linear_combination (norm := module) f01 • curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 0 1 + f02 • curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 0 2 + f03 • curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 0 3 +
      f12 • curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 1 2 + f13 • curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 1 3 + f23 • curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 2 3
  have hcomb : (curvature e ((leftMulQuaternionRep r s).twistedConnection e (transitionPotential e ψ k 0) (e.scaledComplexGradient c f)) x 0 1 +
      curvature e ((leftMulQuaternionRep r s).twistedConnection e (transitionPotential e ψ k 0) (e.scaledComplexGradient c f)) x 2 3) ∘L (leftMulQuaternionRep r s).positiveAction (k x) =
      (leftMulQuaternionRep r s).positiveAction (k x) ∘L (conjImMatrix (k x).1 0 0 •
        (curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 0 1 +
          curvature e' ((leftMulQuaternionRep r s).twistedConnection e' 0 (e'.scaledComplexGradient c f')) (ψ x) 2 3)) := by
    rw [← hX, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hcurv 0 1, hcurv 2 3]
  have hP0 := cw.2 x hx 0
  have hP0' := cw'.2 (ψ x) (hT.isLocalIsometry.mapsTo hx) 0
  have e0 : ∀ (e : Frame) (Γ : Connection ℍ) (y : RealFourSpace), selfDualCurvature e Γ y 0 = curvature e Γ y 0 1 + curvature e Γ y 2 3 :=
    fun _ _ _ => rfl
  rw [e0] at hP0 hP0'
  rw [hP0, hP0', leftMulQuaternionRep_infinitesimalAction] at hcomb
  have key := congrArg (fun L : ℍ →L[ℝ] ℍ => L 1) hcomb
  simp [QuaternionicRepresentation.positiveAction] at key
  rw [imaginaryUnits_zero_mul_of_normalizesImagI hNx hp, smul_smul, smul_smul] at key
  have hne : (k x).1 * imaginaryUnits 0 ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.1 (by rw [hp]; norm_num)) (norm_ne_zero_iff.1 (by rw [norm_imaginaryUnits]; norm_num))
  have k2 := smul_left_injective ℝ hne key
  have hε : conjImMatrix (k x).1 0 0 ≠ 0 := by intro h0; rw [h0] at h00; norm_num at h00
  exact mul_right_cancel₀ hε (by rw [k2, mul_comm])

end MonopoleEquations.SelfDualCurrentCovariance
