import MonopoleEquations.ConnectionsAndCurvature.ConnectionFormTransitionLaw
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}

theorem twistedConnection_eq_positiveSpinorConnection_add (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (θ : RealFourSpace → RealFourSpace) (y : RealFourSpace) (i : Fin 4) :
    P.twistedConnection e A θ y i = P.positiveSpinorConnection e A y i + P.quaternionMul (θ y i • imaginaryUnits 0 - e.connectionFormJKPart y i) := by
  simp only [QuaternionicRepresentation.twistedConnection, QuaternionicRepresentation.positiveSpinorConnection, connectionFormJKPart_apply, map_sub, map_smul, add_smul]
  abel

theorem pullback_twistedConnection (P : QuaternionicRepresentation r s V) (e' : Frame) (A' : GaugePotential r s) (θ' : RealFourSpace → RealFourSpace) (ψ : RealFourSpace → RealFourSpace)
    (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) (i : Fin 4) :
    (P.twistedConnection e' A' θ').pullback ψ O x i = (P.positiveSpinorConnection e' A').pullback ψ O x i +
      P.quaternionMul (∑ j, O x (EuclideanSpace.single i 1) j • (θ' (ψ x) j • imaginaryUnits 0 - e'.connectionFormJKPart (ψ x) j)) := by
  simp only [Connection.pullback, twistedConnection_eq_positiveSpinorConnection_add, smul_add, Finset.sum_add_distrib, map_sum, map_smul]

theorem quaternionMul_conj_mul_groupAction_comm {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) {p : ℍ} (hp : ‖p‖ = 1) (g : GaugeAmbientAlgebra r s) (Δ : ℍ) :
    P.quaternionMul (p * Δ * star p) * (P.quaternionMul p * P.groupAction g) = (P.quaternionMul p * P.groupAction g) * P.quaternionMul Δ := by
  calc P.quaternionMul (p * Δ * star p) * (P.quaternionMul p * P.groupAction g) = P.quaternionMul (p * Δ * star p * p) * P.groupAction g := by
        rw [h.quaternionMul_mul (p * Δ * star p) p, ← mul_assoc]
    _ = P.quaternionMul p * P.quaternionMul Δ * P.groupAction g := by
        rw [mul_assoc (p * Δ), (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp, mul_one, h.quaternionMul_mul]
    _ = P.quaternionMul p * P.groupAction g * P.quaternionMul Δ := by rw [mul_assoc, ← h.groupAction_commute_quaternionMul, mul_assoc]

theorem scaledComplexGradient_sub_connectionFormJKPart_eq_conj [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] {f f' : RealFourSpace → ℝ} (c : ℝ)
    (hT : IsTransition e U e' U' ψ k) (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U')
    (hfe : ∀ x ∈ U, f x = f' (ψ x)) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    e.scaledComplexGradient c f x i • imaginaryUnits 0 - e.connectionFormJKPart x i = (k x).1 * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j •
      (e'.scaledComplexGradient c f' (ψ x) j • imaginaryUnits 0 - e'.connectionFormJKPart (ψ x) j)) * star (k x).1 := by
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  have hθ := congrArg (fun w : RealFourSpace => w i) (scaledComplexGradient_eq_of_isTransition c hT hN hf' hfe hx)
  simp only [PiLp.smul_apply, cotangentTensorMap_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at hθ
  simp only [show SpinGaugeMonoid.frameChange k x = leftRightMulCLM (star (k x).1) (star (k x).2.1) from rfl, leftRightMulCLM_star_single_apply] at hθ ⊢
  rw [hθ, (connectionForm_decomposition_of_isTransition hT hN hx i).1]
  have e1 : ∀ j, (k x).1 * (leftRightMulMatrix (k x).1 (k x).2.1 i j • (e'.scaledComplexGradient c f' (ψ x) j • imaginaryUnits 0 -
      e'.connectionFormJKPart (ψ x) j)) * star (k x).1 = leftRightMulMatrix (k x).1 (k x).2.1 i j • ((e'.scaledComplexGradient c f' (ψ x) j *
        conjImMatrix (k x).1 0 0) • imaginaryUnits 0 - (k x).1 * e'.connectionFormJKPart (ψ x) j * star (k x).1) := fun j => by
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_imaginaryUnits_zero_mul_star_of_normalizesImagI (hN x hx) hp, smul_smul]
  have hR : (k x).1 * (∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • (e'.scaledComplexGradient c f' (ψ x) j • imaginaryUnits 0 -
      e'.connectionFormJKPart (ψ x) j)) * star (k x).1 = ∑ j, leftRightMulMatrix (k x).1 (k x).2.1 i j • ((e'.scaledComplexGradient c f' (ψ x) j *
        conjImMatrix (k x).1 0 0) • imaginaryUnits 0 - (k x).1 * e'.connectionFormJKPart (ψ x) j * star (k x).1) := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => e1 j
  rw [hR]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
  congr 1
  rw [← Finset.sum_smul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem isParallel_twistedConnection_pullback [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] {P : QuaternionicRepresentation r s V} {A A' : GaugePotential r s}
    {f f' : RealFourSpace → ℝ} (c : ℝ) (hP : P.IsQuaternionicUnitary) (hT : IsTransition e U e' U' ψ k) (hN : ∀ x ∈ U, NormalizesImagI (k x).1)
    (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) :
    IsParallel e U ((P.twistedConnection e' A' (e'.scaledComplexGradient c f')).pullback ψ (SpinGaugeMonoid.frameChange k)) (P.twistedConnection e A (e.scaledComplexGradient c f))
      (fun x => P.positiveAction (k x)) := by
  have hpar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint hP hT hA).1
  refine ⟨hpar.contDiffOn, fun x hx i => ?_⟩
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  have h0 := hpar.frameDeriv_add_comp_eq_comp x hx i
  rw [twistedConnection_eq_positiveSpinorConnection_add, pullback_twistedConnection, scaledComplexGradient_sub_connectionFormJKPart_eq_conj c hT hN hf' hfe hx i, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ← add_assoc, h0]
  congr 1
  exact quaternionMul_conj_mul_groupAction_comm hP hp (k x).2.2 _

end MonopoleEquations.SelfDualCurrentCovariance
