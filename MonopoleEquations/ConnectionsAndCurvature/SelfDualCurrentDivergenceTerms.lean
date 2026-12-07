import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentIdentity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem divergence_zero_eq_sum {e : Frame} {w : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hw : DifferentiableAt ℝ w x) :
    divergence e (0 : Connection ℝ) w x = ∑ i, (e.directionalDeriv i (fun y => w y i) x - ∑ k, e.connectionCoeff i i k x * w x k) := by
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hw]
  simp [covariantDerivAlong]

theorem directionalDeriv_inner_quaternionMul_covariantDerivAlong (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace} {Ψ : RealFourSpace → V}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {x : RealFourSpace} (hx : x ∈ U) (a : Fin 3) (i j : Fin 4) :
    e.directionalDeriv i (fun y => ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ y), Ψ y⟫) x =
      ⟪P.quaternionMul (imaginaryUnits a) (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x i j), Ψ x⟫ +
      ∑ k, e.connectionCoeff i j k x * ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) k Ψ x), Ψ x⟫ +
      (e.connectionFormICoeff x i + θ x i) * ⟪P.quaternionMul (imaginaryUnits 0 * imaginaryUnits a - imaginaryUnits a * imaginaryUnits 0) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫ +
      ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), covariantDerivAlong e (P.twistedConnection e A θ) i Ψ x⟫ := by
  set Γ := P.twistedConnection e A θ with hΓdef
  have hΓ := twistedConnection_isMetricOn h he hA hθ
  have hB : DifferentiableAt ℝ (covariantDeriv e Γ Ψ) x := he.differentiableAt (contDiffOn_covariantDeriv he hΓ.contDiffOn hΨ) hx
  have hBj : DifferentiableAt ℝ (covariantDerivAlong e Γ j Ψ) x := he.differentiableAt (contDiffOn_covariantDerivAlong_of_frame he hΓ.contDiffOn hΨ j) hx
  have hu : DifferentiableAt ℝ (fun y => P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e Γ j Ψ y)) x :=
    (P.quaternionMul (imaginaryUnits a)).differentiableAt.comp x hBj
  have hΨx : DifferentiableAt ℝ Ψ x := he.differentiableAt hΨ hx
  have hc2 := secondCovariantDeriv_apply (e := e) (Γ := Γ) (u := Ψ) hB i j
  have hd : e.directionalDeriv i (covariantDerivAlong e Γ j Ψ) x = iteratedCovariantDerivTwo e Γ Ψ x i j + ∑ k, e.connectionCoeff i j k x • covariantDerivAlong e Γ k Ψ x -
      Γ x i (covariantDerivAlong e Γ j Ψ x) := by
    rw [hc2]; simp only [covariantDerivAlong]; abel
  rw [directionalDeriv_inner_of_isMetricOn hΓ hx hu hΨx i]
  rw [show covariantDerivAlong e Γ i (fun y => P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e Γ j Ψ y)) x =
    e.directionalDeriv i (fun y => P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e Γ j Ψ y)) x + Γ x i (P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e Γ j Ψ x)) from rfl]
  rw [Frame.directionalDeriv_continuousLinearMap _ hBj, hd]
  simp only [hΓdef, QuaternionicRepresentation.twistedConnection, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add,
    map_sub, map_sum, map_smul, quaternionMul_apply_quaternionMul h, MonopoleEquations.QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, inner_add_left, inner_sub_left, sum_inner,
    real_inner_smul_left, ContinuousLinearMap.sub_apply]
  ring

theorem sum_selfDualFormCoeff_inner_secondCovariantDeriv (hR : CurvatureIdentities) (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    {Ψ : RealFourSpace → V} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {x : RealFourSpace} (hx : x ∈ U) (a : Fin 3) :
    ∑ i, ∑ j, selfDualFormCoeff a i j * ⟪P.quaternionMul (imaginaryUnits a) (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x i j), Ψ x⟫ =
      ⟪P.quaternionMul (imaginaryUnits a) (selfDualCurvature e (P.twistedConnection e A θ) x a (Ψ x)), Ψ x⟫ := by
  have hΓ := twistedConnection_isMetricOn h he hA hθ
  have R := fun i j => hR.secondCovariantDeriv_sub_swap_eq_curvature he hΓ.contDiffOn hΨ x hx i j
  have hR' : ∀ i j, iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x j i =
      iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x i j - curvature e (P.twistedConnection e A θ) x i j (Ψ x) := by
    intro i j; rw [← R i j]; abel
  simp only [selfDualFormCoeff_eq_selfDualBasisMatrix]
  fin_cases a <;> simp [selfDualBasisMatrix, Fin.sum_univ_four]
  · simp only [hR' 0 1, hR' 2 3]
    simp [selfDualCurvature, map_add, map_sub, inner_add_left, inner_sub_left] <;> try ring
  · simp only [hR' 0 2, hR' 3 1]
    simp [selfDualCurvature, map_add, map_sub, inner_add_left, inner_sub_left] <;> try ring
  · simp only [hR' 0 3, hR' 1 2]
    simp [selfDualCurvature, map_add, map_sub, inner_add_left, inner_sub_left] <;> try ring

theorem connectionCoeff_self_eq_zero (e : Frame) (x : RealFourSpace) (i j : Fin 4) : e.connectionCoeff i j j x = 0 := by
  have := e.connectionCoeff_swap_right i j j x; linarith

theorem selfDualConnectionForm_eq_quaternionMk (e : Frame) (x : RealFourSpace) (i : Fin 4) : e.selfDualConnectionForm x i =
    quaternionMk 0 ((e.connectionCoeff i 0 1 x + e.connectionCoeff i 2 3 x) / 2) ((e.connectionCoeff i 0 2 x + e.connectionCoeff i 3 1 x) / 2)
      ((e.connectionCoeff i 0 3 x + e.connectionCoeff i 1 2 x) / 2) := by
  have s := fun j k => e.connectionCoeff_swap_right i j k x
  have d := connectionCoeff_self_eq_zero e x i
  simp only [Frame.selfDualConnectionForm]
  ext <;> simp [Fin.sum_univ_four, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3, d] <;> try ring

theorem sum_selfDualFormCoeff_connectionCoeff_sub_eq_commutator (e : Frame) (x : RealFourSpace) (a : Fin 3) (c : Fin 4 → ℝ) :
    ∑ i, (∑ j, selfDualFormCoeff a i j * ∑ k, e.connectionCoeff i j k x * c k) - ∑ i, ∑ k, e.connectionCoeff i i k x * ∑ j, selfDualFormCoeff a k j * c j =
      ∑ i, ∑ b, imCoords (e.selfDualConnectionForm x i * imaginaryUnits a - imaginaryUnits a * e.selfDualConnectionForm x i) b * ∑ j, selfDualFormCoeff b i j * c j := by
  have s := fun i j k => e.connectionCoeff_swap_right i j k x
  have d := connectionCoeff_self_eq_zero e x
  simp only [selfDualConnectionForm_eq_quaternionMk, selfDualFormCoeff_eq_selfDualBasisMatrix]
  fin_cases a <;> simp [selfDualBasisMatrix, Fin.sum_univ_four, Fin.sum_univ_three, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, s _ 0 1, s _ 0 2, s _ 0 3, s _ 1 2, s _ 1 3, s _ 2 3, d] <;> ring

end MonopoleEquations.SelfDualCurrentIdentity
