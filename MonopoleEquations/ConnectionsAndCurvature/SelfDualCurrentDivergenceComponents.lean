import MonopoleEquations.ConnectionsAndCurvature.SelfDualCurrentDivergence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentIdentity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem divergence_zero_add {e : Frame} {w w' : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hw : DifferentiableAt ℝ w x)
    (hw' : DifferentiableAt ℝ w' x) :
    divergence e (0 : Connection ℝ) (fun y => w y + w' y) x = divergence e (0 : Connection ℝ) w x + divergence e (0 : Connection ℝ) w' x := by
  have hs : DifferentiableAt ℝ (fun y => w y + w' y) x := hw.add hw'
  rw [divergence_zero_eq_sum hs, divergence_zero_eq_sum hw, divergence_zero_eq_sum hw', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Frame.directionalDeriv_piLp_apply hs, ← Frame.directionalDeriv_piLp_apply hw, ← Frame.directionalDeriv_piLp_apply hw', Frame.directionalDeriv_add hw hw']
  simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem commutator_imaginaryUnits_zero_one : imaginaryUnits 0 * imaginaryUnits 1 - imaginaryUnits 1 * imaginaryUnits 0 = (2 : ℝ) • imaginaryUnits 2 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num
theorem commutator_imaginaryUnits_zero_two : imaginaryUnits 0 * imaginaryUnits 2 - imaginaryUnits 2 * imaginaryUnits 0 = (-2 : ℝ) • imaginaryUnits 1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num
theorem commutator_imaginaryUnits_zero_zero : imaginaryUnits 0 * imaginaryUnits 0 - imaginaryUnits 0 * imaginaryUnits 0 = 0 := sub_self _
theorem imaginaryUnits_one_mul_zero : imaginaryUnits 1 * imaginaryUnits 0 = -imaginaryUnits 2 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem imaginaryUnits_two_mul_zero : imaginaryUnits 2 * imaginaryUnits 0 = imaginaryUnits 1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem inner_quaternionMul_imaginaryUnits_self (h : P.IsQuaternionicUnitary) (b : Fin 3) (v : V) : ⟪P.quaternionMul (imaginaryUnits b) v, v⟫ = 0 := by
  have := h.inner_quaternionMul_imaginaryUnits_eq_neg b v v
  rw [real_inner_comm (P.quaternionMul (imaginaryUnits b) v) v] at this
  linarith

theorem sum_selfDualFormCoeff_twist_eq_inner_complexStructure (σ θ : RealFourSpace) (c1 c2 : Fin 4 → ℝ) :
    (∑ i, σ i * ∑ b, imCoords ((2 : ℝ) • imaginaryUnits 2) b * ∑ j, selfDualFormCoeff b i j * c1 j +
      ∑ i, (σ i + θ i) * ∑ j, selfDualFormCoeff 1 i j * (2 * c2 j)) +
    (∑ i, σ i * ∑ b, imCoords ((-2 : ℝ) • imaginaryUnits 1) b * ∑ j, selfDualFormCoeff b i j * c2 j +
      ∑ i, (σ i + θ i) * ∑ j, selfDualFormCoeff 2 i j * (-2 * c1 j)) =
    2 * ⟪complexStructure θ, (WithLp.toLp 2 fun i => ∑ j, selfDualFormCoeff 1 i j * c1 j : RealFourSpace) +
      (WithLp.toLp 2 fun i => ∑ j, selfDualFormCoeff 2 i j * c2 j : RealFourSpace)⟫ := by
  simp [complexStructure_apply, PiLp.inner_apply, selfDualFormCoeff_eq_selfDualBasisMatrix, selfDualBasisMatrix, Fin.sum_univ_four, Fin.sum_univ_three, imCoords, imaginaryUnits]
  ring

theorem divergence_selfDualCurrent_zero (hR : CurvatureIdentities) (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    {Ψ : RealFourSpace → V} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {x : RealFourSpace} (hx : x ∈ U) :
    divergence e (0 : Connection ℝ) (fun y => P.selfDualCurrent 0 (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y)) x =
      P.selfDualQuadraticForm 0 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) + ⟪selfDualFieldStrength e A x 0, P.momentMap (Ψ x) 0⟫ - e.twistSelfDualCurvature θ x 0 * ‖Ψ x‖ ^ 2 +
      P.currentDivergenceError 0 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) := by
  rw [divergence_selfDualCurrent hR h he hA hθ hΨ hx 0, commutator_imaginaryUnits_zero_zero]
  have h1 : ⟪P.quaternionMul (imaginaryUnits 0 * imaginaryUnits 0) (Ψ x), Ψ x⟫ = -‖Ψ x‖ ^ 2 := by
    rw [imaginaryUnits_mul_self, map_neg, h.quaternionMul_one]
    simp [real_inner_self_eq_norm_sq]
  rw [h1]
  simp [imCoords, Fin.sum_univ_three]
  ring

theorem divergence_selfDualCurrent_one_add_two (hR : CurvatureIdentities) (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    {Ψ : RealFourSpace → V} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {x : RealFourSpace} (hx : x ∈ U) :
    divergence e (0 : Connection ℝ) (fun y => P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y)) x =
      P.selfDualQuadraticForm 1 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) + P.selfDualQuadraticForm 2 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) +
      ⟪selfDualFieldStrength e A x 1, P.momentMap (Ψ x) 1⟫ + ⟪selfDualFieldStrength e A x 2, P.momentMap (Ψ x) 2⟫ +
      P.currentDivergenceError 1 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
      P.currentDivergenceError 2 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
      2 * ⟪complexStructure (θ x), P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x)⟫ := by
  rw [divergence_zero_add (he.differentiableAt (contDiffOn_selfDualCurrent h he hA hθ hΨ 1) hx) (he.differentiableAt (contDiffOn_selfDualCurrent h he hA hθ hΨ 2) hx),
    divergence_selfDualCurrent hR h he hA hθ hΨ hx 1, divergence_selfDualCurrent hR h he hA hθ hΨ hx 2, commutator_imaginaryUnits_zero_one, commutator_imaginaryUnits_zero_two, imaginaryUnits_one_mul_zero, imaginaryUnits_two_mul_zero]
  have hθa := sum_selfDualFormCoeff_twist_eq_inner_complexStructure (e.connectionFormICoeff x) (θ x) (fun j => ⟪P.quaternionMul (imaginaryUnits 1) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫)
    (fun j => ⟪P.quaternionMul (imaginaryUnits 2) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫)
  change _ = 2 * ⟪complexStructure (θ x), P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
    P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x)⟫ at hθa
  simp only [map_smul, ContinuousLinearMap.smul_apply, real_inner_smul_left, map_neg,
    ContinuousLinearMap.neg_apply, inner_neg_left, inner_quaternionMul_imaginaryUnits_self h, neg_zero, mul_zero, add_zero] at hθa ⊢
  linarith [hθa]

end MonopoleEquations.SelfDualCurrentIdentity
