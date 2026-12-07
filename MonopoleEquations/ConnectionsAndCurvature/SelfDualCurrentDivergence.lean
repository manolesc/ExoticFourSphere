import MonopoleEquations.ConnectionsAndCurvature.SelfDualCurrentDivergenceTerms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentIdentity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem directionalDeriv_const_mul {e : Frame} {x : RealFourSpace} (c : ℝ) (f : RealFourSpace → ℝ) (i : Fin 4) :
    e.directionalDeriv i (fun y => c * f y) x = c * e.directionalDeriv i f x := Frame.directionalDeriv_const_smul c f i

theorem contDiffOn_selfDualCurrent (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace} {Ψ : RealFourSpace → V}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a : Fin 3) : ContDiffOn ℝ ∞ (fun y => P.selfDualCurrent a (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y)) U := by
  have hΓ := twistedConnection_isMetricOn h he hA hθ
  refine contDiffOn_toLp fun i => ContDiffOn.sum fun j _ => contDiffOn_const.mul ?_
  exact ((P.quaternionMul (imaginaryUnits a)).contDiff.comp_contDiffOn (contDiffOn_covariantDerivAlong_of_frame he hΓ.contDiffOn hΨ j)).inner ℝ hΨ

theorem imCoords_commutator_selfDualConnectionForm_eq (e : Frame) (x : RealFourSpace) (a : Fin 3) (i : Fin 4) (b : Fin 3) :
    imCoords (e.selfDualConnectionForm x i * imaginaryUnits a - imaginaryUnits a * e.selfDualConnectionForm x i) b = imCoords (e.connectionFormJKPart x i * imaginaryUnits a - imaginaryUnits a * e.connectionFormJKPart x i) b +
      e.connectionFormICoeff x i * imCoords (imaginaryUnits 0 * imaginaryUnits a - imaginaryUnits a * imaginaryUnits 0) b := by
  have : e.selfDualConnectionForm x i = e.connectionFormJKPart x i + e.connectionFormICoeff x i • imaginaryUnits 0 := by simp [Frame.connectionFormJKPart]
  rw [this]
  fin_cases b <;> simp [imCoords, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] <;> ring

theorem divergence_selfDualCurrent (hR : CurvatureIdentities) (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    {Ψ : RealFourSpace → V} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {x : RealFourSpace} (hx : x ∈ U) (a : Fin 3) :
    divergence e (0 : Connection ℝ) (fun y => P.selfDualCurrent a (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y)) x =
      P.selfDualQuadraticForm a (covariantDeriv e (P.twistedConnection e A θ) Ψ x) + ⟪selfDualFieldStrength e A x a, P.momentMap (Ψ x) a⟫ +
      e.twistSelfDualCurvature θ x a * ⟪P.quaternionMul (imaginaryUnits a * imaginaryUnits 0) (Ψ x), Ψ x⟫ +
      P.currentDivergenceError a (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
      ∑ i, e.connectionFormICoeff x i * ∑ b, imCoords (imaginaryUnits 0 * imaginaryUnits a - imaginaryUnits a * imaginaryUnits 0) b *
        ∑ j, selfDualFormCoeff b i j * ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫ +
      ∑ i, (e.connectionFormICoeff x i + θ x i) * ∑ j, selfDualFormCoeff a i j *
        ⟪P.quaternionMul (imaginaryUnits 0 * imaginaryUnits a - imaginaryUnits a * imaginaryUnits 0) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫ := by
  have hΓ := twistedConnection_isMetricOn h he hA hθ
  have hJ := he.differentiableAt (contDiffOn_selfDualCurrent h he hA hθ hΨ a) hx
  have hdj : ∀ j, DifferentiableAt ℝ (fun y => ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ y), Ψ y⟫) x := fun j =>
    he.differentiableAt (((P.quaternionMul (imaginaryUnits a)).contDiff.comp_contDiffOn (contDiffOn_covariantDerivAlong_of_frame he hΓ.contDiffOn hΨ j)).inner ℝ hΨ) hx
  rw [divergence_zero_eq_sum hJ]
  have hdi : ∀ i, e.directionalDeriv i (fun y => P.selfDualCurrent a (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y) i) x =
      ∑ j, selfDualFormCoeff a i j * e.directionalDeriv i (fun y => ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ y), Ψ y⟫) x := by
    intro i
    show e.directionalDeriv i (fun y => ∑ j, selfDualFormCoeff a i j * ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ y), Ψ y⟫) x = _
    rw [Frame.directionalDeriv_sum _ (fun j _ => (hdj j).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => directionalDeriv_const_mul _ _ i
  beta_reduce
  simp only [hdi, directionalDeriv_inner_quaternionMul_covariantDerivAlong h he hA hθ hΨ hx, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS : ∑ i, ∑ j, selfDualFormCoeff a i j * ⟪P.quaternionMul (imaginaryUnits a) (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x i j), Ψ x⟫ =
      ⟪selfDualFieldStrength e A x a, P.momentMap (Ψ x) a⟫ + e.twistSelfDualCurvature θ x a * ⟪P.quaternionMul (imaginaryUnits a * imaginaryUnits 0) (Ψ x), Ψ x⟫ := by
    rw [sum_selfDualFormCoeff_inner_secondCovariantDeriv hR h he hA hθ hΨ hx a, selfDualCurvature_twistedConnection h he hA hθ hx a]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
      quaternionMul_apply_quaternionMul h, inner_add_left, real_inner_smul_left]
    rw [← P.inner_polarizedMomentMap a (Ψ x) (Ψ x) (selfDualFieldStrength e A x a), real_inner_comm]; rfl
  have hL : (∑ i, ∑ j, selfDualFormCoeff a i j * ∑ k, e.connectionCoeff i j k x * ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) k Ψ x), Ψ x⟫) -
      ∑ i, ∑ k, e.connectionCoeff i i k x * (P.selfDualCurrent a (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x)) k =
      P.currentDivergenceError a (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
      ∑ i, e.connectionFormICoeff x i * ∑ b, imCoords (imaginaryUnits 0 * imaginaryUnits a - imaginaryUnits a * imaginaryUnits 0) b *
        ∑ j, selfDualFormCoeff b i j * ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫ := by
    have hl := sum_selfDualFormCoeff_connectionCoeff_sub_eq_commutator e x a (fun k => ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) k Ψ x), Ψ x⟫)
    simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply, covariantDeriv_apply]
    rw [hl]
    simp only [imCoords_commutator_selfDualConnectionForm_eq, add_mul, Finset.sum_add_distrib, QuaternionicRepresentation.currentDivergenceError, covariantDeriv_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hA' : ∑ i, ∑ j, selfDualFormCoeff a i j * ((e.connectionFormICoeff x i + θ x i) *
      ⟪P.quaternionMul (imaginaryUnits 0 * imaginaryUnits a - imaginaryUnits a * imaginaryUnits 0) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫) =
      ∑ i, (e.connectionFormICoeff x i + θ x i) * ∑ j, selfDualFormCoeff a i j *
        ⟪P.quaternionMul (imaginaryUnits 0 * imaginaryUnits a - imaginaryUnits a * imaginaryUnits 0) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), Ψ x⟫ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hT : ∑ i, ∑ j, selfDualFormCoeff a i j * ⟪P.quaternionMul (imaginaryUnits a) (covariantDerivAlong e (P.twistedConnection e A θ) j Ψ x), covariantDerivAlong e (P.twistedConnection e A θ) i Ψ x⟫ =
      P.selfDualQuadraticForm a (covariantDeriv e (P.twistedConnection e A θ) Ψ x) := rfl
  linarith [hS, hL, hA', hT]

end MonopoleEquations.SelfDualCurrentIdentity
