import MonopoleEquations.ConnectionsAndCurvature.SelfDualCurrentDivergenceComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentIdentity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem divergence_zero_smul {e : Frame} {g : RealFourSpace → ℝ} {w : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hg : DifferentiableAt ℝ g x)
    (hw : DifferentiableAt ℝ w x) :
    divergence e (0 : Connection ℝ) (fun y => g y • w y) x = ∑ i, e.directionalDeriv i g x * w x i + g x * divergence e (0 : Connection ℝ) w x := by
  have hs : DifferentiableAt ℝ (fun y => g y • w y) x := hg.smul hw
  rw [divergence_zero_eq_sum hs, divergence_zero_eq_sum hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Frame.directionalDeriv_piLp_apply hs, ← Frame.directionalDeriv_piLp_apply hw, Frame.directionalDeriv_smul hg hw]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_sub, Finset.mul_sum]
  have : ∀ k, e.connectionCoeff i i k x * (g x * w x k) = g x * (e.connectionCoeff i i k x * w x k) := fun k => by ring
  simp only [this]
  ring

theorem complexStructure_complexStructure (v : RealFourSpace) : complexStructure (complexStructure v) = -v := by
  rw [complexStructure_apply, complexStructure_apply]
  ext m; fin_cases m <;> simp

theorem directionalDeriv_exp {e : Frame} {f : RealFourSpace → ℝ} {x : RealFourSpace} (c : ℝ) (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    e.directionalDeriv i (fun y => Real.exp (-2 * c * f y)) x = Real.exp (-2 * c * f x) * (-2 * c * e.directionalDeriv i f x) := by
  have hh : DifferentiableAt ℝ (fun y => -2 * c * f y) x := hf.const_mul _
  have hg := hh.hasFDerivAt.exp
  unfold Frame.directionalDeriv
  rw [hg.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  congr 1
  exact directionalDeriv_const_mul (-2 * c) f i

theorem divergence_exp_mul_selfDualCurrent (hR : CurvatureIdentities) (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {f : RealFourSpace → ℝ}
    {Ψ : RealFourSpace → V} (c : ℝ) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {x : RealFourSpace} (hx : x ∈ U) :
    divergence e (0 : Connection ℝ) (fun y => Real.exp (-2 * c * f y) •
      (P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ y) (Ψ y) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ y) (Ψ y))) x = Real.exp (-2 * c * f x) *
      (P.selfDualQuadraticForm 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) + P.selfDualQuadraticForm 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) +
      ⟪selfDualFieldStrength e A x 1, P.momentMap (Ψ x) 1⟫ + ⟪selfDualFieldStrength e A x 2, P.momentMap (Ψ x) 2⟫ +
      P.currentDivergenceError 1 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x) +
      P.currentDivergenceError 2 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x)) := by
  have hθ := contDiffOn_scaledComplexGradient c he hf
  have hfx : DifferentiableAt ℝ f x := he.differentiableAt hf hx
  have hg : DifferentiableAt ℝ (fun y => Real.exp (-2 * c * f y)) x := (hfx.const_mul _).exp
  have hw : DifferentiableAt ℝ (fun y => P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ y) (Ψ y) +
      P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ y) (Ψ y)) x :=
    (he.differentiableAt (contDiffOn_selfDualCurrent h he hA hθ hΨ 1) hx).add (he.differentiableAt (contDiffOn_selfDualCurrent h he hA hθ hΨ 2) hx)
  rw [divergence_zero_smul hg hw, divergence_selfDualCurrent_one_add_two hR h he hA hθ hΨ hx]
  simp only [directionalDeriv_exp c hfx]
  have hJ : complexStructure (e.scaledComplexGradient c f x) = c • covariantDeriv e (0 : Connection ℝ) f x := by
    show leftRightMulCLM (imaginaryUnits 0) 1 ((-c) • complexStructure (covariantDeriv e (0 : Connection ℝ) f x)) = _
    rw [map_smul]
    change (-c) • complexStructure (complexStructure _) = _
    rw [complexStructure_complexStructure, smul_neg, neg_smul, neg_neg]
  have hi : ⟪covariantDeriv e (0 : Connection ℝ) f x, P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x) +
      P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x)⟫ =
      ∑ i, (P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x)) i * e.directionalDeriv i f x := by
    rw [PiLp.inner_apply]
    simp only [covariantDeriv_zero_apply, RCLike.inner_apply, conj_trivial]
  rw [hJ, real_inner_smul_left, hi]
  have hs : ∀ i, Real.exp (-2 * c * f x) * (-2 * c * e.directionalDeriv i f x) *
      (P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x)) i =
      -2 * c * Real.exp (-2 * c * f x) * ((P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x)) i * e.directionalDeriv i f x) := fun i => by ring
  simp only [hs, ← Finset.mul_sum]
  ring

end MonopoleEquations.SelfDualCurrentIdentity
