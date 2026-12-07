import MonopoleEquations.ConnectionsAndCurvature.ContinuityClosureProperties
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem continuous_selfDualCurrent (a : Fin 3) : Continuous (fun p : CotangentTensor V × V => P.selfDualCurrent a p.1 p.2) := by
  unfold QuaternionicRepresentation.selfDualCurrent
  fun_prop

theorem continuous_currentDivergenceError (a : Fin 3) :
    Continuous (fun p : CotangentTensor ℍ × CotangentTensor V × V => P.currentDivergenceError a p.1 p.2.1 p.2.2) := by
  unfold QuaternionicRepresentation.currentDivergenceError
  simp only [QuaternionicConnectionTensor.imCoords_eq_inner]
  fun_prop

theorem connectionFormICoeff_apply_eq_inner (e : Frame) (x : RealFourSpace) (i : Fin 4) : e.connectionFormICoeff x i = ⟪imaginaryUnits 0, e.selfDualConnectionForm x i⟫ := by
  rw [← QuaternionicConnectionTensor.imCoords_eq_inner]; rfl

variable {e : Frame} {U : Set RealFourSpace}

theorem contDiffOn_connectionFormICoeff (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
  have h : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun y => ⟪imaginaryUnits 0, e.selfDualConnectionForm y i⟫) U := fun i =>
    contDiffOn_const.inner ℝ ((contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm) i)
  refine (contDiffOn_piLp_iff).2 fun i => ?_
  simpa only [connectionFormICoeff_apply_eq_inner] using h i

theorem contDiffOn_connectionFormJKPart (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormJKPart U := by
  unfold Frame.connectionFormJKPart
  refine contDiffOn_toLp fun i => ?_
  exact ((contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm) i).sub
    (((contDiffOn_piLp_iff.1 (contDiffOn_connectionFormICoeff he)) i).smul (contDiffOn_const (c := imaginaryUnits 0)))

theorem contDiffOn_scaledComplexGradient (he : e.IsSmoothOn U) (c : ℝ) {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (e.scaledComplexGradient c f) U := by
  unfold Frame.scaledComplexGradient complexStructure
  exact (contDiffOn_const (c := -c)).smul ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn
    (contDiffOn_covariantDeriv he contDiffOn_const hf))

theorem contDiffOn_twistedConnection (he : e.IsSmoothOn U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) {θ : RealFourSpace → RealFourSpace}
    (hθ : ContDiffOn ℝ ∞ θ U) : ContDiffOn ℝ ∞ (P.twistedConnection e A θ) U := by
  refine contDiffOn_pi.2 fun i => ?_
  show ContDiffOn ℝ ∞ (fun x => (e.connectionFormICoeff x i + θ x i) • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction (A x i)) U
  exact ((((contDiffOn_piLp_iff.1 (contDiffOn_connectionFormICoeff he)) i).add ((contDiffOn_piLp_iff.1 hθ) i)).smul
    contDiffOn_const).add (P.infinitesimalAction.contDiff.comp_contDiffOn ((contDiffOn_piLp_iff.1 hA) i))

theorem contDiffOn_covariantDeriv_twistedConnection (he : e.IsSmoothOn U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (c : ℝ)
    {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f U) {Ψ : RealFourSpace → V} (hΨ : ContDiffOn ℝ ∞ Ψ U) :
    ContDiffOn ℝ ∞ (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ) U :=
  contDiffOn_covariantDeriv he (contDiffOn_twistedConnection he hA (contDiffOn_scaledComplexGradient he c hf)) hΨ

theorem covariantDeriv_sq_eq_smul {g : RealFourSpace → ℝ} {x : RealFourSpace} (hg : DifferentiableAt ℝ g x) :
    covariantDeriv e (0 : Connection ℝ) (fun y => g y ^ 2) x = (2 * g x) • covariantDeriv e (0 : Connection ℝ) g x := by
  refine PiLp.ext fun i => ?_
  simp only [covariantDeriv_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : ∀ u : RealFourSpace → ℝ, covariantDerivAlong e (0 : Connection ℝ) i u x = e.directionalDeriv i u x := fun u => by simp [covariantDerivAlong]
  rw [h0, h0, show (fun y => g y ^ 2) = fun y => g y * g y from funext fun y => sq _,
    Frame.directionalDeriv_mul hg hg]
  ring

end CutoffEnergyDensityEstimate
end MonopoleEquations
