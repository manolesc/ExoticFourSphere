import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionCutoffEstimates
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SelfDualCurrentSmoothness

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : Frame} {U : Set RealFourSpace}

theorem contDiff_imI : ContDiff ℝ ∞ (fun p : ℍ => p.imI) := by
  have : (fun p : ℍ => p.imI) = fun p => ⟪imaginaryUnits 0, p⟫ := funext fun p => by
    rw [← QuaternionicConnectionTensor.imCoords_eq_inner]; rfl
  rw [this]; exact contDiff_const.inner ℝ contDiff_id

theorem contDiffOn_connectionFormICoeff (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
  unfold Frame.connectionFormICoeff
  exact contDiffOn_toLp fun i => contDiff_imI.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)

theorem contDiffOn_connectionFormICoeff_apply (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => e.connectionFormICoeff x i) U :=
  (piLpProj ℝ i).contDiff.comp_contDiffOn (contDiffOn_connectionFormICoeff he)

theorem contDiffOn_connectionFormJKPart (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormJKPart U := by
  unfold Frame.connectionFormJKPart
  exact contDiffOn_toLp fun i => (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i).sub ((contDiffOn_connectionFormICoeff_apply he i).smul contDiffOn_const)

theorem contDiffOn_scaledComplexGradient (he : e.IsSmoothOn U) {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) :
    ContDiffOn ℝ ∞ (e.scaledComplexGradient c f) U := by
  unfold Frame.scaledComplexGradient complexStructure
  exact ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he contDiffOn_const hf)).const_smul (-c)

theorem contDiffOn_twistedConnection (P : QuaternionicRepresentation r s V) (he : e.IsSmoothOn U) {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U) : ContDiffOn ℝ ∞ (P.twistedConnection e A θ) U := by
  unfold QuaternionicRepresentation.twistedConnection
  refine contDiffOn_pi.2 fun i => ?_
  exact (((contDiffOn_connectionFormICoeff_apply he i).add ((piLpProj ℝ i).contDiff.comp_contDiffOn hθ)).smul contDiffOn_const).add
    (P.infinitesimalAction.contDiff.comp_contDiffOn ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA))

theorem contDiffOn_twistSelfDualCurvature_zero (he : e.IsSmoothOn U) {θ : RealFourSpace → RealFourSpace} (hθ : ContDiffOn ℝ ∞ θ U) :
    ContDiffOn ℝ ∞ (fun x => e.twistSelfDualCurvature θ x 0) U := by
  unfold Frame.twistSelfDualCurvature
  exact (piLpProj ℝ (0 : Fin 3)).contDiff.comp_contDiffOn ((selfDualComponents ℝ).contDiff.comp_contDiffOn
    ((antisymmetrize ℝ).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he contDiffOn_const)
      ((contDiffOn_connectionFormICoeff he).add hθ))))

theorem contDiffOn_gaugePotential_apply {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (q : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => A y q) U :=
  (piLpProj (InfinitesimalGaugeAlgebra r s) q).contDiff.comp_contDiffOn hA

theorem contDiffOn_fieldStrength (he : e.IsSmoothOn U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  unfold fieldStrength
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((he.contDiffOn_directionalDeriv (contDiffOn_gaugePotential_apply hA j) i).sub (he.contDiffOn_directionalDeriv (contDiffOn_gaugePotential_apply hA i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_gaugePotential_apply hA i)).clm_apply (contDiffOn_gaugePotential_apply hA j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (contDiffOn_gaugePotential_apply hA k))

theorem contDiffOn_selfDualFieldStrength_apply (he : e.IsSmoothOn U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (m : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => selfDualFieldStrength e A x m) U :=
  (piLpProj (InfinitesimalGaugeAlgebra r s) m).contDiff.comp_contDiffOn ((selfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn (contDiffOn_fieldStrength he hA))

theorem contDiffOn_selfDualCurrent (P : QuaternionicRepresentation r s V) (a : Fin 3) {g : RealFourSpace → CotangentTensor V} {h : RealFourSpace → V}
    (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun y => P.selfDualCurrent a (g y) (h y)) U := by
  unfold QuaternionicRepresentation.selfDualCurrent
  exact contDiffOn_toLp fun i => ContDiffOn.sum fun j _ => contDiffOn_const.mul
    (((P.quaternionMul (imaginaryUnits a)).contDiff.comp_contDiffOn ((piLpProj V j).contDiff.comp_contDiffOn hg)).inner ℝ hh)

theorem continuous_antiholomorphicPartNormSq (P : QuaternionicRepresentation r s V) : Continuous P.antiholomorphicPartNormSq := by
  unfold QuaternionicRepresentation.antiholomorphicPartNormSq; fun_prop

end SelfDualCurrentSmoothness
end MonopoleEquations
