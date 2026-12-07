import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivGaugeAction
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : Frame}
  {U : Set RealFourSpace}

theorem eqOn_iteratedCovariantDerivAlong {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W)
    (hU : IsOpen U) {u v : RealFourSpace → W} (h : EqOn u v U) : ∀ I, EqOn (iteratedCovariantDerivAlong e Γ I u) (iteratedCovariantDerivAlong e Γ I v) U
  | [] => h
  | i :: I => fun y hy => by
      show covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I u) y = covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I v) y
      exact (covariantDerivAlong_congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (eqOn_iteratedCovariantDerivAlong Γ hU h I)) i).eq_of_nhds

theorem contDiffOn_iteratedCovariantDerivAlong {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : Connection W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) :
    ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U
  | [] => hu
  | i :: I => contDiffOn_covariantDerivAlong_of_frame he hΓ (contDiffOn_iteratedCovariantDerivAlong he hΓ hu I) i

theorem contDiffOn_gaugePotential_apply {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => A y i) U :=
  (contDiffOn_piLp 2).1 hA i

theorem contDiffOn_gaugeConnection (P : QuaternionicRepresentation r s V) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (P.gaugeConnection A) U :=
  contDiffOn_pi.2 fun i => P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_gaugePotential_apply hA i)

theorem contDiffOn_positiveSpinorConnection (P : QuaternionicRepresentation r s V) (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (P.positiveSpinorConnection e A) U :=
  contDiffOn_pi.2 fun i => (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)).add
    (P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_gaugePotential_apply hA i))

theorem contDiffOn_negativeSpinorConnection (P : QuaternionicRepresentation r s V) (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (P.negativeSpinorConnection e A) U :=
  contDiffOn_pi.2 fun i => (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_antiSelfDualConnectionForm i)).add
    (P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_gaugePotential_apply hA i))

theorem contDiffOn_fieldStrength_apply (he : e.IsSmoothOn U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => fieldStrength e A x i j) U := by
  show ContDiffOn ℝ ∞ (fun x => e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
    InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k) U
  exact (((he.contDiffOn_directionalDeriv (contDiffOn_gaugePotential_apply hA j) i).sub (he.contDiffOn_directionalDeriv (contDiffOn_gaugePotential_apply hA i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_gaugePotential_apply hA i)).clm_apply (contDiffOn_gaugePotential_apply hA j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (contDiffOn_gaugePotential_apply hA k))

theorem contDiffOn_fieldStrength (he : e.IsSmoothOn U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fieldStrength e A) U :=
  (contDiffOn_piLp 2).2 fun i => (contDiffOn_piLp 2).2 fun j => contDiffOn_fieldStrength_apply he hA i j

theorem covariantDerivAlong_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {A A' : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    {Γ Γ' : Connection V} {u : RealFourSpace → V} {x : RealFourSpace} (i : Fin 4) (κ : V →L[ℝ] V)
    (hκ : P.groupAction (g x) * κ = κ * P.groupAction (g x))
    (hΓ : Γ x i = κ + P.infinitesimalAction (A x i)) (hΓ' : Γ' x i = κ + P.infinitesimalAction (A' x i))
    (hgd : e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i) * g x)
    (hg : DifferentiableAt ℝ g x) (hu : DifferentiableAt ℝ u x) :
    covariantDerivAlong e Γ' i (fun y => P.groupAction (g y) (u y)) x = P.groupAction (g x) (covariantDerivAlong e Γ i u x) := by
  have hact : DifferentiableAt ℝ P.groupAction (g x) :=
    (hP.contDiff_groupAction.differentiable (by simp)) _
  have hL : DifferentiableAt ℝ (fun y => P.groupAction (g y)) x := hact.comp x hg
  have h1 : e.directionalDeriv i (fun y => P.groupAction (g y) (u y)) x =
      e.directionalDeriv i (fun y => P.groupAction (g y)) x (u x) + P.groupAction (g x) (e.directionalDeriv i u x) :=
    Frame.directionalDeriv_clm_apply hL hu i
  have h2 : e.directionalDeriv i (fun y => P.groupAction (g y)) x = fderiv ℝ P.groupAction (g x) (e.directionalDeriv i g x) :=
    Frame.directionalDeriv_comp hact hg i
  have h3 : fderiv ℝ P.groupAction (g x) (e.directionalDeriv i g x) =
      P.groupAction (g x) * P.infinitesimalAction (A x i) - P.infinitesimalAction (A' x i) * P.groupAction (g x) := by
    rw [hgd, map_sub, hP.fderiv_groupAction_right_mul, hP.fderiv_groupAction_left_mul]
  have hk : κ (P.groupAction (g x) (u x)) = P.groupAction (g x) (κ (u x)) := by
    have := congrArg (fun L => L (u x)) hκ; simpa using this.symm
  simp only [covariantDerivAlong, h1, h2, h3, hΓ, hΓ', ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply, map_add, hk]
  abel

end CovariantDerivGaugeAction
end MonopoleEquations
