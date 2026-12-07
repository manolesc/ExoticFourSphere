import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InducedConnectionSectionLimits
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def inducedConnection (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) (A : GaugePotential r s) : Connection W :=
  fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y i))

structure IsSmoothUnitaryAction (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) : Prop where
  contDiff : ContDiff ℝ ∞ act
  map_one : act 1 = 1
  isometry_and_mul_of_mem_unitary : ∀ a ∈ unitary (GaugeAmbientAlgebra r s), (∀ w, ‖act a w‖ = ‖w‖) ∧ ∀ b, act (a * b) = act a * act b ∧
    act (b * a) = act b * act a

variable {act : GaugeAmbientAlgebra r s → W →L[ℝ] W}

theorem hasFDerivAt_action (h : IsSmoothUnitaryAction act) (g : GaugeAmbientAlgebra r s) : HasFDerivAt act (fderiv ℝ act g) g :=
  ((h.contDiff.differentiable (by simp)) g).hasFDerivAt

theorem fderiv_action_apply_mul_self (h : IsSmoothUnitaryAction act) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (X : GaugeAmbientAlgebra r s) :
    fderiv ℝ act g (X * g) = fderiv ℝ act 1 X * act g := by
  have h1 := (hasFDerivAt_action h (1 * g)).comp (1 : GaugeAmbientAlgebra r s)
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip g).hasFDerivAt
  have h1' := h1.congr_of_eventuallyEq
    (f₁ := fun a => act a * act g) (Filter.Eventually.of_forall fun a => ((h.isometry_and_mul_of_mem_unitary g hg).2 a).2.symm)
  have h2 := ((ContinuousLinearMap.mul ℝ (W →L[ℝ] W)).flip (act g)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (hasFDerivAt_action h 1)
  have e := congrArg (fun L => L X) (h1'.unique h2)
  simpa using e

theorem fderiv_action_apply_self_mul (h : IsSmoothUnitaryAction act) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (X : GaugeAmbientAlgebra r s) :
    fderiv ℝ act g (g * X) = act g * fderiv ℝ act 1 X := by
  have h1 := (hasFDerivAt_action h (g * 1)).comp (1 : GaugeAmbientAlgebra r s)
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) g).hasFDerivAt
  have h1' := h1.congr_of_eventuallyEq
    (f₁ := fun a => act g * act a) (Filter.Eventually.of_forall fun a => ((h.isometry_and_mul_of_mem_unitary g hg).2 a).1.symm)
  have h2 := ((ContinuousLinearMap.mul ℝ (W →L[ℝ] W)) (act g)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (hasFDerivAt_action h 1)
  have e := congrArg (fun L => L X) (h1'.unique h2)
  simpa using e

variable {e : Frame} {U : Set RealFourSpace}

theorem covariantDerivAlong_inducedConnection_action (h : IsSmoothUnitaryAction act) {A A' : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} {u : RealFourSpace → W} {x : RealFourSpace}
    (i : Fin 4) (hgx : g x ∈ unitary (GaugeAmbientAlgebra r s))
    (hgd : e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i) * g x)
    (hg : DifferentiableAt ℝ g x) (hu : DifferentiableAt ℝ u x) :
    covariantDerivAlong e (inducedConnection act A') i (fun y => act (g y) (u y)) x = act (g x) (covariantDerivAlong e (inducedConnection act A) i u x) := by
  have hact : DifferentiableAt ℝ act (g x) := (h.contDiff.differentiable (by simp)) _
  have hL : DifferentiableAt ℝ (fun y => act (g y)) x := hact.comp x hg
  have h1 : e.directionalDeriv i (fun y => act (g y) (u y)) x =
      e.directionalDeriv i (fun y => act (g y)) x (u x) + act (g x) (e.directionalDeriv i u x) :=
    Frame.directionalDeriv_clm_apply hL hu i
  have h2 : e.directionalDeriv i (fun y => act (g y)) x = fderiv ℝ act (g x) (e.directionalDeriv i g x) :=
    Frame.directionalDeriv_comp hact hg i
  have h3 : fderiv ℝ act (g x) (e.directionalDeriv i g x) =
      act (g x) * fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) -
        fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i)) * act (g x) := by
    rw [hgd, map_sub, fderiv_action_apply_self_mul h hgx, fderiv_action_apply_mul_self h hgx]
  simp only [covariantDerivAlong, inducedConnection, h1, h2, h3, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    map_add]
  abel

theorem contDiffOn_inducedConnection (h : IsSmoothUnitaryAction act) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (inducedConnection act A) U :=
  contDiffOn_pi.2 fun i => (fderiv ℝ act 1).contDiff.comp_contDiffOn
    (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp_contDiffOn ((contDiffOn_piLp 2).1 hA i))

theorem contDiffOn_iteratedCovariantDerivAlong {Γ : Connection W} (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U
  | [] => hu
  | i :: I => contDiffOn_covariantDerivAlong_of_frame he hΓ (contDiffOn_iteratedCovariantDerivAlong he hΓ hu I) i

theorem iteratedCovariantDerivAlong_inducedConnection_action (h : IsSmoothUnitaryAction act) (he : e.IsSmoothOn U) {A A' : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U)
    (hgd : ∀ x ∈ U, ∀ i, e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i) * g x)
    {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) :
    ∀ I, EqOn (iteratedCovariantDerivAlong e (inducedConnection act A') I (fun y => act (g y) (u y)))
      (fun y => act (g y) (iteratedCovariantDerivAlong e (inducedConnection act A) I u y)) U
  | [] => fun _ _ => rfl
  | i :: I => fun x hx => by
      show covariantDerivAlong e (inducedConnection act A') i (iteratedCovariantDerivAlong e (inducedConnection act A') I (fun y => act (g y) (u y))) x = _
      rw [(covariantDerivAlong_congr (Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx)
        (iteratedCovariantDerivAlong_inducedConnection_action h he hA hg hgd hu I)) i).eq_of_nhds]
      exact covariantDerivAlong_inducedConnection_action h i (hg.mem_unitary x hx) (hgd x hx i) (he.differentiableAt hg.contDiffOn hx)
        (he.differentiableAt (contDiffOn_iteratedCovariantDerivAlong he (contDiffOn_inducedConnection h hA) hu I) hx)

end InducedConnectionSectionLimits
end MonopoleEquations
