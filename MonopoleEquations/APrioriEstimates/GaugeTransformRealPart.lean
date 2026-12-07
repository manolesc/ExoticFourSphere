import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.NearOrbitStabilizer
open MonopoleEquations
variable {r s : ℕ}

def quaternionRe (j : Fin r) : GaugeAmbientAlgebra r s →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun g => (g.1 j).re
    map_add' := fun g h => by simp
    map_smul' := fun c g => by simp }

def circleRe (b : Fin s) : GaugeAmbientAlgebra r s →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun g => (g.2 b).re
    map_add' := fun g h => by simp
    map_smul' := fun c g => by simp }

theorem quaternionRe_apply (j : Fin r) (g : GaugeAmbientAlgebra r s) : quaternionRe j g = (g.1 j).re := rfl
theorem circleRe_apply (b : Fin s) (g : GaugeAmbientAlgebra r s) : circleRe b g = (g.2 b).re := rfl

theorem directionalDeriv_eq_mul_sub_mul_of_gaugeTransform_eq {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ y ∈ U, g y ∈ unitary (GaugeAmbientAlgebra r s)) {A : GaugePotential r s} {x : RealFourSpace} (hx : x ∈ U)
    (hA : gaugeTransform e g A x = A x) (i : Fin 4) :
    e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * g x := by
  have hd : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hG := hu x hx
  have hskew : star (e.directionalDeriv i g x * star (g x)) = -(e.directionalDeriv i g x * star (g x)) :=
    (star_fderiv_mul_star_eq_neg_of_unitary hd.hasFDerivAt (Filter.eventually_of_mem (hU.mem_nhds hx) hu) (e.basisVector i x)).1
  have hcomp : InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) = A x i := by
    have := congrArg (fun w => w i) hA
    simpa [gaugeTransform] using this
  have hof : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) = InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - A x i := by
    have h2 := hcomp
    rw [sub_eq_iff_eq_add] at h2
    rw [h2]; abel
  have hderiv : e.directionalDeriv i g x * star (g x) = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * star (g x) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) := by
    rw [← InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hskew, hof, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction]
  calc e.directionalDeriv i g x = e.directionalDeriv i g x * star (g x) * g x := by
        rw [mul_assoc, Unitary.star_mul_self_of_mem hG, mul_one]
    _ = _ := by
        rw [hderiv, sub_mul, mul_assoc (g x * _), Unitary.star_mul_self_of_mem hG, mul_one]

theorem re_mul_sub_mul_eq_zero (p q : ℍ) : (p * q - q * p).re = 0 := by
  simp [Quaternion.re_mul]; ring

theorem directionalDeriv_re_eq_zero_of_gaugeTransform_eq {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ y ∈ U, g y ∈ unitary (GaugeAmbientAlgebra r s)) {A : GaugePotential r s} {x : RealFourSpace} (hx : x ∈ U)
    (hA : gaugeTransform e g A x = A x) (i : Fin 4) :
    (∀ j, e.directionalDeriv i (fun y => quaternionRe j (g y)) x = 0) ∧ ∀ b, e.directionalDeriv i (fun y => circleRe b (g y)) x = 0 := by
  have hd : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h := directionalDeriv_eq_mul_sub_mul_of_gaugeTransform_eq hU hg hu hx hA i
  refine ⟨fun j => ?_, fun b => ?_⟩
  · rw [Frame.directionalDeriv_continuousLinearMap _ hd, h, quaternionRe_apply]
    simpa using re_mul_sub_mul_eq_zero ((g x).1 j) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)).1 j)
  · rw [Frame.directionalDeriv_continuousLinearMap _ hd, h, circleRe_apply]
    simp [mul_comm]

end MonopoleEquations.NearOrbitStabilizer
