import MonopoleEquations.ConnectionsAndCurvature.ReducibleConnectionParallelSections
import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleFactorFlatness
variable {r s : ℕ}

def componentOneForm (b : Fin s) (A : GaugePotential r s) : RealFourSpace → RealFourSpace := fun y => WithLp.toLp 2 fun k => A y k (.inr b)

def frameExteriorDeriv (e : Frame) (α : RealFourSpace → RealFourSpace) (x : RealFourSpace) (i j : Fin 4) : ℝ :=
  e.directionalDeriv i (fun y => α y j) x - e.directionalDeriv j (fun y => α y i) x - ∑ k, e.structureCoeff i j k x * α x k

theorem differentiableAt_componentOneForm {A : GaugePotential r s} {x : RealFourSpace} (hA : DifferentiableAt ℝ A x) (b : Fin s) :
    DifferentiableAt ℝ (componentOneForm b A) x := by
  have h : componentOneForm b A = fun y => pullbackTensorMap 1 (piLpProj ℝ (.inr b : GaugeAlgebraBasisIndex r s)) (A y) := by
    funext y; ext k; simp [componentOneForm]
  rw [h]; exact (pullbackTensorMap 1 (piLpProj ℝ (.inr b : GaugeAlgebraBasisIndex r s))).differentiableAt.comp x hA

theorem fieldStrength_inr_eq_frameExteriorDeriv {e : Frame} {A : GaugePotential r s} {x : RealFourSpace} (hA : DifferentiableAt ℝ A x) (b : Fin s)
    (i j : Fin 4) : fieldStrength e A x i j (.inr b) = frameExteriorDeriv e (componentOneForm b A) x i j := by
  have hAj : ∀ j, DifferentiableAt ℝ (fun y => A y j) x := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).differentiableAt.comp x hA
  simp only [fieldStrength, frameExteriorDeriv, componentOneForm, PiLp.sub_apply, PiLp.add_apply, InfinitesimalGaugeAlgebra.bracket_inr, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, add_zero]
  rw [Frame.directionalDeriv_piLp_apply (hAj j), Frame.directionalDeriv_piLp_apply (hAj i)]

theorem antisymmetrize_covariantDeriv_eq_frameExteriorDeriv {e : Frame} {α : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hα : DifferentiableAt ℝ α x) (i j : Fin 4) :
    antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) α x) i j = frameExteriorDeriv e α x i j := by
  simp only [antisymmetrize_apply, covariantDeriv_apply, covariantDerivAlong, PiLp.add_apply, Connection.cotangentTensor_apply, Pi.zero_apply,
    ContinuousLinearMap.zero_apply, zero_sub, smul_eq_mul, frameExteriorDeriv]
  rw [Frame.directionalDeriv_piLp_apply hα, Frame.directionalDeriv_piLp_apply hα]
  have h := fun k => e.connectionCoeff_sub_swap i j k x
  have : ∑ k, e.structureCoeff i j k x * α x k = ∑ k, e.connectionCoeff i j k x * α x k - ∑ k, e.connectionCoeff j i k x * α x k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [← h k]; ring
  rw [this]; ring

theorem frameExteriorDeriv_sub {e : Frame} {α β : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) (i j : Fin 4) :
    frameExteriorDeriv e (fun y => α y - β y) x i j = frameExteriorDeriv e α x i j - frameExteriorDeriv e β x i j := by
  have hαj : ∀ j, DifferentiableAt ℝ (fun y => α y j) x := fun j =>
    (piLpProj ℝ j).differentiableAt.comp x hα
  have hβj : ∀ j, DifferentiableAt ℝ (fun y => β y j) x := fun j =>
    (piLpProj ℝ j).differentiableAt.comp x hβ
  simp only [frameExteriorDeriv, PiLp.sub_apply]
  rw [Frame.directionalDeriv_sub (hαj j) (hβj j), Frame.directionalDeriv_sub (hαj i) (hβj i)]
  simp only [mul_sub, Finset.sum_sub_distrib]; ring

end CircleFactorFlatness
end MonopoleEquations
