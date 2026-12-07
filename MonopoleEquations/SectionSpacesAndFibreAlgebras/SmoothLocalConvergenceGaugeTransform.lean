import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothLocalConvergenceComposition
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothLocalConvergenceCalculus
variable {r s : ℕ}

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

@[simp] theorem starCLM_apply (a : GaugeAmbientAlgebra r s) : starCLM r s a = star a := rfl

theorem adjointAction_eq (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem gaugeTransform_one (e : Frame) (A : GaugePotential r s) : gaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x
  ext i : 1
  simp [gaugeTransform, Frame.directionalDeriv, adjointAction_eq, ofGaugeAlgebra_toGaugeAlgebra]

theorem gaugeTransform_congr_of_eventuallyEq {e : Frame} {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem gaugeTransform_mul [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] {e : Frame} {U : Set RealFourSpace} {g g' : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s))
    (hg' : ContDiffOn ℝ ∞ g' U) (hu' : ∀ x ∈ U, g' x ∈ unitary (GaugeAmbientAlgebra r s)) (A : GaugePotential r s) {x : RealFourSpace}
    (hx : x ∈ U) : gaugeTransform e (fun y => g y * g' y) A x = gaugeTransform e g (gaugeTransform e g' A) x := by
  have T := fun {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) =>
    (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg hu
  have c := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp (T hg hu).1 (T hg' hu').1).2 A x hx
  rw [(T hg hu).2, (T hg' hu').2] at c
  have e1 : (fun y => ((1 : ℍ), (1 : ℍ), g y) * ((1 : ℍ), (1 : ℍ), g' (id y))) =
      fun y => ((1 : ℍ), (1 : ℍ), g y * g' y) := by
    funext y; simp
  rw [show (id ∘ id : RealFourSpace → RealFourSpace) = id from rfl, e1,
    (T (hg.mul hg') (fun y hy => mul_mem (hu y hy) (hu' y hy))).2] at c
  exact c.symm

section
variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_gaugeTransform {e : ι → Frame} {e' : Frame} {h : ι → RealFourSpace → GaugeAmbientAlgebra r s} {h' : RealFourSpace → GaugeAmbientAlgebra r s}
    {B : ι → GaugePotential r s} {B' : GaugePotential r s} (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hh : TendstoSmoothLocally (l : Filter ι) U h h') (hB : TendstoSmoothLocally (l : Filter ι) U B B') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => gaugeTransform (e n) (h n) (B n)) (gaugeTransform e' h' B') := by
  have hU := he.isOpen
  refine tendstoSmoothLocally_piLp hU fun i => ?_
  have hBi : TendstoSmoothLocally (l : Filter ι) U (fun n x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (B n x i)) (fun x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (B' x i)) :=
    tendstoSmoothLocally_clm_comp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i) hB
  have hs : TendstoSmoothLocally (l : Filter ι) U (fun n x => star (h n x)) (fun x => star (h' x)) :=
    tendstoSmoothLocally_clm_comp (starCLM r s) hh
  have h1 := tendstoSmoothLocally_clm_comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra (tendstoSmoothLocally_bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s))
    (tendstoSmoothLocally_bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hh hBi) hs)
  have hv : TendstoSmoothLocally (l : Filter ι) U (fun n x => (e n).basisVector i x) (fun x => e'.basisVector i x) :=
    tendstoSmoothLocally_clm_comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))) he
  have hd := tendstoSmoothLocally_bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s)) (tendstoSmoothLocally_fderiv hh) hv
  have h2 := tendstoSmoothLocally_clm_comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra (tendstoSmoothLocally_bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hd hs)
  exact tendstoSmoothLocally_congr (tendstoSmoothLocally_sub h1 h2) (fun n x => by simp [gaugeTransform, adjointAction_eq, Frame.directionalDeriv])
    (fun x => by simp [gaugeTransform, adjointAction_eq, Frame.directionalDeriv])
end

end SmoothLocalConvergenceCalculus
end MonopoleEquations
