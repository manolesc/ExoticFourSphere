import MonopoleEquations.BubblingCompactness.LocalSmoothConvergenceBasic
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSmoothConvergence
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

theorem adjointAction_eq_ofGaugeAlgebra_mul_star (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem gaugeTransform_one (e : Frame) (A : GaugePotential r s) : gaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x
  ext i : 1
  simp [gaugeTransform, Frame.directionalDeriv, adjointAction_eq_ofGaugeAlgebra_mul_star, ofGaugeAlgebra_toGaugeAlgebra]

theorem gaugeTransform_eqOn_of_eqOn {e : Frame} {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {V : Set RealFourSpace} (hV : IsOpen V)
    (h : EqOn g g' V) : EqOn (gaugeTransform e g A) (gaugeTransform e g' A) V := by
  intro y hy
  have hf : fderiv ℝ g y = fderiv ℝ g' y :=
    (Filter.eventuallyEq_of_mem (hV.mem_nhds hy) h).fderiv_eq
  simp only [gaugeTransform, Frame.directionalDeriv, hf, h hy]

section
variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_gaugeTransform {e : ι → Frame} {e' : Frame} {h : ι → RealFourSpace → GaugeAmbientAlgebra r s} {h' : RealFourSpace → GaugeAmbientAlgebra r s}
    {B : ι → GaugePotential r s} {B' : GaugePotential r s} (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hh : TendstoSmoothLocally (l : Filter ι) U h h') (hB : TendstoSmoothLocally (l : Filter ι) U B B') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => gaugeTransform (e n) (h n) (B n)) (gaugeTransform e' h' B') := by
  have hU := he.isOpen
  refine TendstoSmoothLocally.piLp hU fun i => ?_
  have hBi : TendstoSmoothLocally (l : Filter ι) U (fun n x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (B n x i)) (fun x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (B' x i)) :=
    hB.continuousLinearMap (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i)
  have hs : TendstoSmoothLocally (l : Filter ι) U (fun n x => star (h n x)) (fun x => star (h' x)) :=
    hh.continuousLinearMap (starCLM r s)
  have h1 := ((hh.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hBi).bilinear
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hs).continuousLinearMap InfinitesimalGaugeAlgebra.ofGaugeAlgebra
  have hv : TendstoSmoothLocally (l : Filter ι) U (fun n x => (e n).basisVector i x) (fun x => e'.basisVector i x) :=
    he.continuousLinearMap (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ)))
  have hd := (SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_fderiv hh).bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s)) hv
  have h2 := (hd.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hs).continuousLinearMap InfinitesimalGaugeAlgebra.ofGaugeAlgebra
  exact (h1.sub h2).congr_of_forall_eq (fun n x => by simp [gaugeTransform, adjointAction_eq_ofGaugeAlgebra_mul_star, Frame.directionalDeriv])
    (fun x => by simp [gaugeTransform, adjointAction_eq_ofGaugeAlgebra_mul_star, Frame.directionalDeriv])
end

end LocalSmoothConvergence
end MonopoleEquations
