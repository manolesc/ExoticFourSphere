import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.RadialAndCylinderGauges.OrderedExponentialRemainderSeries
open scoped ContDiff Topology Quaternion
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LeftRayOrderedExponential
open PlanarFieldEquations

variable {r s : ℕ}

lemma star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion]
  · apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra]

lemma toGaugeAlgebra_ofGaugeAlgebra {y : GaugeAmbientAlgebra r s} (hy : star y = -y) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra y) = y := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · have h := congrArg (fun y : GaugeAmbientAlgebra r s => y.1 a) hy
    simp only [Prod.fst_star, Pi.star_apply, Prod.fst_neg, Pi.neg_apply] at h
    have hre : (y.1 a).re = 0 := by
      have := congrArg (fun q : ℍ => q.re) h; simp at this; linarith
    ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, imaginaryQuaternion, imCoords, hre]
  · have h := congrArg (fun y : GaugeAmbientAlgebra r s => y.2 b) hy
    simp only [Prod.snd_star, Pi.star_apply, Prod.snd_neg, Pi.neg_apply] at h
    have hre : (y.2 b).re = 0 := by
      have := congrArg Complex.re h; simp at this; linarith
    apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, hre]

lemma adjointAction_eq (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, ContinuousLinearMap.mulLeftRight_apply]

lemma toGaugeAlgebra_adjointAction (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ) = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g := by
  rw [adjointAction_eq, toGaugeAlgebra_ofGaugeAlgebra]
  rw [star_mul, star_mul, star_star, star_toGaugeAlgebra]; noncomm_ring

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

lemma starCLM_apply (x : GaugeAmbientAlgebra r s) : starCLM x = star x := rfl

end LeftRayOrderedExponential
end MonopoleEquations
