import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformLimit
variable {r s : ℕ}

theorem gaugeTransform_congr_nhds (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {x : RealFourSpace}
    (h : g =ᶠ[𝓝 x] g') : gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem gaugeTransform_eqOn (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {U : Set RealFourSpace} (hU : IsOpen U)
    (h : EqOn g g' U) : EqOn (gaugeTransform e g A) (gaugeTransform e g' A) U := fun _ hx =>
  gaugeTransform_congr_nhds e A (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)

theorem isSmoothOn_mono {e : Frame} {U S : Set RealFourSpace} (he : e.IsSmoothOn U) (hS : IsOpen S)
    (hSU : S ⊆ U) : e.IsSmoothOn S :=
  ⟨hS, he.contDiffOn.mono hSU, fun x hx => he.isInvertible x (hSU hx)⟩

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem contDiffOn_star {U : Set RealFourSpace} {G : RealFourSpace → GaugeAmbientAlgebra r s} (h : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (fun x => star (G x)) U :=
  (starCLM r s).contDiff.comp_contDiffOn h

theorem isSmoothUnitaryOn_mul_star {U : Set RealFourSpace} {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (h : IsSmoothUnitaryOn g U) (h' : IsSmoothUnitaryOn g' U) :
    IsSmoothUnitaryOn (fun x => g x * star (g' x)) U :=
  ⟨h.contDiffOn.mul (contDiffOn_star h'.contDiffOn), fun x hx =>
    (unitary (GaugeAmbientAlgebra r s)).mul_mem (h.mem_unitary x hx) (Unitary.star_mem (h'.mem_unitary x hx))⟩

theorem mul_star_mul_cancel_of_mem_unitary {a b : GaugeAmbientAlgebra r s} (hb : b ∈ unitary (GaugeAmbientAlgebra r s)) : a * star b * b = a := by
  rw [mul_assoc, Unitary.star_mul_self_of_mem hb, mul_one]

theorem gaugeTransform_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    gaugeTransform e g A x i = InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x (e x (EuclideanSpace.single i 1)) * star (g x)) := rfl

theorem adjointAction_eq (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem tendsto_adjointAction_sub_ofGaugeAlgebra {ι : Type} {l : Filter ι} {tn : ι → GaugeAmbientAlgebra r s} {t : GaugeAmbientAlgebra r s}
    {ξn : ι → InfinitesimalGaugeAlgebra r s} {ξ : InfinitesimalGaugeAlgebra r s} {Ln : ι → (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s)} {L : RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s}
    {vn : ι → RealFourSpace} {v : RealFourSpace} (h1 : Tendsto tn l (𝓝 t)) (h2 : Tendsto ξn l (𝓝 ξ))
    (h3 : Tendsto Ln l (𝓝 L)) (h4 : Tendsto vn l (𝓝 v)) :
    Tendsto (fun n => InfinitesimalGaugeAlgebra.adjointAction (tn n) (ξn n) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Ln n (vn n) * star (tn n))) l
      (𝓝 (InfinitesimalGaugeAlgebra.adjointAction t ξ - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (L v * star t))) := by
  simp only [adjointAction_eq]
  have hs := h1.star
  have hξ := (InfinitesimalGaugeAlgebra.toGaugeAlgebra.continuous.tendsto _).comp h2
  have hL : Tendsto (fun n => Ln n (vn n)) l (𝓝 (L v)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (L, v)).comp (h3.prodMk_nhds h4)
  refine Tendsto.sub ?_ ?_
  · exact (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.tendsto _).comp ((h1.mul hξ).mul hs)
  · exact (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.tendsto _).comp (hL.mul hs)

end GaugeTransformLimit
end MonopoleEquations
