import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivCoordChange
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoframeComplexSecondDeriv
open ContinuousLinearMap

theorem contDiffAt_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E → (RealFourSpace →L[ℝ] RealFourSpace)} {y : E}
    (hθ : ContDiffAt ℝ ∞ θ y) (hi : (θ y).IsInvertible) : ContDiffAt ℝ ∞ (fun z => (θ z).inverse) y :=
  (hi.contDiffAt_map_inverse).comp y hθ

theorem contDiffAt_coframeDeriv {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} {y : RealFourSpace} (hθ : ContDiffAt ℝ ∞ θ y)
    (hi : (θ y).IsInvertible) (hu : ContDiffAt ℝ ∞ u y) : ContDiffAt ℝ ∞ (coframeDeriv θ u) y :=
  (SecondDerivComplexStructure.contDiffAt_fderiv hu).clm_comp (contDiffAt_inverse hθ hi)

theorem coframeDeriv_pullback {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} (y : RealFourSpace) (a : ContDiffAt ℝ ∞ φ y)
    (b : (fderiv ℝ φ y).IsInvertible) (c : (θ (φ y)).IsInvertible) (d : ContDiffAt ℝ ∞ u (φ y)) :
    coframeDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) y = coframeDeriv θ u (φ y) := by
  rw [coframeDeriv, coframeDeriv, fderiv_comp y (SecondDerivComplexStructure.differentiableAt d) (SecondDerivComplexStructure.differentiableAt a), IsInvertible.inverse_comp_of_left c]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [comp_apply, IsInvertible.self_apply_inverse b]

theorem coframeComplexSecondDeriv_and_coframeDeriv_pullback {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hφ : IsSmoothNear φ x)
    (hφi : (fderiv ℝ φ x).IsInvertible) (hθ : IsSmoothNear θ (φ x)) (hθi : (θ (φ x)).IsInvertible)
    (hu : IsSmoothNear u (φ x)) :
    coframeComplexSecondDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) x = coframeComplexSecondDeriv θ u (φ x) ∧
    coframeDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) x = coframeDeriv θ u (φ x) := by
  have hφc : ContinuousAt φ x := (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hφ).continuousAt
  have hθc : ContinuousAt θ (φ x) := (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hθ).continuousAt
  have hdc : ContinuousAt (fderiv ℝ φ) x := (SecondDerivComplexStructure.contDiffAt_fderiv (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hφ)).continuousAt
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y ∧ (fderiv ℝ φ y).IsInvertible ∧ (θ (φ y)).IsInvertible ∧
      ContDiffAt ℝ ∞ u (φ y) := by
    filter_upwards [hφ, eventually_isInvertible_of_continuousAt hdc hφi, hφc.tendsto.eventually (eventually_isInvertible_of_continuousAt hθc hθi),
      hφc.tendsto.eventually hu] with y a b c d
    exact ⟨a, b, c, d⟩
  have e : coframeDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) =ᶠ[𝓝 x] (coframeDeriv θ u) ∘ φ := by
    filter_upwards [hev] with y h
    exact coframeDeriv_pullback y h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨?_, e.self_of_nhds⟩
  have e' : (fun y => (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) y))
      =ᶠ[𝓝 x] (fun y => (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv θ u y)) ∘ φ := by
    filter_upwards [e] with y hy
    simp only [Function.comp_apply] at hy ⊢
    rw [hy]
  have hD : DifferentiableAt ℝ (fun y => (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv θ u y)) (φ x) :=
    (SecondDerivComplexStructure.dualEquiv.differentiableAt).comp _
      (SecondDerivComplexStructure.differentiableAt (contDiffAt_coframeDeriv (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hθ) hθi (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hu)))
  have hH : coframeSecondDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) x = coframeSecondDeriv θ u (φ x) := by
    rw [coframeSecondDeriv, coframeSecondDeriv, e'.fderiv_eq, fderiv_comp x hD (SecondDerivComplexStructure.differentiableAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hφ)),
      IsInvertible.inverse_comp_of_left hθi]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [comp_apply, IsInvertible.self_apply_inverse hφi]
  rw [coframeComplexSecondDeriv, coframeComplexSecondDeriv, hH]

theorem contDiffAt_fderiv_partial_snd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E × RealFourSpace → F) (z : E × RealFourSpace) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun z' : E × RealFourSpace => fderiv ℝ (fun y => g (z'.1, y)) z'.2) z := by
  have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (z' : E × RealFourSpace) (y : RealFourSpace) => g (z'.1, y)) (z, z.2) := by
    have : (Function.uncurry fun (z' : E × RealFourSpace) (y : RealFourSpace) => g (z'.1, y)) =
        g ∘ (fun q : (E × RealFourSpace) × RealFourSpace => (q.1.1, q.2)) := rfl
    rw [this]
    exact ContDiffAt.comp (z, z.2) hg (by fun_prop)
  exact h2.fderiv (g := Prod.snd) contDiffAt_snd SecondDerivComplexStructure.infty_add_one_le

theorem isSmoothNear_parametric_coframeComplexSecondDeriv_and_coframeDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    {u : E × RealFourSpace → ℝ} {p : E × RealFourSpace} (hθ : IsSmoothNear θ p) (hu : IsSmoothNear u p) (hi : (θ p).IsInvertible) :
    IsSmoothNear (fun z : E × RealFourSpace => coframeComplexSecondDeriv (fun y => θ (z.1, y)) (fun y => u (z.1, y)) z.2) p ∧
    IsSmoothNear (fun z : E × RealFourSpace => coframeDeriv (fun y => θ (z.1, y)) (fun y => u (z.1, y)) z.2) p := by
  have hev : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ θ z ∧ (θ z).IsInvertible ∧ ContDiffAt ℝ ∞ u z := by
    filter_upwards [hθ, eventually_isInvertible_of_continuousAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hθ).continuousAt hi, hu] with z a b c; exact ⟨a, b, c⟩
  have hdC : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞
      (fun z : E × RealFourSpace => coframeDeriv (fun y => θ (z.1, y)) (fun y => u (z.1, y)) z.2) z := by
    filter_upwards [hev] with z h
    exact (contDiffAt_fderiv_partial_snd u z h.2.2).clm_comp (contDiffAt_inverse h.1 h.2.1)
  refine ⟨?_, hdC⟩
  filter_upwards [hdC, hev] with z a h
  have hG : ContDiffAt ℝ ∞ (fun z : E × RealFourSpace =>
      SecondDerivComplexStructure.dualEquiv (coframeDeriv (fun y => θ (z.1, y)) (fun y => u (z.1, y)) z.2)) z :=
    SecondDerivComplexStructure.dualEquiv.contDiff.contDiffAt.comp z a
  have hH := (contDiffAt_fderiv_partial_snd _ z hG).clm_comp (contDiffAt_inverse h.1 h.2.1)
  exact (hH.sub ((contDiffAt_const (c := complexStructureCLM)).clm_comp (hH.clm_comp contDiffAt_const))).const_smul (1 / 2 : ℝ)

end CoframeComplexSecondDeriv
end MonopoleEquations
