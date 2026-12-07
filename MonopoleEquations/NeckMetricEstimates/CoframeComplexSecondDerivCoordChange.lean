import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDeriv
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoframeComplexSecondDeriv

open ContinuousLinearMap

theorem eventually_isInvertible_of_continuousAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → (RealFourSpace →L[ℝ] RealFourSpace)} {x : E}
    (hA : ContinuousAt A x) (h : (A x).IsInvertible) : ∀ᶠ y in 𝓝 x, (A y).IsInvertible := by
  have ho : IsOpen (range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)) := ContinuousLinearEquiv.isOpen
  obtain ⟨e, he⟩ := h
  have hm : A x ∈ range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace) := ⟨e, he⟩
  filter_upwards [hA.preimage_mem_nhds (ho.mem_nhds hm)] with y hy
  obtain ⟨e', he'⟩ := hy
  exact ⟨e', he'⟩

theorem eventually_contDiffAt_and_eq_fderiv_of_isCoordinatePrimitive {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (h : IsCoordinatePrimitive θ Φ x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Φ y ∧ θ y = fderiv ℝ Φ y ∧ (θ y).IsInvertible := by
  obtain ⟨hΦ, hθ, hi⟩ := h
  have hc : ContinuousAt (fderiv ℝ Φ) x := (SecondDerivComplexStructure.contDiffAt_fderiv (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hΦ)).continuousAt
  have hx : θ x = fderiv ℝ Φ x := hθ.self_of_nhds
  have hi' : (fderiv ℝ Φ x).IsInvertible := hx ▸ hi
  filter_upwards [hΦ, hθ, eventually_isInvertible_of_continuousAt hc hi'] with y h1 h2 h3
  exact ⟨h1, h2, h2 ▸ h3⟩

theorem eventually_isCoordinatePrimitive {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (h : IsCoordinatePrimitive θ Φ x) :
    ∀ᶠ y in 𝓝 x, IsCoordinatePrimitive θ Φ y := by
  have h' := eventually_contDiffAt_and_eq_fderiv_of_isCoordinatePrimitive h
  have hθ : θ =ᶠ[𝓝 x] fderiv ℝ Φ := h.2.1
  filter_upwards [h.1.eventually_nhds, hθ.eventuallyEq_nhds, h'] with y h1 h2 h3
  exact ⟨h1, h2, h3.2.2⟩

def IsCoordChangeAt (θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (Φ : RealFourSpace → RealFourSpace) (u ut : RealFourSpace → ℝ) (z : RealFourSpace) : Prop :=
  θ z = fderiv ℝ Φ z ∧ (θ z).IsInvertible ∧ ContDiffAt ℝ ∞ Φ z ∧ ContDiffAt ℝ ∞ ut (Φ z) ∧
    u =ᶠ[𝓝 z] ut ∘ Φ

theorem eventually_isCoordChangeAt {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {u ut : RealFourSpace → ℝ} (h : IsCoordinatePrimitive θ Φ x)
    (hut : IsSmoothNear ut (Φ x)) (hu : u =ᶠ[𝓝 x] ut ∘ Φ) : ∀ᶠ y in 𝓝 x, IsCoordChangeAt θ Φ u ut y := by
  have hcont : ContinuousAt Φ x := (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h.1).continuousAt
  filter_upwards [eventually_contDiffAt_and_eq_fderiv_of_isCoordinatePrimitive h, hcont.tendsto.eventually hut, hu.eventuallyEq_nhds] with y h1 h2 h3
  exact ⟨h1.2.1, h1.2.2, h1.1, h2, h3⟩

theorem coframeDeriv_eq_of_isCoordChangeAt {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {u ut : RealFourSpace → ℝ} {z : RealFourSpace}
    (h : IsCoordChangeAt θ Φ u ut z) : coframeDeriv θ u z = fderiv ℝ ut (Φ z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : fderiv ℝ u z = fderiv ℝ ut (Φ z) ∘L fderiv ℝ Φ z := by
    rw [h5.fderiv_eq]; exact fderiv_comp z (SecondDerivComplexStructure.differentiableAt h4) (SecondDerivComplexStructure.differentiableAt h3)
  rw [coframeDeriv, e, ← h1, comp_assoc, IsInvertible.self_comp_inverse h2, comp_id]

theorem coframeSecondDeriv_eq_of_eventually_isCoordChangeAt {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {u ut : RealFourSpace → ℝ} {y : RealFourSpace}
    (h : ∀ᶠ z in 𝓝 y, IsCoordChangeAt θ Φ u ut z) : coframeSecondDeriv θ u y = fderiv ℝ (gradient ut) (Φ y) := by
  have hy := h.self_of_nhds
  have e : (fun z => (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv θ u z)) =ᶠ[𝓝 y] gradient ut ∘ Φ := by
    filter_upwards [h] with z hz
    simp only [Function.comp_apply, coframeDeriv_eq_of_isCoordChangeAt hz]; rfl
  have hg : DifferentiableAt ℝ (gradient ut) (Φ y) := by
    rw [SecondDerivComplexStructure.gradient_eq_dualEquiv_comp]
    exact (SecondDerivComplexStructure.dualEquiv.differentiableAt).comp _ (SecondDerivComplexStructure.differentiableAt_fderiv hy.2.2.2.1)
  rw [coframeSecondDeriv, e.fderiv_eq, fderiv_comp y hg (SecondDerivComplexStructure.differentiableAt hy.2.2.1), ← hy.1, comp_assoc,
    IsInvertible.self_comp_inverse hy.2.1, comp_id]

theorem coframeComplexSecondDeriv_eq_of_eventually_isCoordChangeAt {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {u ut : RealFourSpace → ℝ} {y : RealFourSpace}
    (h : ∀ᶠ z in 𝓝 y, IsCoordChangeAt θ Φ u ut z) : coframeComplexSecondDeriv θ u y = complexSecondDeriv ut (Φ y) := by
  rw [coframeComplexSecondDeriv, coframeSecondDeriv_eq_of_eventually_isCoordChangeAt h]; rfl

theorem exists_smooth_comp_eq_of_isCoordinatePrimitive {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {u : RealFourSpace → ℝ} (h : IsCoordinatePrimitive θ Φ x)
    (hu : IsSmoothNear u x) : ∃ ut : RealFourSpace → ℝ, IsSmoothNear ut (Φ x) ∧ u =ᶠ[𝓝 x] ut ∘ Φ := by
  have hP : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Φ y ∧ (fderiv ℝ Φ y).IsInvertible ∧ ContDiffAt ℝ ∞ u y := by
    filter_upwards [eventually_contDiffAt_and_eq_fderiv_of_isCoordinatePrimitive h, hu] with y h1 h2
    exact ⟨h1.1, h1.2.1 ▸ h1.2.2, h2⟩
  obtain ⟨hΦ, hθ, hi⟩ := h
  have hi' : (fderiv ℝ Φ x).IsInvertible := hθ.self_of_nhds ▸ hi
  obtain ⟨L, hL⟩ := hi'
  have hs : HasStrictFDerivAt Φ (L : RealFourSpace →L[ℝ] RealFourSpace) x := by
    rw [hL]; exact (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hΦ).hasStrictFDerivAt (by simp)
  have ht : (hs.toOpenPartialHomeomorph Φ).symm (Φ x) = x := hs.localInverse_apply_image
  have htar : Φ x ∈ (hs.toOpenPartialHomeomorph Φ).target := hs.image_mem_toOpenPartialHomeomorph_target
  have hc : ContinuousAt (hs.toOpenPartialHomeomorph Φ).symm (Φ x) :=
    (hs.toOpenPartialHomeomorph Φ).continuousAt_symm htar
  have hP' : ∀ᶠ a in 𝓝 (Φ x), ContDiffAt ℝ ∞ Φ ((hs.toOpenPartialHomeomorph Φ).symm a) ∧
      (fderiv ℝ Φ ((hs.toOpenPartialHomeomorph Φ).symm a)).IsInvertible ∧
      ContDiffAt ℝ ∞ u ((hs.toOpenPartialHomeomorph Φ).symm a) := by
    have := hc.tendsto
    rw [ht] at this
    exact this.eventually hP
  refine ⟨u ∘ (hs.toOpenPartialHomeomorph Φ).symm, ?_, ?_⟩
  · filter_upwards [(hs.toOpenPartialHomeomorph Φ).open_target.mem_nhds htar, hP'] with a ha hPa
    obtain ⟨h1, ⟨M, hM⟩, h3⟩ := hPa
    have hsa : ContDiffAt ℝ ∞ (hs.toOpenPartialHomeomorph Φ).symm a := by
      refine (hs.toOpenPartialHomeomorph Φ).contDiffAt_symm (f₀' := M) ha ?_ h1
      rw [hM]; exact (SecondDerivComplexStructure.differentiableAt h1).hasFDerivAt
    exact h3.comp a hsa
  · filter_upwards [hs.eventually_left_inverse] with y hy
    simp only [Function.comp_apply]
    exact congrArg u hy.symm

theorem eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {u ut : RealFourSpace → ℝ} (h : IsCoordinatePrimitive θ Φ x)
    (hut : IsSmoothNear ut (Φ x)) (hu : u =ᶠ[𝓝 x] ut ∘ Φ) :
    (∀ᶠ y in 𝓝 x, coframeComplexSecondDeriv θ u y = complexSecondDeriv ut (Φ y) ∧ coframeDeriv θ u y = fderiv ℝ ut (Φ y)) ∧ ∀ᶠ y in 𝓝 x, IsCoordinatePrimitive θ Φ y := by
  refine ⟨?_, eventually_isCoordinatePrimitive h⟩
  filter_upwards [(eventually_isCoordChangeAt h hut hu).eventually_nhds] with y hy
  exact ⟨coframeComplexSecondDeriv_eq_of_eventually_isCoordChangeAt hy, coframeDeriv_eq_of_isCoordChangeAt hy.self_of_nhds⟩

theorem inverse_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse = 1 := inverse_id

theorem comp_one_self (f : RealFourSpace →L[ℝ] RealFourSpace) : f ∘L (1 : RealFourSpace →L[ℝ] RealFourSpace) = f := by ext; rfl
theorem functional_comp_one (f : RealFourSpace →L[ℝ] ℝ) : f ∘L (1 : RealFourSpace →L[ℝ] RealFourSpace) = f := by ext; rfl

theorem coframeComplexSecondDeriv_one (u : RealFourSpace → ℝ) : coframeComplexSecondDeriv (fun _ => 1) u = complexSecondDeriv u := by
  funext y
  have h1 : ∀ z, coframeDeriv (fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) u z = fderiv ℝ u z := by
    intro z; rw [coframeDeriv, inverse_one, functional_comp_one]
  simp only [coframeComplexSecondDeriv, coframeSecondDeriv, h1, inverse_one, comp_one_self]
  rfl

theorem coframeComplexSecondDeriv_eventuallyEq {θ θ' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u u' : RealFourSpace → ℝ} {x : RealFourSpace} (hθ : θ =ᶠ[𝓝 x] θ')
    (hu : u =ᶠ[𝓝 x] u') : coframeComplexSecondDeriv θ u =ᶠ[𝓝 x] coframeComplexSecondDeriv θ' u' := by
  have h1 : ∀ᶠ y in 𝓝 x, coframeDeriv θ u y = coframeDeriv θ' u' y := by
    filter_upwards [hθ, hu.eventuallyEq_nhds] with y h1 h2
    simp only [coframeDeriv, h1, h2.fderiv_eq]
  filter_upwards [hθ, h1.eventually_nhds] with y hy1 hy2
  have e : (fun z => (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv θ u z)) =ᶠ[𝓝 y]
      (fun z => (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv θ' u' z)) := by
    filter_upwards [hy2] with z hz; rw [hz]
  simp only [coframeComplexSecondDeriv, coframeSecondDeriv, e.fderiv_eq, hy1]

end CoframeComplexSecondDeriv
end MonopoleEquations
