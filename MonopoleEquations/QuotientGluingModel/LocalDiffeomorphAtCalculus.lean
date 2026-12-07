import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusTubeCoordinates

section
variable {E₁ E₂ E₃ H₁ H₂ H₃ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  {P₁ P₂ P₃ : Type} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
  [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [TopologicalSpace P₃] [ChartedSpace H₃ P₃]

theorem isLocalDiffeomorphAt_of_inverse_on_open {f : P₁ → P₂} {g : P₂ → P₁} {S : Set P₁} {T : Set P₂} (hS : IsOpen S)
    (hT : IsOpen T) (hf : MapsTo f S T) (hg : MapsTo g T S) (hgf : ∀ x ∈ S, g (f x) = x)
    (hfg : ∀ y ∈ T, f (g y) = y) (sf : ContMDiffOn I₁ I₂ ∞ f S) (sg : ContMDiffOn I₂ I₁ ∞ g T)
    {x : P₁} (hx : x ∈ S) : IsLocalDiffeomorphAt I₁ I₂ ∞ f x :=
  ⟨{ toFun := f, invFun := g, source := S, target := T, map_source' := hf, map_target' := hg,
     left_inv' := hgf, right_inv' := hfg, open_source := hS, open_target := hT,
     contMDiffOn_toFun := sf, contMDiffOn_invFun := sg }, hx, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_congr_of_eventuallyEq {f g : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x)
    (h : g =ᶠ[𝓝 x] f) : IsLocalDiffeomorphAt I₁ I₂ ∞ g x := by
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 h
  obtain ⟨Φ, hx, he⟩ := hf
  let Ψ : PartialDiffeomorph I₁ I₁ P₁ P₁ ∞ :=
    { toFun := id, invFun := id, source := W, target := W, map_source' := fun _ h => h,
      map_target' := fun _ h => h, left_inv' := fun _ _ => rfl, right_inv' := fun _ _ => rfl,
      open_source := hWo, open_target := hWo,
      contMDiffOn_toFun := contMDiffOn_id, contMDiffOn_invFun := contMDiffOn_id }
  refine ⟨Ψ.trans Φ, ⟨hxW, hx⟩, fun y hy => ?_⟩
  exact (hW hy.1).trans (he hy.2)

theorem exists_localInverse_of_isLocalDiffeomorphAt {f : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) :
    ∃ g : P₂ → P₁, IsLocalDiffeomorphAt I₂ I₁ ∞ g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y :=
  ⟨hf.localInverse, hf.localInverse_isLocalDiffeomorphAt,
    hf.localInverse_left_inv hf.localInverse_mem_target, hf.localInverse_eventuallyEq_right,
    hf.localInverse_eventuallyEq_left⟩

theorem continuousAt_of_isLocalDiffeomorphAt {f : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) :
    ContinuousAt f x := hf.contMDiffAt.continuousAt

theorem isLocalDiffeomorphAt_comp {f : P₁ → P₂} {g : P₂ → P₃} {x : P₁} {y : P₂}
    (hg : IsLocalDiffeomorphAt I₂ I₃ ∞ g y) (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x)
    (h : f x = y) : IsLocalDiffeomorphAt I₁ I₃ ∞ (g ∘ f) x := by
  subst h; exact hf.comp _ _ hg

theorem isLocalDiffeomorphAt_left_of_comp {g : P₁ → P₂} {f : P₂ → P₃} {e : P₁ → P₃} {x : P₁}
    (hg : IsLocalDiffeomorphAt I₁ I₂ ∞ g x) (he : IsLocalDiffeomorphAt I₁ I₃ ∞ e x)
    (h : ∀ᶠ u in 𝓝 x, f (g u) = e u) : IsLocalDiffeomorphAt I₂ I₃ ∞ f (g x) := by
  obtain ⟨k, hk, h0, h1, -⟩ := exists_localInverse_of_isLocalDiffeomorphAt hg
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp he hk h0) ?_
  have : ∀ᶠ y in 𝓝 (g x), f (g (k y)) = e (k y) := (continuousAt_of_isLocalDiffeomorphAt hk).eventually (by rwa [h0])
  filter_upwards [this, h1] with y hy hy1
  rw [Function.comp, ← hy, hy1]
end

section
variable {E₁ E₂ F₁ F₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

theorem isLocalDiffeomorphAt_prodMap {f : E₁ → F₁} {g : E₂ → F₂} {x₁ : E₁} {x₂ : E₂}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E₁) 𝓘(ℝ, F₁) ∞ f x₁)
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E₂) 𝓘(ℝ, F₂) ∞ g x₂) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, F₁ × F₂) ∞ (Prod.map f g) (x₁, x₂) := by
  obtain ⟨Φ, h1, e1⟩ := hf
  obtain ⟨Ψ, h2, e2⟩ := hg
  have a1 := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_toFun
  have a2 := contMDiffOn_iff_contDiffOn.1 Ψ.contMDiffOn_toFun
  have b1 := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun
  have b2 := contMDiffOn_iff_contDiffOn.1 Ψ.contMDiffOn_invFun
  refine isLocalDiffeomorphAt_of_inverse_on_open (S := Φ.source ×ˢ Ψ.source) (T := Φ.target ×ˢ Ψ.target)
    (g := Prod.map Φ.invFun Ψ.invFun) (Φ.open_source.prod Ψ.open_source)
    (Φ.open_target.prod Ψ.open_target) ?_ ?_ ?_ ?_ ?_ ?_ ⟨h1, h2⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · show f p.1 ∈ _; rw [e1 hp.1]; exact Φ.map_source' hp.1
    · show g p.2 ∈ _; rw [e2 hp.2]; exact Ψ.map_source' hp.2
  · intro p hp; exact ⟨Φ.map_target' hp.1, Ψ.map_target' hp.2⟩
  · intro p hp
    show (Φ.invFun (f p.1), Ψ.invFun (g p.2)) = p
    rw [e1 hp.1, e2 hp.2]
    exact Prod.ext (Φ.left_inv' hp.1) (Ψ.left_inv' hp.2)
  · intro p hp
    show (f (Φ.invFun p.1), g (Ψ.invFun p.2)) = p
    rw [e1 (Φ.map_target' hp.1), e2 (Ψ.map_target' hp.2)]
    exact Prod.ext (Φ.right_inv' hp.1) (Ψ.right_inv' hp.2)
  · rw [contMDiffOn_iff_contDiffOn]
    have := a1.prodMap a2
    refine this.congr fun p hp => ?_
    show (f p.1, g p.2) = (Φ p.1, Ψ p.2)
    rw [e1 hp.1, e2 hp.2]
  · rw [contMDiffOn_iff_contDiffOn]
    exact b1.prodMap b2
end

end MonopoleEquations.TorusTubeCoordinates
