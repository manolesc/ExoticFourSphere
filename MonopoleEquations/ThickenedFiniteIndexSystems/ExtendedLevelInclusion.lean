import MonopoleEquations.ThickenedFiniteIndexSystems.ThickenedZeroSetRegionLifts
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLevelInclusion
open ThickeningData

theorem toCompletedLevel_injective {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (m : ℕ) :
    Function.Injective (σ.toCompletedLevel m) := by
  intro a b h
  exact UniformSpace.Completion.coe_injective (σ.Level m) h

theorem smoothExtensionInto_toCompletedLevel {S A : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (σ : InnerProductScale S) (m : ℕ) (κ : ℝ → S → A) (h : σ.HasSmoothExtensionsInto κ) (hm : 8 ≤ m) (t : ℝ) (u : S) :
    σ.smoothExtensionInto m κ t (σ.toCompletedLevel m u) = κ t u := by
  have hx : ∃ f, σ.IsSmoothExtensionInto m κ f := h m hm
  unfold InnerProductScale.smoothExtensionInto
  rw [dif_pos hx]
  exact hx.choose_spec.2 t u

theorem isEquivariantPerturbation_mono {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G) {O O' : Set (ℝ × X)} {σ : ℝ → X → Y} (h : 𝒢.IsEquivariantPerturbation O σ)
    (hO : O' ⊆ O) : 𝒢.IsEquivariantPerturbation O' σ :=
  ⟨h.contDiffOn.mono hO, fun t x g hx => h.apply_action_eq t x g (hO hx), fun t x hx => h.isFiniteRankLimit_fderiv t x (hO hx)⟩

theorem finrank_ker_eq_of_surjective_of_index_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (P : E →L[ℝ] F) (hs : Function.Surjective P) (r : ℕ) (hi : index P = r) :
    Module.finrank ℝ P.ker = r := by
  have htop : P.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hq : Module.finrank ℝ (F ⧸ P.range) = 0 := by
    have : Subsingleton (F ⧸ P.range) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top
    exact Module.finrank_zero_of_subsingleton
  unfold index at hi
  have : (Module.finrank ℝ P.ker : ℤ) = r := by rw [← hi]; simp [hq]
  exact_mod_cast this

variable {SX SY SA SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SA] [Module ℝ SA] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}

def toExtendedLevelLinearMap (Θ : ThickeningData SX SY SA SW SP N) (k : ℕ) : (SW × RealCoordinateSpace N × RealCoordinateSpace N) →ₗ[ℝ] Θ.ExtendedLevel k :=
  (Θ.sectionScale.toCompletedLevel (k + 1)).prodMap LinearMap.id

theorem toExtendedLevelLinearMap_apply (Θ : ThickeningData SX SY SA SW SP N) (k : ℕ) (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    toExtendedLevelLinearMap Θ k ξ = Θ.toExtendedLevel k ξ := rfl

theorem toExtendedLevel_injective (Θ : ThickeningData SX SY SA SW SP N) (k : ℕ) : Function.Injective (Θ.toExtendedLevel k) := by
  intro a b h
  have h' : (Θ.sectionScale.toCompletedLevel (k + 1) a.1, a.2) = (Θ.sectionScale.toCompletedLevel (k + 1) b.1, b.2) := h
  exact Prod.ext (toCompletedLevel_injective _ _ (Prod.mk.inj h').1) (Prod.mk.inj h').2

theorem toExtendedLevel_zero (Θ : ThickeningData SX SY SA SW SP N) (k : ℕ) : Θ.toExtendedLevel k 0 = 0 := by
  rw [← toExtendedLevelLinearMap_apply, map_zero]

end ExtendedLevelInclusion
end MonopoleEquations
