import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationDegreeEquation
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationRealizationSign
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationPerturbation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem exists_involution_completedLevel (hE : ContinuousExtensionProperties) (hD : CoordinateScaleDifferentialBounds) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {L : W →L[ℝ] W} (h : κ.IsConstantBundleMap κ L)
    (hL : ∀ w, L (L w) = w) (σ : InnerProductScale κ.smoothSections) (hσ : IsEquivalentToCoordinateNorm σ) (k : ℕ) :
    ∃ (C : κ.smoothSections →ₗ[ℝ] κ.smoothSections) (a : σ.CompletedLevel k ≃L[ℝ] σ.CompletedLevel k), (∀ u a x, (C u).1 a x = L (u.1 a x)) ∧
      (∀ u, a (σ.toCompletedLevel k u) = σ.toCompletedLevel k (C u)) ∧ ∀ x, a (a x) = x := by
  obtain ⟨a, h1, h2⟩ := exists_involutive_extension hE σ k (sectionMap h)
    ((hD X 𝒜 W κ hκ W κ hκ σ σ hσ hσ _ k).2.1 (isZerothOrderDiffOp_sectionMap h)) (fun u => smoothSections_ext fun a x _ => hL _)
  exact ⟨sectionMap h, a, fun _ _ _ => rfl, h1, h2⟩

theorem affine_involutive {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (C : S →ₗ[ℝ] S) (u₀ : S)
    (a : σ.CompletedLevel k ≃L[ℝ] σ.CompletedLevel k) (ha : ∀ u, a (σ.toCompletedLevel k u) = σ.toCompletedLevel k (C u)) (haa : ∀ x, a (a x) = x)
    (h : C (C 0 + u₀) + u₀ = 0) (x : σ.CompletedLevel k) : a (a x + σ.toCompletedLevel k u₀) + σ.toCompletedLevel k u₀ = x := by
  rw [map_zero, zero_add] at h
  rw [map_add, haa, ha, add_assoc, ← map_add, h, map_zero, add_zero]

end RealStructureConjugation
end MonopoleEquations
