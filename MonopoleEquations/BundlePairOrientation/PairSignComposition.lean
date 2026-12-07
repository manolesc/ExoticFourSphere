import MonopoleEquations.BundlePairOrientation.OrthogonalSumMapCalculus
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalSumMapCalculus

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W U U' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U']

def pairSignComp (G : OrthonormalFrameMetric 𝒜) (C : BundlePairWithSymbol 𝒜 U U') (Φ : (W →L[ℝ] W) → (U →L[ℝ] U))
    (Ψ : (W →L[ℝ] W) → (U' →L[ℝ] U')) (k : ℕ) (L : 𝒜.LocalFamily (W →L[ℝ] W)) : ℤ :=
  C.orientationSignOfFamilies G k (fun a x => Φ (L a x)) fun a x => Ψ (L a x)

theorem pairSignComp_sign_and_map_mul [Fact OrientationSignHomomorphism] (G : OrthonormalFrameMetric 𝒜) (C : BundlePairWithSymbol 𝒜 U U') (hC : C.IsAnticommutingSymbol G) (κ : TransitionCocycle 𝒜 W)
    (Φ : (W →L[ℝ] W) → (U →L[ℝ] U)) (Ψ : (W →L[ℝ] W) → (U' →L[ℝ] U'))
    (h1 : Φ 1 = 1) (h1' : Ψ 1 = 1) (hn : Φ (-1) = -1) (hn' : Ψ (-1) = -1)
    (hm : ∀ L L', Φ (L * L') = Φ L * Φ L') (hm' : ∀ L L', Ψ (L * L') = Ψ L * Ψ L')
    (hiso : ∀ L, κ.IsBundleIsomorphism κ L → C.IsIso C (fun a x => Φ (L a x)) fun a x => Ψ (L a x)) (k : ℕ) :
    pairSignComp G C Φ Ψ k (fun _ _ => 1) = 1 ∧
    pairSignComp G C Φ Ψ k (fun _ _ => -1) = (if Even (C.index G) then 1 else -1) ∧
    ∀ L, κ.IsBundleIsomorphism κ L → (pairSignComp G C Φ Ψ k L = 1 ∨ pairSignComp G C Φ Ψ k L = -1) ∧
      (∀ L₁, 𝒜.EqOnTargets L₁ L → pairSignComp G C Φ Ψ k L₁ = pairSignComp G C Φ Ψ k L) ∧
      ∀ L₁, κ.IsBundleIsomorphism κ L₁ →
        pairSignComp G C Φ Ψ k (fun a x => L a x * L₁ a x) = pairSignComp G C Φ Ψ k L * pairSignComp G C Φ Ψ k L₁ := by
  obtain ⟨⟨-, hA1⟩, ⟨-, hAn⟩, hA⟩ := (Fact.out : OrientationSignHomomorphism) X 𝒜 G U U' C hC k
  refine ⟨?_, ?_, fun L hL => ?_⟩
  · show C.orientationSignOfFamilies G k (fun _ _ => Φ 1) (fun _ _ => Ψ 1) = 1
    rw [h1, h1']; exact hA1
  · show C.orientationSignOfFamilies G k (fun _ _ => Φ (-1)) (fun _ _ => Ψ (-1)) = _
    rw [hn, hn']; exact hAn
  obtain ⟨hpm, heq, hmul⟩ := hA _ _ (hiso L hL)
  refine ⟨hpm, fun L₁ hL₁ => ?_, fun L₁ hL₁ => ?_⟩
  · exact (heq (fun a x => Φ (L₁ a x)) (fun a x => Ψ (L₁ a x))
      (fun a x hx => congrArg Φ (hL₁ a hx)) (fun a x hx => congrArg Ψ (hL₁ a hx))).2
  · have e1 : (fun a x => Φ (L a x * L₁ a x)) = fun a x => Φ (L a x) * Φ (L₁ a x) := by
      funext a x; exact hm _ _
    have e2 : (fun a x => Ψ (L a x * L₁ a x)) = fun a x => Ψ (L a x) * Ψ (L₁ a x) := by
      funext a x; exact hm' _ _
    show C.orientationSignOfFamilies G k (fun a x => Φ (L a x * L₁ a x)) (fun a x => Ψ (L a x * L₁ a x)) = _
    rw [e1, e2]
    exact (hmul _ _ (hiso L₁ hL₁)).2

end OrthogonalSumMapCalculus
end MonopoleEquations
