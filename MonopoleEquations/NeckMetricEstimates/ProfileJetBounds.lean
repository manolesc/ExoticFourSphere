import MonopoleEquations.NeckMetricEstimates.RescaledProfileHeightScaleBounds
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds
open BubbleGluing

theorem jetBoundedOn_mono {k : ℕ} {C C' : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (h : JetBoundedOn k C S f) (hC : C ≤ C') :
    JetBoundedOn k C' S f := fun x hx => ⟨(h x hx).1, fun j hj => ((h x hx).2 j hj).trans hC⟩

theorem exists_jetBoundedOn_potentialPerturbation [Fact ProfileFunctionProperties] (κ : ℝ) (k : ℕ) : ∃ C : ℝ, ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ → ∀ p a₀ b₀, 2 < a₀ → 0 ≤ b₀ →
    let S := {t : ℝ × ℝ | |t.1 - 1| ≤ 1 / 2 ∧ |t.2 - 1| ≤ 1 / 2 ∧
      K.IsAdmissibleHeightDepth p (a₀ * t.1) ((K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset)}
    JetBoundedOn k C S (fun t => K.potentialPerturbation p (a₀ * t.1, (K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset) + 2 * Real.log a₀ - 2 * Real.log K.constants.lengthOffset) ∧
    JetBoundedOn k C S (fun t => Real.log (K.widthOfDepth p ((K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset)) - Real.log (K.widthOfDepth p b₀)) ∧
    JetBoundedOn k C S (fun t => K.depthCutoff ((K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset)) := by
  obtain ⟨C1, h1⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_rescaledProfile k)
  obtain ⟨C2, h2⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_logWidthRatio k)
  obtain ⟨C3, h3⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_depthCutoffOfRatio k)
  refine ⟨max C1 (max C2 C3), fun K hN _ p a₀ b₀ ha hb => ?_⟩
  intro S
  by_cases hne : S.Nonempty
  · let j : JetBoundDataWithNonemptySet := ⟨⟨K, p, a₀, b₀, hN, ha, hb⟩, hne⟩
    exact ⟨jetBoundedOn_mono (h1 j) (le_max_left _ _),
      jetBoundedOn_mono (h2 j) ((le_max_left _ _).trans (le_max_right _ _)),
      jetBoundedOn_mono (h3 j) ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have e : ∀ C (f : ℝ × ℝ → ℝ), JetBoundedOn k C S f := fun C f x hx => absurd ⟨x, hx⟩ hne
    exact ⟨e _ _, e _ _, e _ _⟩

end ProfileJetBounds

open BubbleGluing ProfileJetBounds in
theorem profileJetBounds_holds [Fact ProfileFunctionProperties] : BubbleGluing.ProfileJetBounds :=
  ⟨fun K hN p ah b hR => isSmoothNear_and_widthOfDepth_bounds K hN p ah b hR, fun κ k => exists_jetBoundedOn_potentialPerturbation κ k⟩

instance instFactProfileJetBounds [Fact BubbleGluing.ProfileFunctionProperties] : Fact BubbleGluing.ProfileJetBounds := ⟨profileJetBounds_holds⟩

end MonopoleEquations
