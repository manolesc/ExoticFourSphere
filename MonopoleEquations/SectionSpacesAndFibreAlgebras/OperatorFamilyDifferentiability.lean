import MonopoleEquations.SectionSpacesAndFibreAlgebras.OperatorExtensionDerivative
open scoped Topology ContDiff Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace OperatorPathDifferentiability

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem contDiff_continuousExtension_of_contDiff_coefficients (hS : AtlasShrinkingExists) (hE : ContinuousExtensionProperties) (hC : CoordinateScaleDifferentialBounds) {κ : TransitionCocycle 𝒜 W}
    {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') {k l : ℕ} (n : ℕ) :
    ∀ (P : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (A : ℝ → 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W'))
      (B : ℝ → 𝒜.LocalFamily (W →L[ℝ] W')),
    (∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a)) →
    (∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a)) →
    (∀ t, IsFirstOrderRepresentedBy (P t) (A t) (B t)) → (l = k + 1 ∨ (l = k ∧ ∀ t, A t = 0)) →
    ContDiff ℝ n (fun t => σ.continuousExtension σ' l k (P t)) := by
  induction n with
  | zero =>
    intro P A B hA hB hR hl
    obtain ⟨P', hP'⟩ := exists_isFirstOrderRepresentedBy_timeDerivFamily hA hB hR
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_continuousExtension hS hE hC hκ hκ' hσ hσ' hA hB hR hP' hl t).continuousAt)
  | succ n ih =>
    intro P A B hA hB hR hl
    obtain ⟨P', hP'⟩ := exists_isFirstOrderRepresentedBy_timeDerivFamily hA hB hR
    have hd := fun t => hasDerivAt_continuousExtension hS hE hC hκ hκ' hσ hσ' hA hB hR hP' hl t
    have hderiv : deriv (fun t => σ.continuousExtension σ' l k (P t)) = fun t => σ.continuousExtension σ' l k (P' t) :=
      funext fun t => (hd t).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    exact ih P' (timeDerivFamily A) (timeDerivFamily B) (contDiffOn_timeDerivFamily hA) (contDiffOn_timeDerivFamily hB) hP'
      (hl.imp_right fun h => ⟨h.1, timeDerivFamily_eq_zero h.2⟩)

end OperatorPathDifferentiability

open OperatorPathDifferentiability in
theorem contDiffFamilyDifferentialOperator [Fact AtlasShrinkingExists] [Fact ContinuousExtensionProperties] [Fact CoordinateScaleDifferentialBounds] : ContDiffFamilyDifferentialOperator := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ W' _ _ _ κ' hκ' σ σ' hσ hσ' P A B hA hB hR k
  have hS : AtlasShrinkingExists := Fact.out
  have hE : ContinuousExtensionProperties := Fact.out
  have hC : CoordinateScaleDifferentialBounds := Fact.out
  exact ⟨contDiff_infty.2 fun n => contDiff_continuousExtension_of_contDiff_coefficients hS hE hC hκ hκ' hσ hσ' n P A B hA hB hR (Or.inl rfl),
    fun h0 => contDiff_infty.2 fun n =>
      contDiff_continuousExtension_of_contDiff_coefficients hS hE hC hκ hκ' hσ hσ' (k := k) (l := k) n P A B hA hB hR (Or.inr ⟨rfl, h0⟩)⟩

instance instFactContDiffFamilyDifferentialOperator [Fact AtlasShrinkingExists] [Fact ContinuousExtensionProperties]
    [Fact CoordinateScaleDifferentialBounds] : Fact ContDiffFamilyDifferentialOperator := ⟨contDiffFamilyDifferentialOperator⟩

end MonopoleEquations
