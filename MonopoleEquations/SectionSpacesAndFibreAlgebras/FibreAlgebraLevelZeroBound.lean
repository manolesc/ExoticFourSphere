import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology RealInnerProductSpace ContDiff Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraMonoid

theorem jetNormSq_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (x : RealFourSpace) :
    jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem levelZero_le_sq_mul_volume_of_norm_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Set RealFourSpace) (hK : IsCompact K)
    (f : RealFourSpace → W) (R : ℝ) (hR : ∀ x ∈ K, ‖f x‖ ≤ R) : integralJetNormSq K 0 f ≤ R ^ 2 * volume.real K := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => jetNormSq 0 f x) (C := R ^ 2)
    hK.measure_lt_top (fun x hx => by
      rw [jetNormSq_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hR x hx) 2)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ h)

theorem exists_norm_zero_le_of_forall_norm_le {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections)
    (hσ : IsEquivalentToCoordinateNorm σ) (hK : Nonempty (CompactShrinking 𝒜)) (S : Set κ.smoothSections) (R : ℝ)
    (hR : ∀ g ∈ S, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖g.1 a x‖ ≤ R) : ∃ C, ∀ g ∈ S, σ.levelNorm 0 g ≤ C := by
  obtain ⟨K⟩ := hK
  obtain ⟨C0, hC0, hC⟩ := hσ K 0
  refine ⟨√(C0 * ∑ a, R ^ 2 * volume.real (K.compactPiece a)), fun g hg => ?_⟩
  refine Real.sqrt_le_sqrt ((hC g).1.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hC0.le
  exact Finset.sum_le_sum fun a _ =>
    levelZero_le_sq_mul_volume_of_norm_le _ (K.isCompact a) _ R fun x hx => hR g hg a x (K.subset_chartTarget a hx)

end FibreAlgebraMonoid
end MonopoleEquations
