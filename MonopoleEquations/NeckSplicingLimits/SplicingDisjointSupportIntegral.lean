import MonopoleEquations.NeckSplicingLimits.SplicingOperatorLocality
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleSplicingSum
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}

theorem integral_inner_sum_eq_sum_of_disjoint_support [MeasurableSpace X] [BorelSpace X] [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {K : Type} [Fintype K] (f g : K → 𝒜.LocalFamily W)
    (hc : ∀ k, 𝒜.IsContinuous fun a x => ⟪f k a x, g k a x⟫)
    (hs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ k₀, ∀ k, k ≠ k₀ → f k a x = 0 ∧ g k a x = 0) :
    G.integral (fun a x => ⟪∑ k, f k a x, ∑ k, g k a x⟫) = ∑ k, G.integral (fun a x => ⟪f k a x, g k a x⟫) := by
  have MA := (Fact.out (p := IntegralPropertiesHold)) G
  rw [← MA.integral_finset_sum Finset.univ (f := fun k a x => ⟪f k a x, g k a x⟫) (fun k _ => hc k)]
  apply MA.integral_congr
  intro a x hx
  obtain ⟨k₀, hk⟩ := hs a x hx
  simp only
  rw [Finset.sum_eq_single k₀ (fun k _ h => (hk k h).1) (by simp),
    Finset.sum_eq_single k₀ (fun k _ h => (hk k h).2) (by simp),
    Finset.sum_eq_single k₀ (fun k _ h => by simp [(hk k h).1]) (by simp)]

theorem integral_eq_of_eqOn_add_sum [MeasurableSpace X] [BorelSpace X] [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {K : Type}
    [Fintype K] (F₀ : 𝒜.LocalFamily ℝ) (F : K → 𝒜.LocalFamily ℝ) (hF : ∀ k, 𝒜.IsContinuous (F k)) (H : 𝒜.LocalFamily ℝ)
    (hH : 𝒜.EqOnTargets H (fun a x => F₀ a x + ∑ k, F k a x)) :
    |G.integral H| ≤ |G.integral F₀| + ∑ k, |G.integral (F k)| := by
  have MA := (Fact.out (p := IntegralPropertiesHold)) G
  rw [MA.integral_congr hH]
  have hgl : ∀ p, 𝒜.globalize (fun a x => F₀ a x + ∑ k, F k a x) p =
      𝒜.globalize F₀ p + ∑ k, 𝒜.globalize (F k) p := fun p => rfl
  have hIs : Integrable (fun p => ∑ k, 𝒜.globalize (F k) p) G.frameVolumeMeasure :=
    integrable_finsetSum _ (fun k _ => MA.integrable_globalize (hF k))
  have hnn : 0 ≤ |G.integral F₀| + ∑ k, |G.integral (F k)| := by positivity
  by_cases hI : Integrable (𝒜.globalize F₀) G.frameVolumeMeasure
  · have e : G.integral (fun a x => F₀ a x + ∑ k, F k a x) = G.integral F₀ + ∑ k, G.integral (F k) := by
      show ∫ p, 𝒜.globalize _ p ∂G.frameVolumeMeasure = ∫ p, 𝒜.globalize F₀ p ∂G.frameVolumeMeasure + ∑ k, ∫ p, 𝒜.globalize (F k) p ∂G.frameVolumeMeasure
      simp_rw [hgl]
      rw [integral_add hI hIs, integral_finsetSum _ (fun k _ => MA.integrable_globalize (hF k))]
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  · have hn : ¬ Integrable (𝒜.globalize (fun a x => F₀ a x + ∑ k, F k a x)) G.frameVolumeMeasure := by
      intro h
      apply hI
      refine (h.sub hIs).congr (Eventually.of_forall fun p => ?_)
      simp [hgl]
    have : G.integral (fun a x => F₀ a x + ∑ k, F k a x) = 0 := integral_undef hn
    rw [this, abs_zero]
    exact hnn

variable [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

theorem isContinuous_inner_fst_of_isSmoothSection [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} (G : OrthonormalFrameMetric 𝒜) (hV : B.negativeFieldCocycle.IsOrthogonalCocycle)
    {u v : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hu : B.negativeFieldCocycle.IsSmoothSection u) (hv : B.negativeFieldCocycle.IsSmoothSection v) :
    𝒜.IsContinuous (fun a x => ⟪(u a x).fst, (v a x).fst⟫) := by
  have A := (Fact.out (p := HasSmoothSectionCalculus)) G B.negativeFieldCocycle B.negativeFieldCocycle
  let πf : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V := orthogonalSumProd (orthogonalSumFst _ _) 0
  have hom : B.negativeFieldCocycle.IsConstantBundleMap B.negativeFieldCocycle πf := by
    intro a b x hx
    refine ContinuousLinearMap.ext fun w => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp [πf, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, LiftedPrincipalBundle.negativeFieldCocycle, TransitionCocycle.orthogonalSum]
  have h3 := (A.isSmooth_inner hV (A.isSmoothSection_map hom hu) (A.isSmoothSection_map hom hv)).1
  convert h3 using 3 with a x
  simp [πf, orthogonalSumProd, orthogonalSumFst, WithLp.prod_inner_apply]

theorem isContinuous_inner_snd_of_isSmoothSection [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} (G : OrthonormalFrameMetric 𝒜) (hV : B.negativeFieldCocycle.IsOrthogonalCocycle)
    {u v : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hu : B.negativeFieldCocycle.IsSmoothSection u) (hv : B.negativeFieldCocycle.IsSmoothSection v) :
    𝒜.IsContinuous (fun a x => ⟪(u a x).snd, (v a x).snd⟫) := by
  have A := (Fact.out (p := HasSmoothSectionCalculus)) G B.negativeFieldCocycle B.negativeFieldCocycle
  let πs : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V := orthogonalSumProd 0 (orthogonalSumSnd _ _)
  have hom : B.negativeFieldCocycle.IsConstantBundleMap B.negativeFieldCocycle πs := by
    intro a b x hx
    refine ContinuousLinearMap.ext fun w => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp [πs, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, LiftedPrincipalBundle.negativeFieldCocycle, TransitionCocycle.orthogonalSum]
  have h3 := (A.isSmooth_inner hV (A.isSmoothSection_map hom hu) (A.isSmoothSection_map hom hv)).1
  convert h3 using 3 with a x
  simp [πs, orthogonalSumProd, orthogonalSumSnd, WithLp.prod_inner_apply]

end BubbleSplicingSum
end MonopoleEquations
