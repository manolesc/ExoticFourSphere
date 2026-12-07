import MonopoleEquations.SectionSpacesAndFibreAlgebras.LineChartFunction

open scoped Topology ContDiff RealInnerProductSpace Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {n : ℝ → 𝒜.LocalFamily (W → W')}

theorem hasDerivAt_toCompletedLevel_along_line [Fact ContinuousExtensionProperties] {σ' : InnerProductScale κ'.smoothSections} (hσ' : IsEquivalentToCoordinateNorm σ') (hn : κ.IsSmoothFibreMapFamily κ' n)
    (K : CompactShrinking 𝒜) (m : ℕ) (S : ℝ → κ'.smoothSections) (u v : κ.smoothSections) (t τ : ℝ)
    (hS : ∀ r a, ∀ x ∈ 𝒜.chartTarget a, (S r).1 a x = n (t + r * τ) a x (u.1 a x + r • v.1 a x))
    (G : κ'.smoothSections) (hG : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      G.1 a x = τ • timeDerivFamily n t a x (u.1 a x) + fderiv ℝ (n t a x) (u.1 a x) (v.1 a x)) :
    HasDerivAt (fun r => σ'.toCompletedLevel m (S r)) (σ'.toCompletedLevel m G) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨C, hC, hCb⟩ := hσ' K m
  set w : ℝ → κ'.smoothSections := fun r => r⁻¹ • (S r - S 0) - G with hw
  have hnorm : ∀ r : ℝ, ‖r⁻¹ • (σ'.toCompletedLevel m (S (0 + r)) - σ'.toCompletedLevel m (S 0)) - σ'.toCompletedLevel m G‖ = σ'.levelNorm m (w r) := by
    intro r
    rw [zero_add, ← map_sub, ← map_smul, ← map_sub, ((Fact.out : ContinuousExtensionProperties) _ σ' _ σ' m m).1]
  have hu : ∀ a, ContDiffOn ℝ ∞ (u.1 a) (𝒜.chartTarget a) := fun a => u.2.1.1 a
  have hv : ∀ a, ContDiffOn ℝ ∞ (v.1 a) (𝒜.chartTarget a) := fun a => v.2.1.1 a
  have hcn : Tendsto (fun r => K.jetNormSq m (w r).1) (𝓝[≠] 0) (𝓝 0) := by
    have e : (fun r => K.jetNormSq m (w r).1) = fun r => ∑ a, integralJetNormSq (K.compactPiece a) m (fun x =>
        r⁻¹ • (lineChartFunction n a t τ u.1 v.1 (r, x) - lineChartFunction n a t τ u.1 v.1 (0, x)) -
          partialDerivTime (lineChartFunction n a t τ u.1 v.1) (0, x)) := by
      funext r
      unfold CompactShrinking.jetNormSq
      refine Finset.sum_congr rfl fun a _ =>
        jetNorm_congr_of_eqOn (K.isCompact a) (𝒜.chart a).open_target (K.subset_chartTarget a) m fun x hx => ?_
      show (w r).1 a x = _
      simp only [w, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply]
      rw [hS r a x hx, hS 0 a x hx, hG a x hx, partialDeriv_lineChartFunction_zero hn a t τ u.1 v.1 (hu a) (hv a) hx]
      rfl
    rw [e]
    have := tendsto_finset_sum (Finset.univ : Finset (Fin 𝒜.numCharts)) fun a _ =>
      tendsto_integralJetNormSq_differenceQuotient_sub (𝒜.chart a).open_target (contDiffOn_lineChartFunction hn a t τ u.1 v.1 (hu a) (hv a)) (K.isCompact a) (K.subset_chartTarget a) m
    simpa using this
  have hlim : Tendsto (fun r => √(C * K.jetNormSq m (w r).1)) (𝓝[≠] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (hcn.const_mul C)
    simp only [mul_zero, Real.sqrt_zero] at this
    exact this
  refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) hlim
  rw [hnorm]
  exact Real.sqrt_le_sqrt (hCb (w r)).1

end SuperpositionOperatorSmoothness
end MonopoleEquations
