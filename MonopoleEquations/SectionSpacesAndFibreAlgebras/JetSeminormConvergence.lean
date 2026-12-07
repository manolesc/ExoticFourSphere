import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedSolutionsAndRealizations
import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompletedLevelInclusions
open scoped Topology ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace ZeroSetRegularity

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

lemma jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma tendsto_jetSeminorm_zero (K : Set RealFourSpace) (hK : IsCompact K) (k : ℕ) (f : ℕ → RealFourSpace → W)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, jetNormSq k (f n) x < ε) :
    Tendsto (fun n => integralJetNormSq K k (f n)) atTop (𝓝 0) := by
  have hμ : volume K < ⊤ := hK.measure_lt_top
  have hr : 0 ≤ volume.real K := measureReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * (volume.real K + 1)) := by positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h _ hδ)
  refine ⟨N0, fun n hn => ?_⟩
  have h1 : ‖integralJetNormSq K k (f n)‖ ≤ ε / (2 * (volume.real K + 1)) * volume.real K :=
    norm_setIntegral_le_of_norm_le_const hμ fun x hx => by
      rw [Real.norm_of_nonneg (jetNormSq_nonneg k (f n) x)]
      exact (hN0 n hn x hx).le
  have h2 : ε / (2 * (volume.real K + 1)) * volume.real K < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [dist_zero_right]
  exact h1.trans_lt h2

variable [Fact ContinuousExtensionProperties]

lemma tendsto_toCompletedLevel_of_smoothConvergence {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜) (m : ℕ)
    (v : ℕ → κ.smoothSections) (w : κ.smoothSections) (h : 𝒜.TendstoInSmoothTopology (fun n => (v n).1) w.1) :
    Tendsto (fun n => σ.toCompletedLevel m (v n)) atTop (𝓝 (σ.toCompletedLevel m w)) := by
  obtain ⟨C, hC0, hC⟩ := hσ K m
  have hfn : ∀ a, Tendsto (fun n => integralJetNormSq (K.compactPiece a) m ((v n).1 a - w.1 a)) atTop (𝓝 0) := fun a =>
    tendsto_jetSeminorm_zero (K.compactPiece a) (K.isCompact a) m _ (h a (K.compactPiece a) m (K.isCompact a) (K.subset_chartTarget a))
  have hcn : Tendsto (fun n => K.jetNormSq m (v n - w).1) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 𝒜.numCharts)) fun a _ => hfn a
    simp only [Finset.sum_const_zero] at this
    exact this
  have hsq : Tendsto (fun n => √(C * K.jetNormSq m (v n - w).1)) atTop (𝓝 0) := by
    have h0 := hcn.const_mul C
    rw [mul_zero] at h0
    have := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at this
    exact this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsq
  rw [← map_sub, norm_toCompletedLevel]
  exact Real.sqrt_le_sqrt (hC (v n - w)).1

end ZeroSetRegularity
end MonopoleEquations
