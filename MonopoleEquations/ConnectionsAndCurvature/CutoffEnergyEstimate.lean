import MonopoleEquations.ConnectionsAndCurvature.CutoffEnergyDensityIntegralBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

theorem integral_eq_zero_of_forall_eq_zero {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
    {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} (hM : G.IntegralProperties) {g : 𝒜.LocalFamily ℝ} (h : ∀ a x, g a x = 0) :
    G.integral g = 0 := by
  have e : g = fun a x => (0 : ℝ) * g a x := by funext a x; simp [h]
  rw [e, hM.integral_const_mul]; simp

end CutoffEnergyDensityEstimate
open CutoffEnergyDensityEstimate

theorem cutoffWeightedEnergyEstimate_holds [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact CutoffIntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] : CutoffWeightedEnergyEstimate := by
  refine ⟨768, by norm_num, ?_⟩
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M t Ω ζ f u f₀ f₁ hP ht hΩ hN hζ hs hf hbd hu hsol
  have hM : M.frameGeometry.IntegralProperties := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  have hIB : 0 ≤ M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) :=
    hM.integral_nonneg fun a x _ => by simp only [cutoffSqTwistedCovDerivNormSq]; positivity
  have hIQ : 0 ≤ M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u) := hM.integral_nonneg fun a x _ => by simp only [cutoffDerivSqMulMatterNormSq]; positivity
  refine ⟨antiholomorphicPartNormSq_nonneg_and_le_momentDensity M ht hsol, ?_, ?_⟩
  · show M.frameGeometry.integral (cutoffSqEnergyDensity M t ζ f u) ≤ 768 * Real.exp (f₁ - f₀) * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u)
    by_cases hle : f₀ ≤ f₁
    · set E := Real.exp ((f₁ - f₀) / 2) with hEdef
      have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
      have hKk : Real.exp (f₁ / 2) * Real.exp (-f₀ / 2) = E := by
        rw [← Real.exp_add]; congr 1; ring
      have hE2 : Real.exp (f₁ - f₀) = E ^ 2 := by
        rw [sq, hEdef, ← Real.exp_add]; congr 1; ring
      have h3 := le_mul_add_of_forall_pos_le (IW := M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u)) hE1 hIB hIQ (by norm_num : (0 : ℝ) < 1 / 4)
        fun δ hδ => by
          have := integral_cutoffSqMomentDensity_le M hP ht hΩ hN hζ hs hf hbd hu hsol hδ
          rwa [hKk] at this
      have h2 := integral_cutoffSqEnergyDensity_le M hP hΩ hN hζ hs hf hu hsol
      rw [hE2]
      have hE2' : 1 ≤ E ^ 2 := by nlinarith
      norm_num at h3
      nlinarith [mul_le_mul_of_nonneg_right hE2' hIQ]
    · have hz : ∀ p, ζ p = 0 := by
        intro p
        by_contra hp
        have := hbd p (hs (subset_tsupport ζ (Function.mem_support.2 hp)))
        exact hle (this.1.trans this.2)
      rw [integral_eq_zero_of_forall_eq_zero hM fun a x => by simp only [cutoffSqEnergyDensity]; rw [show 𝒜.localize ζ a x = 0 from hz _]; simp]
      positivity
  · show ∀ ε, 0 < ε → M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u) ≤ ε * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) +
      768 * (1 + ε⁻¹) * Real.exp (f₁ - f₀) * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u)
    intro ε hε
    by_cases hle : f₀ ≤ f₁
    · set E := Real.exp ((f₁ - f₀) / 2) with hEdef
      have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
      have hKk : Real.exp (f₁ / 2) * Real.exp (-f₀ / 2) = E := by
        rw [← Real.exp_add]; congr 1; ring
      have hE2 : Real.exp (f₁ - f₀) = E ^ 2 := by
        rw [sq, hEdef, ← Real.exp_add]; congr 1; ring
      have h3 := le_mul_add_of_forall_pos_le (IW := M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u)) hE1 hIB hIQ hε
        fun δ hδ => by
          have := integral_cutoffSqMomentDensity_le M hP ht hΩ hN hζ hs hf hbd hu hsol hδ
          rwa [hKk] at this
      rw [hE2]
      have h0 : 0 ≤ (1 + ε⁻¹) * E ^ 2 * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u) := by positivity
      nlinarith
    · have hz : ∀ p, ζ p = 0 := by
        intro p
        by_contra hp
        have := hbd p (hs (subset_tsupport ζ (Function.mem_support.2 hp)))
        exact hle (this.1.trans this.2)
      rw [integral_eq_zero_of_forall_eq_zero hM fun a x => by simp only [cutoffSqMomentDensity]; rw [show 𝒜.localize ζ a x = 0 from hz _]; simp]
      positivity

instance instFactCurvatureIdentityEstimate
    [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact CutoffIntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] : Fact CutoffWeightedEnergyEstimate := ⟨cutoffWeightedEnergyEstimate_holds⟩

end MonopoleEquations
