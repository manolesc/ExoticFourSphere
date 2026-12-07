import MonopoleEquations.ConnectionsAndCurvature.CutoffMomentDensityTerms
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isContinuous_norm_covariantDeriv_sq [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] (M : CompatibleMetric B) {g : X → ℝ}
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) :
    𝒜.IsContinuous (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize g a) x‖ ^ 2) := (isContinuous_norm_covariantDeriv_localize M.frameGeometry hg).2

theorem neg_weightedCutoffGradInnerCurrent_sub_le [Fact SelfDualCurrentIdentities] [Fact AtlasPropertiesHold] (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {Ω : Set X}
    {ζ f : X → ℝ} {u : Configuration 𝒜 r s V} {f₀ f₁ : ℝ} (hP : P.IsQuaternionicUnitary)
    (hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ) (hs : tsupport ζ ⊆ Ω)
    (hbd : ∀ p ∈ Ω, f₀ ≤ f p ∧ f p ≤ f₁)
    (hsol : ∀ a, P.IsConformallyRescaledSolutionOn t (𝒜.localize f a) (M.frame a) (𝒜.chartTargetOver Ω a) (u.potential a) (u.matterField a)) {δ : ℝ} (hδ : 0 < δ)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    -weightedCutoffGradInnerCurrent M ζ f u a x - weightedSymbolErrorDensity M ζ f u a x ≤
      Real.exp (-f₀ / 2) * (2 * δ * cutoffSqTwistedCovDerivNormSq M ζ f u a x + (4 + 64 / δ) * cutoffDerivSqMulMatterNormSq M ζ u a x) := by
  have hW : SelfDualCurrentIdentities := Fact.out
  have hd := covariantDeriv_localize_sq_eq_smul M hζ hx
  simp only [weightedCutoffGradInnerCurrent, weightedSymbolErrorDensity, cutoffSqTwistedCovDerivNormSq, cutoffDerivSqMulMatterNormSq]
  rw [hd]
  have hl : 𝒜.localize (fun p => ζ p ^ 2) a x = 𝒜.localize ζ a x ^ 2 := rfl
  rw [hl]
  have hex : 0 ≤ Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) := (Real.exp_pos _).le
  by_cases hxΩ : (𝒜.chart a).symm x ∈ Ω
  · have hxU : x ∈ 𝒜.chartTargetOver Ω a := ⟨hx, hxΩ⟩
    have hF := hbd _ hxΩ
    have hk : Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) ≤ Real.exp (-f₀ / 2) := by
      apply Real.exp_le_exp.2
      have : 𝒜.localize f a x = f ((𝒜.chart a).symm x) := rfl
      rw [this]; linarith [hF.1]
    have hJ := norm_selfDualCurrent_add_le hW hP (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)
    have hin : -⟪(2 * 𝒜.localize ζ a x) • covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x,
        P.selfDualCurrent 1 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫ ≤
        4 * |𝒜.localize ζ a x| * ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ *
          ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ * ‖u.matterField a x‖ := by
      have h1 := abs_real_inner_le_norm ((2 * 𝒜.localize ζ a x) • covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x)
        (P.selfDualCurrent 1 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two] at h1
      have h2 := neg_le_abs (⟪(2 * 𝒜.localize ζ a x) • covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x,
        P.selfDualCurrent 1 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫)
      have h3 := mul_le_mul_of_nonneg_left hJ (by positivity :
        0 ≤ 2 * |𝒜.localize ζ a x| * ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖)
      nlinarith
    have hR := mul_le_mul_of_nonneg_left hin hex
    have hsy := norm_principalSymbol_covariantDeriv_le hW hP (M.frame a) (u.potential a) (u.matterField a) x (𝒜.localize f a) ((hsol a).chiralOperator_eq x hxU)
    have hsy2 : ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 ≤
        4 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2 * ‖u.matterField a x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hsy 2
      calc _ ≤ (2 * ‖(M.frame a).connectionFormJKPart x‖ * ‖u.matterField a x‖) ^ 2 := this
        _ = _ := by ring
    have he := abs_currentDivergenceError_add_le hW hP ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)
    have he' := neg_abs_le (P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
      P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
    have hX := mul_le_mul_of_nonneg_left
      (show ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 -
        (P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
          P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)) ≤
        4 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2 * ‖u.matterField a x‖ ^ 2 +
          16 * ‖(M.frame a).connectionFormJKPart x‖ * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ * ‖u.matterField a x‖ by linarith)
      (mul_nonneg (sq_nonneg (𝒜.localize ζ a x)) hex)
    refine neg_sub_le_of_forall_pos_pointwise_bound hδ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hex hk ?_ ?_
    · linarith
    · linarith
  · have hz0 : 𝒜.localize ζ a x = 0 := localize_eq_zero_of_not_mem_tsupport fun h => hxΩ (hs h)
    have hL : -(Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) *
        ⟪(2 * 𝒜.localize ζ a x) • covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x,
          P.selfDualCurrent 1 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫) -
        𝒜.localize ζ a x ^ 2 * Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) *
          (-‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 +
            P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
            P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)) = 0 := by
      rw [hz0]; simp
    rw [hL]
    positivity

end CutoffEnergyDensityEstimate
end MonopoleEquations
