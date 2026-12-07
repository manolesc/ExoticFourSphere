import MonopoleEquations.ConnectionsAndCurvature.WeightedCutoffCurrentBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isContinuous_exp_mul_localize [Fact AtlasPropertiesHold] {f : X → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) :
    𝒜.IsContinuous (fun a x => Real.exp (c * 𝒜.localize f a x)) :=
  (atlas_isAdmissible (𝒜 := 𝒜)).continuous_localize (f := fun p => Real.exp (c * f p))
    ((continuous_const.mul hf.continuous).rexp)

variable [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact CutoffIntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
  [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]

theorem isContinuous_cutoffDerivSqMulMatterNormSq (M : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {u : Configuration 𝒜 r s V} (hP : P.IsQuaternionicUnitary)
    (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω) (hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ) (hs : tsupport ζ ⊆ Ω)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hu : M.IsSmoothConfiguration u) : 𝒜.IsContinuous (cutoffDerivSqMulMatterNormSq M ζ u) := by
  obtain ⟨⟨-, -, -, -, -, ck1⟩, -, -⟩ :=
    (‹Fact CutoffIntegrationByPartsIdentities›).out M (η := ζ) (f := f) (u := u) (1 / 4 : ℝ) hP hΩ hN hζ hs hf hu
  exact isContinuous_congr (isContinuous_mul (isContinuous_add (isContinuous_norm_covariantDeriv_sq M hζ) (isContinuous_mul ck1 ck1)) (isContinuous_norm_matterField M hP hu).2)
    fun a x => by simp only [cutoffDerivSqMulMatterNormSq]; ring

theorem integral_cutoffSqMomentDensity_le (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {Ω : Set X} {ζ f : X → ℝ} {u : Configuration 𝒜 r s V}
    {f₀ f₁ : ℝ} (hP : P.IsQuaternionicUnitary) (ht : ∀ φ, 0 ≤ t φ) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
    (hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ) (hs : tsupport ζ ⊆ Ω) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hbd : ∀ p ∈ Ω, f₀ ≤ f p ∧ f p ≤ f₁) (hu : M.IsSmoothConfiguration u)
    (hsol : ∀ a, P.IsConformallyRescaledSolutionOn t (𝒜.localize f a) (M.frame a) (𝒜.chartTargetOver Ω a) (u.potential a) (u.matterField a)) {δ : ℝ} (hδ : 0 < δ) :
    M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u) ≤ Real.exp (f₁ / 2) * Real.exp (-f₀ / 2) *
      (2 * δ * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) + (4 + 64 / δ) * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u)) := by
  have hM : M.frameGeometry.IntegralProperties := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  obtain ⟨⟨cB2, -, cW, -, -, -⟩, -, I2⟩ := (‹Fact CutoffIntegrationByPartsIdentities›).out M (η := fun p => ζ p ^ 2)
    (f := f) (u := u) (1 / 4 : ℝ) hP hΩ hN (hζ.pow 2) (tsupport_sq_subset.trans hs) hf hu
  have cexp := isContinuous_exp_mul_localize (𝒜 := 𝒜) hf (-2 * (1 / 4))
  have cIW : 𝒜.IsContinuous (cutoffSqMomentDensity M ζ f u) := cW
  have cIB : 𝒜.IsContinuous (cutoffSqTwistedCovDerivNormSq M ζ f u) := cB2
  have cQ : 𝒜.IsContinuous (cutoffDerivSqMulMatterNormSq M ζ u) := isContinuous_cutoffDerivSqMulMatterNormSq M hP hΩ hN hζ hs hf hu
  have cY : 𝒜.IsContinuous (weightedCutoffSqMomentDensity M ζ f u) :=
    isContinuous_congr (isContinuous_mul cIW cexp) fun a x => by simp only [cutoffSqMomentDensity, weightedCutoffSqMomentDensity]; ring
  have cX : 𝒜.IsContinuous (weightedSymbolErrorDensity M ζ f u) := isContinuous_weightedSymbolErrorDensity M hP hΩ hN hζ hs hf hu
  have cR : 𝒜.IsContinuous (weightedCutoffGradInnerCurrent M ζ f u) := isContinuous_weightedCutoffGradInnerCurrent M hP hΩ hN hζ hs hf hu
  have I2' : M.frameGeometry.integral (weightedMomentSymbolErrorDensity M ζ f u) = -M.frameGeometry.integral (weightedCutoffGradInnerCurrent M ζ f u) := I2
  have hl : ∀ a x, 𝒜.localize (fun p => ζ p ^ 2) a x = 𝒜.localize ζ a x ^ 2 := fun _ _ => rfl
  have sa : M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u) ≤ Real.exp (f₁ / 2) * M.frameGeometry.integral (weightedCutoffSqMomentDensity M ζ f u) := by
    rw [← hM.integral_const_mul]
    refine hM.integral_mono cIW (isContinuous_const_mul _ cY) fun a x hx => ?_
    simp only [cutoffSqMomentDensity, weightedCutoffSqMomentDensity]
    by_cases hxΩ : (𝒜.chart a).symm x ∈ Ω
    · have h1 := antiholomorphicPartNormSq_nonneg_and_le_momentDensity M ht hsol a x ⟨hx, hxΩ⟩
      have hF := hbd _ hxΩ
      have hK : 1 ≤ Real.exp (f₁ / 2) * Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) := by
        rw [← Real.exp_add]; apply Real.one_le_exp
        have : 𝒜.localize f a x = f ((𝒜.chart a).symm x) := rfl
        rw [this]; linarith [hF.2]
      have hW0 : 0 ≤ 𝒜.localize ζ a x ^ 2 * M.antiholomorphicMomentDensity (1 / 4) f u a x :=
        mul_nonneg (sq_nonneg _) (h1.1.trans h1.2)
      nlinarith
    · have hz0 : 𝒜.localize ζ a x = 0 := localize_eq_zero_of_not_mem_tsupport fun h => hxΩ (hs h)
      rw [hz0]; simp
  have sb : M.frameGeometry.integral (weightedCutoffSqMomentDensity M ζ f u) + M.frameGeometry.integral (weightedSymbolErrorDensity M ζ f u) = -M.frameGeometry.integral (weightedCutoffGradInnerCurrent M ζ f u) := by
    rw [← hM.integral_add cY cX, ← I2']
    congr 1; funext a x; simp only [weightedCutoffSqMomentDensity, weightedSymbolErrorDensity, weightedMomentSymbolErrorDensity, hl]; ring
  have cN : 𝒜.IsContinuous (fun a x => -weightedCutoffGradInnerCurrent M ζ f u a x - weightedSymbolErrorDensity M ζ f u a x) :=
    isContinuous_congr (isContinuous_sub (isContinuous_const_mul (-1) cR) cX) fun a x => by ring
  have cRHS : 𝒜.IsContinuous (fun a x => Real.exp (-f₀ / 2) *
      (2 * δ * cutoffSqTwistedCovDerivNormSq M ζ f u a x + (4 + 64 / δ) * cutoffDerivSqMulMatterNormSq M ζ u a x)) :=
    isContinuous_const_mul _ (isContinuous_add (isContinuous_const_mul _ cIB) (isContinuous_const_mul _ cQ))
  have sc := hM.integral_mono cN cRHS fun a x hx => neg_weightedCutoffGradInnerCurrent_sub_le M hP hζ hs hbd hsol hδ a x hx
  have l1 : M.frameGeometry.integral (fun a x => -weightedCutoffGradInnerCurrent M ζ f u a x - weightedSymbolErrorDensity M ζ f u a x) =
      -M.frameGeometry.integral (weightedCutoffGradInnerCurrent M ζ f u) - M.frameGeometry.integral (weightedSymbolErrorDensity M ζ f u) := by
    have h := hM.integral_sub (isContinuous_const_mul (-1) cR) cX
    rw [hM.integral_const_mul] at h
    rw [show (fun a x => -weightedCutoffGradInnerCurrent M ζ f u a x - weightedSymbolErrorDensity M ζ f u a x) =
      fun a x => -1 * weightedCutoffGradInnerCurrent M ζ f u a x - weightedSymbolErrorDensity M ζ f u a x from by funext a x; ring, h]
    ring
  have l2 : M.frameGeometry.integral (fun a x => Real.exp (-f₀ / 2) *
      (2 * δ * cutoffSqTwistedCovDerivNormSq M ζ f u a x + (4 + 64 / δ) * cutoffDerivSqMulMatterNormSq M ζ u a x)) =
      Real.exp (-f₀ / 2) * (2 * δ * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) + (4 + 64 / δ) * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u)) := by
    rw [hM.integral_const_mul, hM.integral_add (isContinuous_const_mul _ cIB) (isContinuous_const_mul _ cQ), hM.integral_const_mul,
      hM.integral_const_mul]
  rw [l1, l2] at sc
  have hK0 : 0 ≤ Real.exp (f₁ / 2) := (Real.exp_pos _).le
  have sY : M.frameGeometry.integral (weightedCutoffSqMomentDensity M ζ f u) = -M.frameGeometry.integral (weightedCutoffGradInnerCurrent M ζ f u) - M.frameGeometry.integral (weightedSymbolErrorDensity M ζ f u) := by
    linarith
  calc M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u) ≤ Real.exp (f₁ / 2) * M.frameGeometry.integral (weightedCutoffSqMomentDensity M ζ f u) := sa
    _ = Real.exp (f₁ / 2) * (-M.frameGeometry.integral (weightedCutoffGradInnerCurrent M ζ f u) - M.frameGeometry.integral (weightedSymbolErrorDensity M ζ f u)) := by rw [sY]
    _ ≤ Real.exp (f₁ / 2) * (Real.exp (-f₀ / 2) * (2 * δ * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) +
        (4 + 64 / δ) * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u))) := mul_le_mul_of_nonneg_left sc hK0
    _ = _ := by ring

end CutoffEnergyDensityEstimate
end MonopoleEquations
