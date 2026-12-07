import MonopoleEquations.ConnectionsAndCurvature.CutoffMomentDensityIntegralBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

section
variable (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (ζ f : X → ℝ) (u : Configuration 𝒜 r s V)
def cutoffSqEnergyDensity : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize ζ a x ^ 2 * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 / 2 -
  M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2 + P.weightedMomentMapNormSq t (u.matterField a x))
def gradCutoffSqInnerCurrentZero : 𝒜.LocalFamily ℝ := fun a x => ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => ζ p ^ 2) a) x,
  P.selfDualCurrent 0 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫
def cutoffSqCurrentDivergenceErrorZero : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize (fun p => ζ p ^ 2) a x *
  P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)
def cutoffSqCurrentZeroDivergence : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize (fun p => ζ p ^ 2) a x * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 -
  M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2 +
  ∑ m, ⟪selfDualFieldStrength (M.frame a) (u.potential a) x m, P.momentMap (u.matterField a x) m⟫ - M.antiholomorphicMomentDensity (1 / 4) f u a x +
  P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
end

theorem neg_gradCutoffSqInnerCurrentZero_sub_le [Fact SelfDualCurrentIdentities] [Fact AtlasPropertiesHold] (M : CompatibleMetric B) {ζ f : X → ℝ} {u : Configuration 𝒜 r s V}
    (hP : P.IsQuaternionicUnitary) (hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    -gradCutoffSqInnerCurrentZero M ζ f u a x - cutoffSqCurrentDivergenceErrorZero M ζ f u a x - 1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x ≤
      -(1 / 4) * cutoffSqTwistedCovDerivNormSq M ζ f u a x + 128 * cutoffDerivSqMulMatterNormSq M ζ u a x := by
  have hW : SelfDualCurrentIdentities := Fact.out
  have hd := covariantDeriv_localize_sq_eq_smul M hζ hx
  have hl : 𝒜.localize (fun p => ζ p ^ 2) a x = 𝒜.localize ζ a x ^ 2 := rfl
  simp only [gradCutoffSqInnerCurrentZero, cutoffSqCurrentDivergenceErrorZero, cutoffSqTwistedCovDerivNormSq, cutoffDerivSqMulMatterNormSq]
  rw [hd, hl]
  have al := hW.algebraic_identities (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) hP
  refine neg_sub_sub_le_neg_quarter_add (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_ ?_
  · have h1 := abs_real_inner_le_norm ((2 * 𝒜.localize ζ a x) • covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x)
      (P.selfDualCurrent 0 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two] at h1
    have h3 := mul_le_mul_of_nonneg_left (al.2.2.1 0) (by positivity :
      0 ≤ 2 * |𝒜.localize ζ a x| * ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖)
    nlinarith
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h2 := mul_le_mul_of_nonneg_left (al.2.2.2.2.1 0 ((M.frame a).connectionFormJKPart x))
      (sq_nonneg (𝒜.localize ζ a x))
    nlinarith

variable [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact CutoffIntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
  [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]

theorem integral_cutoffSqEnergyDensity_le (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {Ω : Set X} {ζ f : X → ℝ} {u : Configuration 𝒜 r s V}
    (hP : P.IsQuaternionicUnitary) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
    (hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ) (hs : tsupport ζ ⊆ Ω) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hu : M.IsSmoothConfiguration u)
    (hsol : ∀ a, P.IsConformallyRescaledSolutionOn t (𝒜.localize f a) (M.frame a) (𝒜.chartTargetOver Ω a) (u.potential a) (u.matterField a)) :
    M.frameGeometry.integral (cutoffSqEnergyDensity M t ζ f u) ≤ -(1 / 4) * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) +
      128 * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u) + M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hM : M.frameGeometry.IntegralProperties := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  obtain ⟨⟨cB2, -, cW, -, cphi, -⟩, I1, -⟩ := (‹Fact CutoffIntegrationByPartsIdentities›).out M (η := fun p => ζ p ^ 2)
    (f := f) (u := u) (1 / 4 : ℝ) hP hΩ hN (hζ.pow 2) (tsupport_sq_subset.trans hs) hf hu
  have cIW : 𝒜.IsContinuous (cutoffSqMomentDensity M ζ f u) := cW
  have cIB : 𝒜.IsContinuous (cutoffSqTwistedCovDerivNormSq M ζ f u) := cB2
  have cQ : 𝒜.IsContinuous (cutoffDerivSqMulMatterNormSq M ζ u) := isContinuous_cutoffDerivSqMulMatterNormSq M hP hΩ hN hζ hs hf hu
  have cE : 𝒜.IsContinuous (cutoffSqCurrentDivergenceErrorZero M ζ f u) := isContinuous_cutoffSqCurrentDivergenceErrorZero M hP hΩ hN hζ hs hf hu
  have cR : 𝒜.IsContinuous (gradCutoffSqInnerCurrentZero M ζ f u) := isContinuous_gradCutoffSqInnerCurrentZero M hP hΩ hN hζ hs hf hu
  have I1' : M.frameGeometry.integral (cutoffSqCurrentZeroDivergence M ζ f u) = -M.frameGeometry.integral (gradCutoffSqInnerCurrentZero M ζ f u) := I1
  have hl : ∀ a x, 𝒜.localize (fun p => ζ p ^ 2) a x = 𝒜.localize ζ a x ^ 2 := fun _ _ => rfl
  have cη : 𝒜.IsContinuous (fun a x => 𝒜.localize (fun p => ζ p ^ 2) a x) :=
    A.continuous_localize (hζ.pow 2).continuous
  have cT : 𝒜.IsContinuous (cutoffSqEnergyDensity M t ζ f u) :=
    isContinuous_congr (isContinuous_add (isContinuous_sub (isContinuous_const_mul (1 / 2) cIB) (isContinuous_mul cphi (isContinuous_norm_matterField M hP hu).2))
      (isContinuous_mul cη (isContinuous_weightedMomentMapNormSq M t hP hu))) fun a x => by simp only [cutoffSqEnergyDensity, cutoffSqTwistedCovDerivNormSq, hl]; ring
  have cZ : 𝒜.IsContinuous (fun a x => 1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x - cutoffSqMomentDensity M ζ f u a x + cutoffSqCurrentDivergenceErrorZero M ζ f u a x) :=
    isContinuous_add (isContinuous_sub (isContinuous_const_mul _ cIB) cIW) cE
  have hEq : M.frameGeometry.integral (fun a x => cutoffSqEnergyDensity M t ζ f u a x +
      (1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x - cutoffSqMomentDensity M ζ f u a x + cutoffSqCurrentDivergenceErrorZero M ζ f u a x)) = M.frameGeometry.integral (cutoffSqCurrentZeroDivergence M ζ f u) := by
    refine hM.integral_congr fun a x hx => ?_
    simp only [cutoffSqEnergyDensity, cutoffSqTwistedCovDerivNormSq, cutoffSqMomentDensity, cutoffSqCurrentDivergenceErrorZero, cutoffSqCurrentZeroDivergence, hl]
    by_cases hxΩ : (𝒜.chart a).symm x ∈ Ω
    · rw [sum_inner_selfDualFieldStrength_momentMap ((hsol a).fieldStrength_eq x ⟨hx, hxΩ⟩)]; ring
    · have hz0 : 𝒜.localize ζ a x = 0 := localize_eq_zero_of_not_mem_tsupport fun h => hxΩ (hs h)
      rw [hz0]; simp
  rw [hM.integral_add cT cZ, I1'] at hEq
  have hZ : M.frameGeometry.integral (fun a x => 1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x - cutoffSqMomentDensity M ζ f u a x + cutoffSqCurrentDivergenceErrorZero M ζ f u a x) =
      1 / 2 * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) - M.frameGeometry.integral (cutoffSqMomentDensity M ζ f u) + M.frameGeometry.integral (cutoffSqCurrentDivergenceErrorZero M ζ f u) := by
    rw [hM.integral_add (isContinuous_sub (isContinuous_const_mul _ cIB) cIW) cE, hM.integral_sub (isContinuous_const_mul _ cIB) cIW,
      hM.integral_const_mul]
  have cN : 𝒜.IsContinuous (fun a x => -gradCutoffSqInnerCurrentZero M ζ f u a x - cutoffSqCurrentDivergenceErrorZero M ζ f u a x - 1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x) :=
    isContinuous_congr (isContinuous_sub (isContinuous_sub (isContinuous_const_mul (-1) cR) cE) (isContinuous_const_mul (1 / 2) cIB))
      fun a x => by ring
  have cRHS : 𝒜.IsContinuous (fun a x => -(1 / 4) * cutoffSqTwistedCovDerivNormSq M ζ f u a x + 128 * cutoffDerivSqMulMatterNormSq M ζ u a x) :=
    isContinuous_add (isContinuous_const_mul _ cIB) (isContinuous_const_mul _ cQ)
  have sc := hM.integral_mono cN cRHS fun a x hx => neg_gradCutoffSqInnerCurrentZero_sub_le M hP hζ a x hx
  have l1 : M.frameGeometry.integral (fun a x => -gradCutoffSqInnerCurrentZero M ζ f u a x - cutoffSqCurrentDivergenceErrorZero M ζ f u a x - 1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x) =
      -M.frameGeometry.integral (gradCutoffSqInnerCurrentZero M ζ f u) - M.frameGeometry.integral (cutoffSqCurrentDivergenceErrorZero M ζ f u) - 1 / 2 * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) := by
    rw [show (fun a x => -gradCutoffSqInnerCurrentZero M ζ f u a x - cutoffSqCurrentDivergenceErrorZero M ζ f u a x - 1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x) =
      fun a x => -1 * gradCutoffSqInnerCurrentZero M ζ f u a x - cutoffSqCurrentDivergenceErrorZero M ζ f u a x - 1 / 2 * cutoffSqTwistedCovDerivNormSq M ζ f u a x from by
        funext a x; ring,
      hM.integral_sub (isContinuous_sub (isContinuous_const_mul (-1) cR) cE) (isContinuous_const_mul (1 / 2) cIB),
      hM.integral_sub (isContinuous_const_mul (-1) cR) cE, hM.integral_const_mul, hM.integral_const_mul]
    ring
  have l2 : M.frameGeometry.integral (fun a x => -(1 / 4) * cutoffSqTwistedCovDerivNormSq M ζ f u a x + 128 * cutoffDerivSqMulMatterNormSq M ζ u a x) =
      -(1 / 4) * M.frameGeometry.integral (cutoffSqTwistedCovDerivNormSq M ζ f u) + 128 * M.frameGeometry.integral (cutoffDerivSqMulMatterNormSq M ζ u) := by
    rw [hM.integral_add (isContinuous_const_mul _ cIB) (isContinuous_const_mul _ cQ), hM.integral_const_mul, hM.integral_const_mul]
  rw [l1, l2] at sc
  linarith

end CutoffEnergyDensityEstimate
end MonopoleEquations
