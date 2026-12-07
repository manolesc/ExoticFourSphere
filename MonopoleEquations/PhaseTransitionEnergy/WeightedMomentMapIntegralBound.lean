import MonopoleEquations.PhaseTransitionEnergy.WeightedMomentMapBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WeightedMomentMapBounds
open FactorNormQuarticBound

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
theorem isContinuous_finset_sum {ι : Type} (s : Finset ι) {f : ι → 𝒜.LocalFamily ℝ} (h : ∀ i, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous (fun a x => ∑ i ∈ s, f i a x) :=
  ⟨fun a b x hx => Finset.sum_congr rfl fun i _ => (h i).1 a b x hx,
    fun a => continuousOn_finsetSum _ fun i _ => (h i).2 a⟩
end

theorem sum_topologicalCharge_div_le [Fact IntegratedEnergyIdentities] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold]
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (M : CompatibleMetric B) {ζ f : X → ℝ} {β S : ℝ} {u : Configuration 𝒜 2 2 RepresentationSpace} (hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hζ : Continuous ζ)
    (hζ01 : ∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1) (hβ : (M.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal ≤ β)
    (hsol : M.IsConformallyRescaledSolution firstRepCouplings f u) (hS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ≤ S) :
    ∑ φ, 8 * Real.pi ^ 2 * M.topologicalCharge φ u.potential / firstRepCouplings φ ≤
      M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x)) + momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S * β := by
  have hA := (‹Fact AtlasPropertiesHold›).out 𝒜
  have hM := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  have hMA := (‹Fact HasSmoothOperations›).out M firstRepCouplings hP
  have hE := (‹Fact IntegratedEnergyIdentities›).out M firstRepCouplings hP
  have hpot : M.IsConnection u.potential := hsol.1.isConnection
  set F : GaugeFactor 2 2 → 𝒜.LocalFamily ℝ := fun φ a x => factorNormSq φ (selfDualFieldStrength (M.frame a) (u.potential a) x) with hF
  have cF : ∀ φ, 𝒜.IsContinuous (F φ) := fun φ => hMA.isContinuous_factorNormSq_of_selfDual (hMA.isSmoothSection_selfDualFieldStrength hpot) φ
  have cMu : 𝒜.IsContinuous fun a x => bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x) := hMA.smooth_weightedMomentMapNormSq hsol.1.isSmoothSection
  have cζ : 𝒜.IsContinuous (𝒜.localize ζ) := hA.continuous_localize hζ
  set K := momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S with hK
  have hS0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ S := fun a x hx => le_trans (norm_nonneg _) (hS a x hx)
  have hK0 : 0 ≤ K := momentMapSqBoundConstant_nonneg _ (by norm_num) _
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (∑ φ, (1 / firstRepCouplings φ) * F φ a x) ≤
      𝒜.localize ζ a x ^ 2 * bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x) + K * (1 - 𝒜.localize ζ a x ^ 2) := by
    intro a x hx
    have e1 : (∑ φ, (1 / firstRepCouplings φ) * F φ a x) = bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x) := by
      rw [weightedMomentMapNormSq_eq_sum_factorNormSq_div bifundamentalDoubletFirstRep (fun φ => (firstRepCouplings_pos φ).ne') (u.matterField a x)]
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [hF]
      rw [(hsol.2 a).fieldStrength_eq x hx, one_div_mul_eq_div]
    rw [e1]
    have h2 := weightedMomentMapNormSq_le_momentMapSqBoundConstant bifundamentalDoubletFirstRep (fun φ => (firstRepCouplings_pos φ).le) firstRepCouplings_le_three (u.matterField a x) (hS a x hx)
    have hz := hζ01 ((𝒜.chart a).symm x)
    have hz0 : 0 ≤ 𝒜.localize ζ a x ^ 2 := sq_nonneg _
    have hz1 : 𝒜.localize ζ a x ^ 2 ≤ 1 := by
      show ζ ((𝒜.chart a).symm x) ^ 2 ≤ 1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hz1)]
  have cL : 𝒜.IsContinuous fun a x => ∑ φ, (1 / firstRepCouplings φ) * F φ a x :=
    isContinuous_finset_sum _ fun φ => isContinuous_mul (isContinuous_const _) (cF φ)
  have cA : 𝒜.IsContinuous fun a x => 𝒜.localize ζ a x ^ 2 * bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x) := isContinuous_mul (isContinuous_pow cζ 2) cMu
  have cB : 𝒜.IsContinuous fun a x => K * (1 - 𝒜.localize ζ a x ^ 2) :=
    isContinuous_mul (isContinuous_const K) (isContinuous_sub (isContinuous_const 1) (isContinuous_pow cζ 2))
  have hmono := hM.integral_mono cL (isContinuous_add cA cB) hpt
  rw [hM.integral_add cA cB, hM.integral_const_mul K] at hmono
  have esum : M.frameGeometry.integral (fun a x => ∑ φ, (1 / firstRepCouplings φ) * F φ a x) =
      ∑ φ, (1 / firstRepCouplings φ) * M.frameGeometry.integral (F φ) := by
    rw [hM.integral_finset_sum Finset.univ fun φ _ => isContinuous_mul (isContinuous_const _) (cF φ)]
    exact Finset.sum_congr rfl fun φ _ => hM.integral_const_mul _ _
  rw [esum] at hmono
  have hlev : ∑ φ, 8 * Real.pi ^ 2 * M.topologicalCharge φ u.potential / firstRepCouplings φ ≤ ∑ φ, (1 / firstRepCouplings φ) * M.frameGeometry.integral (F φ) := by
    refine Finset.sum_le_sum fun φ _ => ?_
    have h1 := hE.2.1 u.potential hpot φ
    have hMnn : 0 ≤ M.frameGeometry.integral fun a x => factorNormSq φ (antiSelfDualFieldStrength (M.frame a) (u.potential a) x) :=
      hM.integral_nonneg fun a x _ => factorNormSq_nonneg _ _
    have ht := firstRepCouplings_pos φ
    rw [h1, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simp only [hF]; linarith) (by positivity)
  have cont1 : Continuous fun p => 1 - ζ p ^ 2 := by fun_prop
  have e3 : M.frameGeometry.integral (fun a x => 1 - 𝒜.localize ζ a x ^ 2) = ∫ p, (1 - ζ p ^ 2) ∂M.frameGeometry.frameVolumeMeasure := by
    show ∫ p, 𝒜.globalize (𝒜.localize fun p => 1 - ζ p ^ 2) p ∂M.frameGeometry.frameVolumeMeasure = _
    rw [hA.globalize_localize]
  have hint : Integrable (fun p => 1 - ζ p ^ 2) M.frameGeometry.frameVolumeMeasure := by
    have := hM.integrable_globalize (hA.continuous_localize cont1)
    rwa [hA.globalize_localize] at this
  have hmeas : MeasurableSet {p | ζ p ≠ 1} := (isOpen_ne_fun hζ continuous_const).measurableSet
  have e4 : ∫ p, (1 - ζ p ^ 2) ∂M.frameGeometry.frameVolumeMeasure ≤ β := by
    have := hM.isFiniteMeasure_volume
    calc ∫ p, (1 - ζ p ^ 2) ∂M.frameGeometry.frameVolumeMeasure ≤ ∫ p, {p | ζ p ≠ 1}.indicator 1 p ∂M.frameGeometry.frameVolumeMeasure := by
          refine integral_mono hint ((integrable_const (1 : ℝ)).indicator hmeas) ?_
          intro p
          by_cases h : ζ p = 1
          · have hn : p ∉ {p | ζ p ≠ 1} := by simp [h]
            rw [Set.indicator_of_notMem hn]; simp [h]
          · have hm : p ∈ {p | ζ p ≠ 1} := h
            rw [Set.indicator_of_mem hm]
            show 1 - ζ p ^ 2 ≤ (1 : X → ℝ) p
            simp only [Pi.one_apply]; nlinarith [sq_nonneg (ζ p)]
      _ = (M.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal := by rw [integral_indicator_one hmeas, measureReal_def]
      _ ≤ β := hβ
  have e5 : K * M.frameGeometry.integral (fun a x => 1 - 𝒜.localize ζ a x ^ 2) ≤ K * β := by
    rw [e3]; exact mul_le_mul_of_nonneg_left e4 hK0
  linarith

theorem integral_covariantDeriv_cutoff_mul_norm_sq_le [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {C β ε ℓ S : ℝ} {u : Configuration 𝒜 r s V}
    (hK : M.NearlyComplexCutoffData Ω ζ f C β ε ℓ) (hS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ≤ S) :
    M.frameGeometry.integral (fun a x => (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 +
      𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2) ≤ C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C := by
  have hA := (‹Fact AtlasPropertiesHold›).out 𝒜
  have hM := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  have := hM.isFiniteMeasure_volume
  have hmeas : MeasurableSet {p | ζ p ≠ 1} :=
    (isOpen_ne_fun hK.contMDiff_cutoff.continuous continuous_const).measurableSet
  set h : X → ℝ := fun p => C ^ 2 * S ^ 2 * {p | ζ p ≠ 1}.indicator 1 p + ε * S ^ 2 with hh
  have hε := hK.tolerance_mem_Icc
  have hpt : ∀ p, 0 ≤ 𝒜.globalize (fun a x => (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 +
      𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2) p ∧
      𝒜.globalize (fun a x => (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 +
      𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2) p ≤ h p := by
    intro p
    set a := 𝒜.chartIndex p
    set x := 𝒜.chart a p
    have hx : x ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source (hA.mem_chart_chartIndex_source p)
    have hsy : (𝒜.chart a).symm x = p := (𝒜.chart a).left_inv (hA.mem_chart_chartIndex_source p)
    show 0 ≤ (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 +
      𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2 ∧
      (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 +
      𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2 ≤ h p
    have hlz : 𝒜.localize ζ a x = ζ p := by
      show ζ ((𝒜.chart a).symm x) = ζ p
      rw [hsy]
    have hn : ‖u.matterField a x‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS a x hx) 2
    have hn0 : 0 ≤ ‖u.matterField a x‖ ^ 2 := sq_nonneg _
    have hz := hK.cutoff_mem_Icc p
    have h1 : ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 ≤ C ^ 2 * {p | ζ p ≠ 1}.indicator 1 p := by
      by_cases hp1 : ζ p = 1
      · have hmax : ∀ y, 𝒜.localize ζ a y ≤ 𝒜.localize ζ a x := by
          intro y
          rw [hlz, hp1]
          exact (hK.cutoff_mem_Icc _).2
        rw [covariantDeriv_eq_zero_of_le_apply _ _ _ hmax]
        have hn : p ∉ {p | ζ p ≠ 1} := by simp [hp1]
        rw [Set.indicator_of_notMem hn]; simp
      · have hm : p ∈ {p | ζ p ≠ 1} := hp1
        rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (hK.norm_covariantDeriv_cutoff_le a x hx) 2
    have h2 : 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2 ≤ ε := by
      by_cases hp : p ∈ tsupport ζ
      · have hxo : x ∈ 𝒜.chartTargetOver (tsupport ζ) a := ⟨hx, by simp only [Set.mem_preimage, hsy]; exact hp⟩
        have hk := (hK.connectionForm_and_twistCurvature_le a x hxo).1
        have hk2 : ‖(M.frame a).connectionFormJKPart x‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
        rw [hlz]
        have hz2 : ζ p ^ 2 ≤ 1 := by nlinarith
        have : ε ^ 2 ≤ ε := by nlinarith
        nlinarith [sq_nonneg (ζ p), sq_nonneg ‖(M.frame a).connectionFormJKPart x‖]
      · rw [hlz, image_eq_zero_of_notMem_tsupport hp]; simp; exact hε.1
    have hi0 : 0 ≤ {p | ζ p ≠ 1}.indicator (1 : X → ℝ) p :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) p
    constructor
    · positivity
    · show _ ≤ C ^ 2 * S ^ 2 * {p | ζ p ≠ 1}.indicator 1 p + ε * S ^ 2
      have hsum : ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2 ≤
          C ^ 2 * {p | ζ p ≠ 1}.indicator 1 p + ε := by linarith
      have hs0 : 0 ≤ ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2 := by
        positivity
      calc _ ≤ (C ^ 2 * {p | ζ p ≠ 1}.indicator 1 p + ε) * S ^ 2 :=
            mul_le_mul hsum hn hn0 (by nlinarith [mul_nonneg (sq_nonneg C) hi0, hε.1])
        _ = _ := by ring
  have hi : Integrable ({p | ζ p ≠ 1}.indicator (1 : X → ℝ)) M.frameGeometry.frameVolumeMeasure :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have hhint : Integrable h M.frameGeometry.frameVolumeMeasure := (hi.const_mul _).add (integrable_const _)
  unfold OrthonormalFrameMetric.integral
  calc _ ≤ ∫ p, h p ∂M.frameGeometry.frameVolumeMeasure :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => (hpt p).1) hhint
          (Filter.Eventually.of_forall fun p => (hpt p).2)
    _ = C ^ 2 * S ^ 2 * (M.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal + ε * S ^ 2 * (M.frameGeometry.frameVolumeMeasure univ).toReal := by
        show ∫ p, (C ^ 2 * S ^ 2 * {p | ζ p ≠ 1}.indicator 1 p + ε * S ^ 2) ∂M.frameGeometry.frameVolumeMeasure = _
        rw [integral_add (hi.const_mul _) (integrable_const _),
          integral_const_mul, integral_indicator_one hmeas, integral_const, measureReal_def,
          measureReal_def, smul_eq_mul]
        ring
    _ ≤ _ := by
        have h1 := hK.volume_cutoff_ne_one_le
        have h2 := hK.volume_univ_le
        have hc : 0 ≤ C ^ 2 * S ^ 2 := by positivity
        have hd : 0 ≤ ε * S ^ 2 := mul_nonneg hε.1 (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hd]

end WeightedMomentMapBounds
end MonopoleEquations
