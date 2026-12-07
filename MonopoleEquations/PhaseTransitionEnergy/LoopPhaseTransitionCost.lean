import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionEnergyGap
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PhaseTransitionEnergyGap

theorem exists_sign_lintegral_abs_sub_le_of_fderiv_add_le {K₀ K W' : Set RealFourSpace} {C₀ : ℝ} (hK₀ : IsCompact K₀) (hK : IsCompact K) (hsub : K₀ ⊆ K)
    (hC₀ : 0 < C₀) (hOP : SignApproximationOn K₀ K C₀) {u w : RealFourSpace → ℝ} (hW : IsOpen W') (hKW : K ⊆ W')
    (hu : ContDiffOn ℝ 1 u W') (hb : ∀ y ∈ K, |u y| ≤ 1) (hw : ContinuousOn w K)
    (hle : ∀ z ∈ K, ‖fderiv ℝ u z‖ + (1 - u z ^ 2) ≤ w z) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∫⁻ x in K₀, ENNReal.ofReal |u x - s| ≤
      ENNReal.ofReal C₀ * ∫⁻ x in K, ENNReal.ofReal (w x) := by
  obtain ⟨s, hs, hI⟩ := hOP W' u hW hKW hu hb
  refine ⟨s, hs, ?_⟩
  have hnn : ∀ z ∈ K, 0 ≤ ‖fderiv ℝ u z‖ + (1 - u z ^ 2) := fun z hz => by
    have h1 := abs_le.mp (hb z hz)
    have : u z ^ 2 ≤ 1 := by nlinarith
    exact add_nonneg (norm_nonneg _) (by linarith)
  have hw0 : ∀ z ∈ K, 0 ≤ w z := fun z hz => (hnn z hz).trans (hle z hz)
  have hwi : IntegrableOn w K := hw.integrableOn_compact hK
  have hmono : ∫ z in K, (‖fderiv ℝ u z‖ + (1 - u z ^ 2)) ≤ ∫ z in K, w z := by
    refine integral_mono_of_nonneg ?_ hwi ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using hnn z hz
    · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using hle z hz
  have hcu : ContinuousOn (fun x => |u x - s|) K₀ :=
    ((hu.continuousOn.mono (hsub.trans hKW)).sub continuousOn_const).abs
  have hui : IntegrableOn (fun x => |u x - s|) K₀ := hcu.integrableOn_compact hK₀
  have hw0' : 0 ≤ᵐ[volume.restrict K] w := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using hw0 z hz
  rw [← ofReal_integral_eq_lintegral_ofReal hui (ae_of_all _ fun _ => abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hwi hw0', ← ENNReal.ofReal_mul hC₀.le]
  exact ENNReal.ofReal_le_ofReal (hI.trans (mul_le_mul_of_nonneg_left hmono hC₀.le))

theorem two_le_abs_sub_sign_add_abs_sub_sign_add {a b s : ℝ} (hs : s = 1 ∨ s = -1) : 2 ≤ |a - s| + |b - s| + |-b - a| := by
  have := le_abs_self (a - s); have := neg_le_abs (a - s)
  have := le_abs_self (b - s); have := neg_le_abs (b - s)
  have := le_abs_self (-b - a); have := neg_le_abs (-b - a)
  rcases hs with rfl | rfl <;> linarith

theorem two_le_cutoffPhaseTransitionDensity_bound [Fact SignedPullbackProperties] [Fact OddFunctionDensityContinuous] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] {K₀ K : Set RealFourSpace} {C₀ C : ℝ}
    (hK₀ : IsCompact K₀) (hK : IsCompact K) (hsub : K₀ ⊆ K) (hC₀ : 0 < C₀) (hOP : SignApproximationOn K₀ K C₀)
    (hC : 0 < C) {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) {Ω : Set X} {ζ : X → ℝ} {l : ℝ} (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
    (hζ : Continuous ζ) (hsupp : tsupport ζ ⊆ Ω) (L : M.SignReversingLineFamily Ω ζ K₀ K C l) (U : 𝒜.LocalFamily ℝ)
    (hU : B.IsOddBoundedSmooth Ω U) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal C * (ENNReal.ofReal C₀ * (ENNReal.ofReal (C + 1) *
      (ENNReal.ofReal C * ENNReal.ofReal (M.frameGeometry.integral (M.cutoffPhaseTransitionDensity ζ U))))) * 2 +
      ENNReal.ofReal (C + 1) * (ENNReal.ofReal (C / l) * ENNReal.ofReal (M.frameGeometry.integral (M.cutoffPhaseTransitionDensity ζ U))) := by
  let _ := L.paramMeasurableSpace
  have _ := L.isProbabilityMeasure_paramMeasure
  have hMM := (Fact.out (p := OddFunctionDensityContinuous)) M hΩ hN hζ hsupp hU
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hMe : M.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  set g := 𝒜.globalize (M.cutoffPhaseTransitionDensity ζ U) with hg
  have gc : Continuous g := hA.continuous_globalize hMM.1
  have g0 : ∀ p, 0 ≤ g p := fun p => hMM.2.1 _ _ ((𝒜.chart (𝒜.chartIndex p)).map_source (hA.mem_chart_chartIndex_source p))
  have gi : Integrable g M.frameGeometry.frameVolumeMeasure := hMe.integrable_globalize hMM.1
  have hG : ENNReal.ofReal (M.frameGeometry.integral (M.cutoffPhaseTransitionDensity ζ U)) = ∫⁻ p, ENNReal.ofReal (g p) ∂M.frameGeometry.frameVolumeMeasure :=
    ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ g0)
  rw [hG]
  set G := ∫⁻ p, ENNReal.ofReal (g p) ∂M.frameGeometry.frameVolumeMeasure with hGdef
  have gm : Measurable fun p => ENNReal.ofReal (g p) := gc.measurable.ennreal_ofReal
  obtain ⟨hu0c, hu0b, -, hu0d⟩ := (Fact.out (p := SignedPullbackProperties)) M hΩ hN hC.le L.fit_embedding L.branch_embedding hU
  set u0 := 𝒜.signedPullback L.baseMap L.embeddingSign U with hu0
  have hιc : ContinuousOn L.baseMap K := L.fit_embedding.continuousOn.mono L.fit_embedding.subset
  have hw : ContinuousOn (fun z => (C + 1) * g (L.baseMap z)) K :=
    continuousOn_const.mul (gc.comp_continuousOn hιc)
  obtain ⟨s', hs', hA1⟩ := exists_sign_lintegral_abs_sub_le_of_fderiv_add_le hK₀ hK hsub hC₀ hOP L.fit_embedding.isOpen L.fit_embedding.subset hu0c
    (fun y hy => hu0b y (L.fit_embedding.subset hy)) hw hu0d
  have hKι : ∫⁻ x in K, ENNReal.ofReal ((C + 1) * g (L.baseMap x)) ≤
      ENNReal.ofReal (C + 1) * (ENNReal.ofReal C * G) := by
    simp_rw [ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ C + 1)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact lintegral_comp_le_of_map_le_smul (hιc.aemeasurable hK.measurableSet) L.map_embedding_le_smul_volume gm.aemeasurable
  set F : RealFourSpace → ℝ≥0∞ := K₀.indicator (fun x => ENNReal.ofReal |u0 x - s'|) with hF
  have hFc : ContinuousOn (fun x => ENNReal.ofReal |u0 x - s'|) K₀ :=
    (ENNReal.continuous_ofReal.comp continuous_abs).comp_continuousOn
      ((hu0c.continuousOn.mono (hsub.trans L.fit_embedding.subset)).sub continuousOn_const)
  have hFm : ∀ μ : Measure RealFourSpace, AEMeasurable F μ := fun μ =>
    (aemeasurable_indicator_iff hK₀.measurableSet).mpr (hFc.aemeasurable hK₀.measurableSet)
  have hFint : ∫⁻ x, F x ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (C + 1) * (ENNReal.ofReal C * G)) := by
    rw [hF, lintegral_indicator hK₀.measurableSet]
    exact hA1.trans (by gcongr)
  have hpt : ∀ y, ∀ h1 ∈ Ioo (0 : ℝ) 1, ∀ h2 ∈ Ioo (L.length - 1) L.length,
      2 ≤ F (L.startCoord (h1, y)) + F (L.endCoord (h2, y)) +
        ENNReal.ofReal (C + 1) * ∫⁻ h in Ioo 0 L.length, ENNReal.ofReal (g (L.lines (h, y))) := by
    intro y h1 hh1 h2 hh2
    obtain ⟨k1, e1, t1⟩ := L.startCoord_mem_and_sign_eq h1 hh1 y
    obtain ⟨k2, e2, t2⟩ := L.endCoord_mem_and_sign_neg h2 hh2 y
    obtain ⟨huc, hub, -, hud⟩ := (Fact.out (p := SignedPullbackProperties)) M hΩ hN hC.le (L.fit_lines y) (L.branch_lines y) hU
    set u := 𝒜.signedPullback (fun h => L.lines (h, y)) (fun a h => L.lineSign a (h, y)) U with hu
    have hu1 : u h1 = u0 (L.startCoord (h1, y)) := by
      show L.lineSign (𝒜.chartIndex (L.lines (h1, y))) (h1, y) * 𝒜.globalize U (L.lines (h1, y)) =
        L.embeddingSign (𝒜.chartIndex (L.baseMap (L.startCoord (h1, y)))) (L.startCoord (h1, y)) * 𝒜.globalize U (L.baseMap (L.startCoord (h1, y)))
      rw [t1 _ (hA.mem_chart_chartIndex_source _), e1]
    have hu2 : u h2 = -u0 (L.endCoord (h2, y)) := by
      show L.lineSign (𝒜.chartIndex (L.lines (h2, y))) (h2, y) * 𝒜.globalize U (L.lines (h2, y)) =
        -(L.embeddingSign (𝒜.chartIndex (L.baseMap (L.endCoord (h2, y)))) (L.endCoord (h2, y)) * 𝒜.globalize U (L.baseMap (L.endCoord (h2, y))))
      rw [t2 _ (hA.mem_chart_chartIndex_source _), e2, neg_mul]
    have hH := L.two_le_length
    have hm1 : h1 ∈ Ioo 0 L.length := ⟨hh1.1, by linarith [hh1.2]⟩
    have hm2 : h2 ∈ Ioo 0 L.length := ⟨by linarith [hh2.1], hh2.2⟩
    have h12 : h1 ≤ h2 := by linarith [hh1.2, hh2.1]
    have hd : ∀ h ∈ Ioo 0 L.length, ‖fderiv ℝ u h‖ ≤ (C + 1) * g (L.lines (h, y)) := fun h hh => by
      have h1' := abs_le.mp (hub h hh)
      have h2' := hud h hh
      beta_reduce at h2'
      nlinarith
    have hGc : ContinuousOn (fun h => (C + 1) * g (L.lines (h, y))) (Ioo 0 L.length) :=
      continuousOn_const.mul (gc.comp_continuousOn (L.fit_lines y).continuousOn)
    have key := ofReal_abs_sub_le_lintegral_of_norm_fderiv_le huc hGc hd hm1 hm2 h12
    simp_rw [ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ C + 1)] at key
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hu2, hu1] at key
    rw [hF, indicator_of_mem k1, indicator_of_mem k2]
    have hs2 := two_le_abs_sub_sign_add_abs_sub_sign_add (a := u0 (L.startCoord (h1, y))) (b := u0 (L.endCoord (h2, y))) hs'
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      _ ≤ ENNReal.ofReal (|u0 (L.startCoord (h1, y)) - s'| + |u0 (L.endCoord (h2, y)) - s'| +
          |-u0 (L.endCoord (h2, y)) - u0 (L.startCoord (h1, y))|) := ENNReal.ofReal_le_ofReal hs2
      _ = ENNReal.ofReal |u0 (L.startCoord (h1, y)) - s'| + ENNReal.ofReal |u0 (L.endCoord (h2, y)) - s'| +
          ENNReal.ofReal |-u0 (L.endCoord (h2, y)) - u0 (L.startCoord (h1, y))| := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by gcongr
  have hΛ : ∫⁻ p, ENNReal.ofReal (g (L.lines p)) ∂((volume.restrict (Ioo 0 L.length)).prod L.paramMeasure) ≤
      ENNReal.ofReal (C / l) * G := lintegral_comp_le_of_map_le_smul L.aemeasurable_lines L.map_lines_le_smul_volume gm.aemeasurable
  have hcomb := two_le_lintegral_endpoints_add_of_forall L.paramMeasure F hFm L.startCoord L.endCoord L.aemeasurable_startCoord L.aemeasurable_endCoord L.map_startCoord_le_smul_volume L.map_endCoord_le_smul_volume (fun p => ENNReal.ofReal (g (L.lines p)))
    (gm.comp_aemeasurable L.aemeasurable_lines) (ENNReal.ofReal (C + 1)) ENNReal.ofReal_ne_top hpt
  calc (2 : ℝ≥0∞) ≤ _ := hcomb
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C₀ * (ENNReal.ofReal (C + 1) * (ENNReal.ofReal C * G))) +
        ENNReal.ofReal C * (ENNReal.ofReal C₀ * (ENNReal.ofReal (C + 1) * (ENNReal.ofReal C * G))) +
        ENNReal.ofReal (C + 1) * (ENNReal.ofReal (C / l) * G) := by gcongr
    _ = _ := by ring

end PhaseTransitionEnergyGap

theorem phaseTransitionCostOfLineFamily_holds [Fact SignedPullbackProperties] [Fact OddFunctionDensityContinuous] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] : PhaseTransitionCostOfLineFamily := by
  intro K₀ K C₀ C hK₀ hK hsub hC₀ hOP hC
  refine ⟨2 / (2 * C * C * C₀ * (C + 1) + (C + 1) * C), by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ r s V _ _ P 𝒜 B M Ω ζ l hΩ hN hζ hsupp hl hl1 ⟨L⟩ U hU
  have key := PhaseTransitionEnergyGap.two_le_cutoffPhaseTransitionDensity_bound hK₀ hK hsub hC₀ hOP hC M hΩ hN hζ hsupp L U hU
  have hE0 : 0 ≤ M.frameGeometry.integral (M.cutoffPhaseTransitionDensity ζ U) :=
    ((Fact.out (p := IntegralPropertiesHold)) M.frameGeometry).integral_nonneg ((Fact.out (p := OddFunctionDensityContinuous)) M hΩ hN hζ hsupp hU).2.1
  set E := M.frameGeometry.integral (M.cutoffPhaseTransitionDensity ζ U) with hE
  have hne : ENNReal.ofReal C * (ENNReal.ofReal C₀ * (ENNReal.ofReal (C + 1) *
      (ENNReal.ofReal C * ENNReal.ofReal E))) * 2 +
      ENNReal.ofReal (C + 1) * (ENNReal.ofReal (C / l) * ENNReal.ofReal E) ≠ ⊤ := by finiteness
  have h' := ENNReal.toReal_mono hne key
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_ofReal hC₀.le,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ C + 1), ENNReal.toReal_ofReal (by positivity : 0 ≤ C / l),
    ENNReal.toReal_ofReal hE0] at h'
  norm_num at h'
  have hD : 0 < 2 * C * C * C₀ * (C + 1) + (C + 1) * C := by positivity
  have h1 : 2 * l ≤ (C * (C₀ * ((C + 1) * (C * E))) * 2 + (C + 1) * (C / l * E)) * l := by nlinarith
  have h2 : (C * (C₀ * ((C + 1) * (C * E))) * 2 + (C + 1) * (C / l * E)) * l =
      2 * (C * C * C₀ * (C + 1) * E) * l + (C + 1) * C * E := by field_simp
  have h3 : 0 ≤ C * C * C₀ * (C + 1) * E := by positivity
  have h4 : 2 * l ≤ (2 * C * C * C₀ * (C + 1) + (C + 1) * C) * E := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]; linarith

instance instFactLoopPhaseTransitionCost [Fact SignedPullbackProperties] [Fact OddFunctionDensityContinuous]
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] : Fact PhaseTransitionCostOfLineFamily := ⟨phaseTransitionCostOfLineFamily_holds⟩

end MonopoleEquations
