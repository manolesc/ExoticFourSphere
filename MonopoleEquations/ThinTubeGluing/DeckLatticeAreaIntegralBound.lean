import MonopoleEquations.ThinTubeGluing.MixedJetNormComparison
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem deckLattice_area_pos [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : 0 < L.area := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h16 L).1

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem globalize_norm_sq (ψ : 𝒜.LocalFamily FieldSpace) (p : X) :
    𝒜.globalize (fun a x => ‖ψ a x‖ ^ 2) p = (𝒜.globalize (fun a x => ‖ψ a x‖) p) ^ 2 := rfl

theorem normalizedIntegral_le_inv_area_mul_integral [Fact TubeChartIntegralFormula] [Fact TubeChartRadiusProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] {S : ConformalStructureData B}
    (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {J : ℝ} (hJ : J < ρ) {w : 𝒜.LocalFamily FieldSpace} (hw : B.configCocycle.IsSmoothSection w)
    {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f (tube ρ)) (hn : ∀ x ∈ tube ρ, ‖f x‖ = ‖𝒜.globalize (fun a y => ‖w a y‖) (T.coveringMap x)‖) :
    L.normalizedIntegral 0 J (fun x => ‖f x‖ ^ 2) ≤ L.area⁻¹ * S.metric.frameGeometry.integral (fun a x => ‖w a x‖ ^ 2) := by
  have hcf := isContinuous_norm_sq_of_isSmoothSection (G := S.metric.frameGeometry) hw
  have hcont : Continuous (𝒜.globalize fun a x => ‖w a x‖ ^ 2) := (finiteAtlas_chartProperties 𝒜).continuous_globalize hcf
  have hint : Integrable (𝒜.globalize fun a x => ‖w a x‖ ^ 2) S.metric.frameGeometry.frameVolumeMeasure := (orthonormalFrameMetric_measureProperties S.metric.frameGeometry).integrable_globalize hcf
  obtain ⟨-, hTI⟩ := (Fact.out : TubeChartIntegralFormula) X 𝒜 B S.metric Ω L ρ T hd _ 0 J hJ hcont.continuousOn
  have hψc : ContinuousOn T.coveringMap (tube ρ) := T.continuousOn_coveringMap
  have hP := (Fact.out : NormalizedIntegralProperties) L ρ (fun x => ‖f x‖ ^ 2) (hf.continuousOn.norm.pow 2) (fun _ _ => sq_nonneg _) 0 J hJ
  have hle : L.normalizedIntegral 0 J (fun x => ‖f x‖ ^ 2) ≤ L.normalizedIntegral 0 J ((𝒜.globalize fun a x => ‖w a x‖ ^ 2) ∘ T.coveringMap) := by
    refine hP.2.2.2.1 _ (hcont.comp_continuousOn hψc) fun x _ hx => ?_
    have hxT : x ∈ tube ρ := lt_trans hx hJ
    show ‖f x‖ ^ 2 ≤ 𝒜.globalize (fun a x => ‖w a x‖ ^ 2) (T.coveringMap x)
    rw [globalize_norm_sq, hn x hxT, Real.norm_eq_abs, sq_abs]
  have hA := deckLattice_area_pos L
  have hset : (∫ p in {p | 0 ≤ T.radius p ∧ T.radius p < J}, 𝒜.globalize (fun a x => ‖w a x‖ ^ 2) p ∂S.metric.frameGeometry.frameVolumeMeasure) ≤
      S.metric.frameGeometry.integral (fun a x => ‖w a x‖ ^ 2) :=
    setIntegral_le_integral hint (Eventually.of_forall fun p => sq_nonneg _)
  rw [hTI] at hset
  rw [le_inv_mul_iff₀ hA]
  nlinarith

theorem integral_le_area_mul_mixedIntegralJetNormSq [Fact TubeChartIntegralFormula] [Fact TubeChartRadiusProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] {S : ConformalStructureData B}
    (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {R KA D Vm : ℝ} (hR : 0 ≤ R) (hρ : R + 3 < ρ) (hKA : 0 ≤ KA)
    (hD0 : 0 ≤ D) (hD : ∀ t, |deriv (smoothCutoff R) t| ≤ D) (hVm : 0 ≤ Vm) {ψ : 𝒜.LocalFamily FieldSpace} (hψ : B.configCocycle.IsSmoothSection ψ)
    (hLA : ∀ χ : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ T.farZone (R + 2) →
      S.weightedIntegral (fun p => χ p ^ 2) (fun a x => ‖ψ a x‖ ^ 2) ≤
        KA * S.metric.frameGeometry.integral fun a x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(ψ a x).snd‖ ^ 2)
    {vg : RealFourSpace → FieldSpace} (hvg : ContDiffOn ℝ ∞ vg (tube ρ))
    (hn : ∀ x ∈ tube ρ, ‖vg x‖ = ‖𝒜.globalize (fun a y => ‖ψ a y‖) (T.coveringMap x)‖)
    (hnI : L.normalizedIntegral 0 (R + 3) (fun x => ‖vg x‖ ^ 2) ≤ Vm * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 vg) :
    S.metric.frameGeometry.integral (fun a x => ‖ψ a x‖ ^ 2) ≤ L.area * ((1 + KA * D ^ 2) * Vm * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 vg) := by
  set f := 𝒜.globalize (fun a x => ‖ψ a x‖ ^ 2) with hfdef
  have hcf := isContinuous_norm_sq_of_isSmoothSection (G := S.metric.frameGeometry) hψ
  have hcont : Continuous f := (finiteAtlas_chartProperties 𝒜).continuous_globalize hcf
  have hint : Integrable f S.metric.frameGeometry.frameVolumeMeasure := (orthonormalFrameMetric_measureProperties S.metric.frameGeometry).integrable_globalize hcf
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd
  have hs : Continuous T.radius := hTop.2.2.1
  have hs0 : ∀ p, 0 ≤ T.radius p := fun p => (hTop.2.1 p).2 (by linarith)
  set Sset := {p | 0 ≤ T.radius p ∧ T.radius p < R + 3} with hSdef
  have hmeasS : MeasurableSet Sset :=
    (isClosed_le continuous_const hs).measurableSet.inter (isOpen_lt hs continuous_const).measurableSet
  obtain ⟨-, hTI⟩ := (Fact.out : TubeChartIntegralFormula) X 𝒜 B S.metric Ω L ρ T hd f 0 (R + 3) hρ hcont.continuousOn
  have hψc : ContinuousOn T.coveringMap (tube ρ) := T.continuousOn_coveringMap
  have hP := (Fact.out : NormalizedIntegralProperties) L ρ (f ∘ T.coveringMap) (hcont.comp_continuousOn hψc) (fun _ _ => sq_nonneg _) 0 (R + 3) hρ
  have hle : L.normalizedIntegral 0 (R + 3) (f ∘ T.coveringMap) ≤ L.normalizedIntegral 0 (R + 3) (fun x => ‖vg x‖ ^ 2) := by
    refine hP.2.2.2.1 _ (hvg.continuousOn.norm.pow 2) fun x _ hx => ?_
    have hxT : x ∈ tube ρ := lt_trans hx hρ
    show 𝒜.globalize (fun a x => ‖ψ a x‖ ^ 2) (T.coveringMap x) ≤ ‖vg x‖ ^ 2
    rw [globalize_norm_sq, hn x hxT, Real.norm_eq_abs, sq_abs]
  have hA := deckLattice_area_pos L
  have hSf : (∫ p in Sset, f p ∂S.metric.frameGeometry.frameVolumeMeasure) ≤ L.area * (Vm * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 vg) := by
    rw [hTI]; exact mul_le_mul_of_nonneg_left (hle.trans hnI) hA.le
  have hSf0 : 0 ≤ ∫ p in Sset, f p ∂S.metric.frameGeometry.frameVolumeMeasure := setIntegral_nonneg hmeasS fun p _ => sq_nonneg _
  obtain ⟨hsm, hsupp, hcov⟩ := smoothCutoff_comp_radius_spec T hd hR (by linarith)
  have hLAχ := hLA _ hsm hsupp
  have hcχ : 𝒜.IsContinuous (𝒜.localize fun p => (smoothCutoff R ∘ T.radius) p ^ 2) := (finiteAtlas_chartProperties 𝒜).continuous_localize (hsm.continuous.pow 2)
  have hglue : ∀ p, 𝒜.globalize (fun a x => 𝒜.localize (fun p => (smoothCutoff R ∘ T.radius) p ^ 2) a x * ‖ψ a x‖ ^ 2) p =
      (smoothCutoff R ∘ T.radius) p ^ 2 * f p := fun p => by
    simp only [FiniteAtlas.globalize, FiniteAtlas.localize, Function.comp_apply, hfdef]
    rw [(𝒜.chart _).left_inv ((finiteAtlas_chartProperties 𝒜).mem_chart_chartIndex_source p)]
  have hSI : S.weightedIntegral (fun p => (smoothCutoff R ∘ T.radius) p ^ 2) (fun a x => ‖ψ a x‖ ^ 2) =
      ∫ p, (smoothCutoff R ∘ T.radius) p ^ 2 * f p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    simp only [ConformalStructureData.weightedIntegral, OrthonormalFrameMetric.integral]
    congr 1; funext p; exact hglue p
  have hint2 : Integrable (fun p => (smoothCutoff R ∘ T.radius) p ^ 2 * f p) S.metric.frameGeometry.frameVolumeMeasure := by
    have := (orthonormalFrameMetric_measureProperties S.metric.frameGeometry).integrable_globalize (isContinuous_mul hcχ hcf)
    have e : (𝒜.globalize fun a x => 𝒜.localize (fun p => (smoothCutoff R ∘ T.radius) p ^ 2) a x * ‖ψ a x‖ ^ 2) =
        fun p => (smoothCutoff R ∘ T.radius) p ^ 2 * f p := funext hglue
    rwa [e] at this
  have hRHS : S.metric.frameGeometry.integral (fun a x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (smoothCutoff R ∘ T.radius) a) x‖ ^ 2 *
      ‖(ψ a x).snd‖ ^ 2) ≤ D ^ 2 * ∫ p in Sset, f p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    rw [← integral_indicator hmeasS, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) ((hint.indicator hmeasS).const_mul _)
      (Eventually.of_forall fun p => ?_)
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have hmem := (finiteAtlas_chartProperties 𝒜).mem_chart_chartIndex_source p
      have hx := (𝒜.chart (𝒜.chartIndex p)).map_source hmem
      have hc := hcov (𝒜.chartIndex p) _ hx
      rw [(𝒜.chart _).left_inv hmem] at hc
      show ‖covariantDeriv (S.metric.frame (𝒜.chartIndex p)) 0 (𝒜.localize (smoothCutoff R ∘ T.radius) (𝒜.chartIndex p)) (𝒜.chart (𝒜.chartIndex p) p)‖ ^ 2 *
        ‖(ψ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)).snd‖ ^ 2 ≤ D ^ 2 * Sset.indicator f p
      by_cases hp : p ∈ Sset
      · rw [indicator_of_mem hp]
        have h1 : ‖covariantDeriv (S.metric.frame (𝒜.chartIndex p)) 0 (𝒜.localize (smoothCutoff R ∘ T.radius) (𝒜.chartIndex p)) (𝒜.chart (𝒜.chartIndex p) p)‖ ≤ D :=
          hc.trans (hD _)
        have h2 : ‖(ψ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)).snd‖ ≤ ‖ψ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)‖ :=
          WithLp.norm_snd_le (x := ψ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p))
        show _ ≤ D ^ 2 * ‖ψ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)‖ ^ 2
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          (sq_nonneg _) (sq_nonneg _)
      · have hs3 : R + 3 ≤ T.radius p := by
          by_contra h; exact hp ⟨hs0 p, not_le.1 h⟩
        rw [deriv_smoothCutoff_eq_zero_of_lt (by linarith), abs_zero] at hc
        rw [norm_le_zero_iff.1 hc]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hsplit : (∫ p, f p ∂S.metric.frameGeometry.frameVolumeMeasure) ≤
      (∫ p, (smoothCutoff R ∘ T.radius) p ^ 2 * f p ∂S.metric.frameGeometry.frameVolumeMeasure) + ∫ p in Sset, f p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    rw [← integral_indicator hmeasS, ← integral_add hint2 (hint.indicator hmeasS)]
    refine integral_mono hint (hint2.add (hint.indicator hmeasS)) fun p => ?_
    have hf0 : 0 ≤ f p := sq_nonneg _
    by_cases hp : p ∈ Sset
    · rw [indicator_of_mem hp]; simp only [Pi.add_apply]; nlinarith [sq_nonneg ((smoothCutoff R ∘ T.radius) p)]
    · rw [indicator_of_notMem hp]
      have hs3 : R + 3 ≤ T.radius p := by
        by_contra h; exact hp ⟨hs0 p, not_le.1 h⟩
      have : (smoothCutoff R ∘ T.radius) p = 1 := smoothCutoff_eq_one_of_le (by linarith)
      simp only [Pi.add_apply, this]; norm_num
  rw [hSI] at hLAχ
  have hG : S.metric.frameGeometry.integral (fun a x => ‖ψ a x‖ ^ 2) = ∫ p, f p ∂S.metric.frameGeometry.frameVolumeMeasure := rfl
  rw [hG]
  have hKD : 0 ≤ KA * D ^ 2 := mul_nonneg hKA (sq_nonneg _)
  calc (∫ p, f p ∂S.metric.frameGeometry.frameVolumeMeasure) ≤ KA * (D ^ 2 * ∫ p in Sset, f p ∂S.metric.frameGeometry.frameVolumeMeasure) + ∫ p in Sset, f p ∂S.metric.frameGeometry.frameVolumeMeasure := by
        nlinarith [mul_le_mul_of_nonneg_left hRHS hKA]
    _ = (1 + KA * D ^ 2) * ∫ p in Sset, f p ∂S.metric.frameGeometry.frameVolumeMeasure := by ring
    _ ≤ (1 + KA * D ^ 2) * (L.area * (Vm * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 vg)) :=
        mul_le_mul_of_nonneg_left hSf (by linarith)
    _ = _ := by ring

end

end TubeModelComparison
end MonopoleEquations
