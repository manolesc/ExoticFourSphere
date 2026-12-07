import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivAtMaximum

lemma covariantDeriv_eq_zero_of_forall_le {e : Frame} {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : ∀ y, u y ≤ u x) :
    covariantDeriv e (0 : Connection ℝ) u x = 0 := by
  have hd : fderiv ℝ u x = 0 := IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall h)
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd]

end CovariantDerivAtMaximum

open CovariantDerivAtMaximum in
theorem topologicalChargeApproxCutoffVolume_holds [Fact InterpolatedPotentialLocalDensity] [Fact InterpolatedPotentialIsConnection] [Fact TopologicalChargeIndepConnection] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold]
    [Fact AtlasPropertiesHold] : TopologicalChargeApproxCutoffVolume := by
  have hLP : InterpolatedPotentialIsConnection := (‹Fact InterpolatedPotentialIsConnection›).out
  have hCW : TopologicalChargeIndepConnection := (‹Fact TopologicalChargeIndepConnection›).out
  have hAA : AtlasPropertiesHold := (‹Fact AtlasPropertiesHold›).out
  have hMA : IntegralPropertiesHold := (‹Fact IntegralPropertiesHold›).out
  have hMt : HasSmoothOperations := (‹Fact HasSmoothOperations›).out
  intro C
  obtain ⟨K, hK0, hK⟩ := (Fact.out : InterpolatedPotentialLocalDensity) C
  refine ⟨3 * |C| + K + 1, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 P B M Ω ζ f ε v hP hD hΩ hN hζ hζ01 hsupp hf hBd hdζ hε0 hε1 hKV hvol hv
    A hA
  have hA₀ := hLP M hP hD hΩ hN hζ hsupp hf
  set A₀ : Fin 𝒜.numCharts → GaugePotential 2 2 := fun a y => (M.frame a).selfDualConnectionPotential y +
    𝒜.localize ζ a y • (M.frame a).reducedPotentialDifference ((M.frame a).scaledComplexGradient (1 / 4) (𝒜.localize f a)) y with hA₀def
  have hlev : ∀ φ, M.topologicalCharge φ A = M.topologicalCharge φ A₀ := fun φ => hCW M hP hA hA₀ φ
  have hadm : 𝒜.IsAdmissible := hAA 𝒜
  have hMeas : M.frameGeometry.IntegralProperties := hMA M.frameGeometry
  have hMet : M.HasSmoothGaugeOperations (fun _ => 0) := hMt M (fun _ => 0) hP
  have hζc : Continuous ζ := hζ.continuous
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (∀ b, topologicalChargeDensity (.inr b) (fieldStrength (M.frame a) (A₀ a) x) = 0) ∧
      topologicalChargeDensity (.inl 0) (fieldStrength (M.frame a) (A₀ a) x) = topologicalChargeDensity (.inl 1) (fieldStrength (M.frame a) (A₀ a) x) ∧
      ∀ j, |topologicalChargeDensity (.inl j) (fieldStrength (M.frame a) (A₀ a) x)| ≤ K ∧
        (𝒜.localize ζ a x = 1 → covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x = 0 →
          |topologicalChargeDensity (.inl j) (fieldStrength (M.frame a) (A₀ a) x) - 1| ≤ 3 * ε) := by
    intro a x hx
    have hor : (M.frame a).IsApproxParallelComplexStructureAt (𝒜.localize f a) ε x ∨ 𝒜.localize ζ a =ᶠ[𝓝 x] 0 := by
      by_cases hp : (𝒜.chart a).symm x ∈ tsupport ζ
      · exact Or.inl (hKV a x ⟨hx, hp⟩)
      · right
        have h1 : ζ =ᶠ[𝓝 ((𝒜.chart a).symm x)] 0 := (notMem_tsupport_iff_eventuallyEq).mp hp
        exact h1.comp_tendsto ((𝒜.chart a).continuousAt_symm hx)
    exact hK (M.frame_isSmoothOn a) (hadm.isSmooth_localize hf a) (hadm.isSmooth_localize hζ a) hε0 hε1 x hx (hBd.abs_curvatureTensor_le a x hx)
      (hBd.norm_covariantDeriv_le a x hx) (hdζ a x hx) (hζ01 _).1 (hζ01 _).2 hor
  have hint0 : ∀ φ, 8 * Real.pi ^ 2 * M.topologicalCharge φ A₀ =
      M.frameGeometry.integral (fun a x => topologicalChargeDensity φ (fieldStrength (M.frame a) (A₀ a) x)) := by
    intro φ
    have hpi : (8 * Real.pi ^ 2) ≠ 0 := by positivity
    unfold CompatibleMetric.topologicalCharge
    field_simp
  refine ⟨fun b => ?_, ?_, ?_⟩
  · rw [hlev]
    have h0 : M.frameGeometry.integral (fun a x => topologicalChargeDensity (.inr b) (fieldStrength (M.frame a) (A₀ a) x)) = 0 := by
      rw [hMeas.integral_congr (g := fun _ _ => (0 : ℝ)) (fun a x hx => (hpt a x hx).1 b)]
      simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
    unfold CompatibleMetric.topologicalCharge
    rw [h0, zero_div]
  · rw [hlev, hlev]
    unfold CompatibleMetric.topologicalCharge
    rw [hMeas.integral_congr (g := fun a x => topologicalChargeDensity (.inl 1) (fieldStrength (M.frame a) (A₀ a) x))
      (fun a x hx => (hpt a x hx).2.1)]
  · rw [hlev, hint0]
    set g : 𝒜.LocalFamily ℝ := fun a x => topologicalChargeDensity (.inl 1) (fieldStrength (M.frame a) (A₀ a) x) with hg
    have hgI : Integrable (𝒜.globalize g) M.frameGeometry.frameVolumeMeasure := hMeas.integrable_globalize (hMet.isContinuous_topologicalChargeDensity hA₀ _)
    have hζI : Integrable (fun p => ζ p ^ 2) M.frameGeometry.frameVolumeMeasure := by
      have := hMeas.integrable_globalize (hadm.continuous_localize (hζc.pow 2))
      rwa [hadm.globalize_localize] at this
    have := hMeas.isFiniteMeasure_volume
    set S : Set X := {p | ζ p ≠ 1} with hSdef
    have hS : MeasurableSet S := (isOpen_ne_fun hζc continuous_const).measurableSet
    have hbd : ∀ p, |𝒜.globalize g p - ζ p ^ 2| ≤ 3 * ε + S.indicator (fun _ => K + 1) p := by
      intro p
      have hpa : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := hadm.mem_chart_chartIndex_source p
      have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart (𝒜.chartIndex p)).map_source hpa
      have hgp : 𝒜.globalize g p = g (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) := rfl
      have hζp : 𝒜.localize ζ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) = ζ p := by
        simp [FiniteAtlas.localize, (𝒜.chart (𝒜.chartIndex p)).left_inv hpa]
      obtain ⟨-, -, hj⟩ := hpt _ _ hx
      obtain ⟨hjK, hj1⟩ := hj 1
      have hjK' : |g (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)| ≤ K := hjK
      have hind0 : 0 ≤ S.indicator (fun _ => K + 1) p :=
        Set.indicator_nonneg (fun _ _ => by linarith) p
      rw [hgp]
      by_cases h1 : ζ p = 1
      · have hmax : ∀ y, 𝒜.localize ζ (𝒜.chartIndex p) y ≤ 𝒜.localize ζ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) := fun y => by
          rw [hζp, h1]; exact (hζ01 _).2
        have h3 : |g (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) - 1| ≤ 3 * ε :=
          hj1 (hζp.trans h1) (covariantDeriv_eq_zero_of_forall_le hmax)
        rw [h1, one_pow]
        linarith
      · have hind : S.indicator (fun _ => K + 1) p = K + 1 := Set.indicator_of_mem h1 _
        rw [hind]
        have h0 := hζ01 p
        have h2 : ζ p ^ 2 ≤ 1 := by nlinarith
        have h2' : 0 ≤ ζ p ^ 2 := sq_nonneg _
        obtain ⟨hl, hu⟩ := abs_le.mp hjK'
        rw [abs_le]
        constructor <;> linarith
    have hI : OrthonormalFrameMetric.integral M.frameGeometry g = ∫ p, 𝒜.globalize g p ∂M.frameGeometry.frameVolumeMeasure := rfl
    have hU : M.frameGeometry.frameVolumeMeasure.real univ ≤ |C| := le_trans hvol (le_abs_self C)
    have hU0 : 0 ≤ M.frameGeometry.frameVolumeMeasure.real univ := measureReal_nonneg
    have hSv : M.frameGeometry.frameVolumeMeasure.real S ≤ v := hv
    have hS0 : 0 ≤ M.frameGeometry.frameVolumeMeasure.real S := measureReal_nonneg
    rw [hI, ← integral_sub hgI hζI]
    calc |∫ p, (𝒜.globalize g p - ζ p ^ 2) ∂M.frameGeometry.frameVolumeMeasure| ≤ ∫ p, |𝒜.globalize g p - ζ p ^ 2| ∂M.frameGeometry.frameVolumeMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, (3 * ε + S.indicator (fun _ => K + 1) p) ∂M.frameGeometry.frameVolumeMeasure :=
          integral_mono (hgI.sub hζI).abs ((integrable_const _).add ((integrable_const _).indicator hS)) hbd
      _ = 3 * ε * M.frameGeometry.frameVolumeMeasure.real univ + (K + 1) * M.frameGeometry.frameVolumeMeasure.real S := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hS), integral_const,
            integral_indicator_const _ hS]
          simp only [smul_eq_mul]
          ring
      _ ≤ (3 * |C| + K + 1) * (v + ε) := by
          have e1 : 3 * ε * M.frameGeometry.frameVolumeMeasure.real univ ≤ 3 * ε * |C| :=
            mul_le_mul_of_nonneg_left hU (by linarith)
          have e2 : (K + 1) * M.frameGeometry.frameVolumeMeasure.real S ≤ (K + 1) * v :=
            mul_le_mul_of_nonneg_left hSv (by linarith)
          have e3 : 0 ≤ |C| * v := mul_nonneg (abs_nonneg C) (hS0.trans hSv)
          have e4 : 0 ≤ (K + 1) * ε := mul_nonneg (by linarith) hε0
          nlinarith

instance instFactTorsionFreeReferencePotential
    [Fact InterpolatedPotentialLocalDensity] [Fact InterpolatedPotentialIsConnection] [Fact TopologicalChargeIndepConnection] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] :
    Fact TopologicalChargeApproxCutoffVolume := ⟨topologicalChargeApproxCutoffVolume_holds⟩

end MonopoleEquations
