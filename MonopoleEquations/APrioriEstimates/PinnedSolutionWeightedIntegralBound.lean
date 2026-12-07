import MonopoleEquations.APrioriEstimates.PinnedSolutionLocalEstimates
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PinnedSolutionLocalEstimates

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem integral_ball_le_weightedIntegral [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact ScalarsCurrentsChartIndependent] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    (S : ConformalStructureData B) {Ω : Set X} (hS : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {χ : X → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ p, 0 ≤ χ p) {a : Fin 𝒜.numCharts} {x : RealFourSpace} {ρ : ℝ} (hρ : ball x ρ ⊆ 𝒜.chartTarget a)
    (h1 : ∀ y ∈ ball x ρ, χ ((𝒜.chart a).symm y) = 1) :
    (∫ y in ball x ρ, ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) y‖ ^ 2 * (S.metric.frame a).volumeDensity y) ≤ S.weightedIntegral χ (S.antiSelfDualFieldStrengthSq c) := by
  have hM : S.metric.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _ : IntegralPropertiesHold) S.metric.frameGeometry
  have hAtl : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hindep := ((@Fact.out ScalarsCurrentsChartIndependent _ : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω hS).1 c hc
  set f : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize χ a x * S.antiSelfDualFieldStrengthSq c a x with hf
  have hCF : 𝒜.IsContinuous f := by
    refine ⟨fun a b x hx => ?_, fun a => ((hAtl.continuous_localize hχ).2 a).mul (hindep.1.2 a)⟩
    simp only [hf, hAtl.isCompatible_localize χ a b x hx, hindep.1.1 a b x hx]
  set g : X → ℝ := 𝒜.globalize f with hg
  have hgc : Continuous g := hAtl.continuous_globalize hCF
  have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (hχ0 _) (sq_nonneg _)
  have hint : Integrable g S.metric.frameGeometry.frameVolumeMeasure := hM.integrable_globalize hCF
  have hIg : S.weightedIntegral χ (S.antiSelfDualFieldStrengthSq c) = ∫ p, g p ∂S.metric.frameGeometry.frameVolumeMeasure := rfl
  have hI0 : 0 ≤ ∫ p, g p ∂S.metric.frameGeometry.frameVolumeMeasure := integral_nonneg hg0
  have hvol : ∀ y, 0 ≤ (S.metric.frame a).volumeDensity y := fun y => inv_nonneg.2 (abs_nonneg _)
  by_cases hi : IntegrableOn (fun y => ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) y‖ ^ 2 * (S.metric.frame a).volumeDensity y) (ball x ρ)
  swap
  · rw [integral_undef hi, hIg]; exact hI0
  set Sb : Set X := (𝒜.chart a).symm '' ball x ρ with hSb
  have hρt : ball x ρ ⊆ (𝒜.chart a).symm.source := hρ
  have hSbo : IsOpen Sb := (𝒜.chart a).symm.isOpen_image_of_subset_source isOpen_ball hρt
  have hSbs : Sb ⊆ (𝒜.chart a).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (𝒜.chart a).map_target (hρ hy)
  have himg : (𝒜.chart a) '' Sb = ball x ρ := (𝒜.chart a).image_symm_image_of_subset_target hρ
  have hch := hM.lintegral_eq_lintegral_chart a (f := fun p => ENNReal.ofReal (g p)) hgc.measurable.ennreal_ofReal
    hSbo.measurableSet hSbs
  rw [himg] at hch
  rw [hIg, ← ENNReal.ofReal_le_ofReal_iff hI0,
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hvol y)),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hg0)]
  calc ∫⁻ y in ball x ρ, ENNReal.ofReal (‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) y‖ ^ 2 * (S.metric.frame a).volumeDensity y)
      = ∫⁻ y in ball x ρ, ENNReal.ofReal (g ((𝒜.chart a).symm y)) * ENNReal.ofReal ((S.metric.frameGeometry.frame a).volumeDensity y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        have h1' : g ((𝒜.chart a).symm y) = S.antiSelfDualFieldStrengthSq c a y := by
          rw [hg, hAtl.globalize_chart_symm hCF.1 a y (hρ hy)]
          simp only [hf, FiniteAtlas.localize, Function.comp, h1 y hy, one_mul]
        rw [h1', ENNReal.ofReal_mul (sq_nonneg _)]
        rfl
    _ = ∫⁻ p in Sb, ENNReal.ofReal (g p) ∂S.metric.frameGeometry.frameVolumeMeasure := hch.symm
    _ ≤ ∫⁻ p, ENNReal.ofReal (g p) ∂S.metric.frameGeometry.frameVolumeMeasure := setLIntegral_le_lintegral _ _

theorem weightedIntegral_le_defect [Fact IntegralPropertiesHold] [Fact SeedOrbitPolynomialBound] (S : ConformalStructureData B) (ζ χ : X → ℝ) (hχ0 : ∀ p, 0 ≤ χ p)
    (c : Configuration 𝒜 2 2 RepresentationSpace) : S.weightedIntegral χ (S.antiSelfDualFieldStrengthSq c) ≤ S.cutoffDefectEnergy ζ χ c := by
  have hM : S.metric.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _ : IntegralPropertiesHold) S.metric.frameGeometry
  have hP : SeedOrbitPolynomialBound := Fact.out
  have h0 : 0 ≤ S.weightedIntegral (fun p => χ p * ζ p ^ 2) (S.localDefectDensity c) := by
    refine hM.integral_nonneg fun a x _ => mul_nonneg (mul_nonneg (hχ0 _) (sq_nonneg _)) ?_
    have := hP.2.2.1 (c.matterField a x)
    simp only [ConformalStructureData.localDefectDensity, defectDensity]
    positivity
  unfold ConformalStructureData.cutoffDefectEnergy
  linarith
end

end PinnedSolutionLocalEstimates
end MonopoleEquations
