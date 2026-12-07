import MonopoleEquations.APrioriEstimates.GaugeTransformedSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def cutoffCorrection {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (O : Set X) (χ : X → ℝ)
    (w : 𝒜.LocalFamily W) : 𝒜.LocalFamily W := fun a x => -((1 - 𝒜.localize χ a x) • (𝒜.chartTargetOver O a).indicator (w a) x)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem contDiffOn_cutoffCorrection (hA : 𝒜.IsAdmissible) {O : Set X} (hO : IsOpen O) {χ : X → ℝ}
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport (fun p => 1 - χ p) ⊆ O) {w : 𝒜.LocalFamily W}
    {a : Fin 𝒜.numCharts} (hw : ContDiffOn ℝ ∞ (w a) (𝒜.chartTargetOver O a)) :
    ContDiffOn ℝ ∞ (cutoffCorrection O χ w a) (𝒜.chartTarget a) := by
  have hχa : ContDiffOn ℝ ∞ (𝒜.localize χ a) (𝒜.chartTarget a) := hA.isSmooth_localize hχ a
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  by_cases hxO : x ∈ 𝒜.chartTargetOver O a
  · refine ⟨𝒜.chartTargetOver O a, hA.isOpen_chartImage O hO a, hxO, ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun z => -((1 - 𝒜.localize χ a z) • w a z)) (𝒜.chartTarget a ∩ 𝒜.chartTargetOver O a) :=
      ((contDiffOn_const.sub (hχa.mono inter_subset_left)).smul (hw.mono inter_subset_right)).neg
    refine h1.congr fun z hz => ?_
    simp only [cutoffCorrection, indicator_of_mem hz.2]
  · refine ⟨𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (tsupport fun p => 1 - χ p)ᶜ,
      (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (hA.isOpen_chartTarget a) (isClosed_tsupport _).isOpen_compl,
      ⟨hx, fun h' => hxO ⟨hx, hs h'⟩⟩, ?_⟩
    refine (contDiffOn_const (c := (0 : W))).congr fun z hz => ?_
    have h0 : (fun p => 1 - χ p) ((𝒜.chart a).symm z) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun p => 1 - χ p) hz.2.2
    simp only at h0
    simp only [cutoffCorrection, FiniteAtlas.localize, Function.comp_apply, h0, zero_smul, neg_zero]

theorem cutoffCorrection_eq_cocycle_apply (κ : TransitionCocycle 𝒜 W) {O : Set X} (χ : X → ℝ) {w : 𝒜.LocalFamily W} {a b : Fin 𝒜.numCharts}
    (hw : ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, w a x = κ a b x (w b (𝒜.transition a b x))) :
    ∀ x ∈ 𝒜.overlap a b, cutoffCorrection O χ w a x = κ a b x (cutoffCorrection O χ w b (𝒜.transition a b x)) := by
  intro x hx
  by_cases hxO : x ∈ 𝒜.chartTargetOver O a
  · have hψ := transition_mem_chartTargetOver hx hxO
    simp only [cutoffCorrection, indicator_of_mem hxO, indicator_of_mem hψ, localize_transition χ hx, map_neg, map_smul,
      hw x ⟨hx, hxO⟩]
  · have hψ : 𝒜.transition a b x ∉ 𝒜.chartTargetOver O b := fun h' => hxO ((transition_mem_chartTargetOver_iff hx).1 h')
    simp only [cutoffCorrection, indicator_of_notMem hxO, indicator_of_notMem hψ, smul_zero, neg_zero, map_zero]

theorem cutoffCorrection_eq_zero_of_localize_eq_one {O : Set X} {χ : X → ℝ} {w : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : 𝒜.localize χ a x = 1) :
    cutoffCorrection O χ w a x = 0 := by
  simp only [cutoffCorrection, h, sub_self, zero_smul, neg_zero]

theorem cutoffCorrection_of_mem {O : Set X} {χ : X → ℝ} {w : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : x ∈ 𝒜.chartTargetOver O a) :
    cutoffCorrection O χ w a x = -((1 - 𝒜.localize χ a x) • w a x) := by
  simp only [cutoffCorrection, indicator_of_mem h]

def cutoffGluedConfiguration (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace)
    (χ : X → ℝ) : Configuration 𝒜 2 2 RepresentationSpace :=
  ⟨fun a x => c.potential a x + cutoffCorrection O χ (gaugeTransformedPotential S c O α φ) a x, fun a x => c.matterField a x + cutoffCorrection O χ (gaugeTransformedMatterField S c O α φ) a x⟩

end

end GlobalUnitaryGauge
end MonopoleEquations
