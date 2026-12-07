import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffFieldDivergence

theorem atlasPropertiesHold [h : Fact AtlasPropertiesHold] : AtlasPropertiesHold := h.out
theorem hasSmoothSectionCalculus [h : Fact HasSmoothSectionCalculus] : HasSmoothSectionCalculus := h.out
theorem hasMetricConnectionCalculus_of_fact [h : Fact HasMetricConnectionCalculus] : HasMetricConnectionCalculus := h.out
theorem integralPropertiesHold [h : Fact IntegralPropertiesHold] : IntegralPropertiesHold := h.out
theorem scalarIdentities [h : Fact ScalarIdentities] : ScalarIdentities := h.out
theorem integralDivergenceEqZero [h : Fact IntegralDivergenceEqZero] : IntegralDivergenceEqZero := h.out

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (Ω : Set X) (η : X → ℝ)

def cutoffField (w : 𝒜.LocalFamily RealFourSpace) : 𝒜.LocalFamily RealFourSpace := fun a => (𝒜.chartTargetOver Ω a).indicator fun x => 𝒜.localize η a x • w a x

def chartTargetOffTSupport (a : Fin 𝒜.numCharts) : Set RealFourSpace := 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (tsupport η)ᶜ

variable {𝒜 Ω η}

theorem isOpen_chartTargetOffTSupport (a : Fin 𝒜.numCharts) : IsOpen (chartTargetOffTSupport 𝒜 η a) :=
  (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target
    (isClosed_tsupport η).isOpen_compl

theorem localize_eq_zero_of_mem_chartTargetOffTSupport {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetOffTSupport 𝒜 η a) : 𝒜.localize η a x = 0 :=
  show η ((𝒜.chart a).symm x) = 0 from image_eq_zero_of_notMem_tsupport hx.2

theorem mem_chartTargetOver_or_mem_chartTargetOffTSupport (hsub : tsupport η ⊆ Ω) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    x ∈ 𝒜.chartTargetOver Ω a ∨ x ∈ chartTargetOffTSupport 𝒜 η a := by
  by_cases h : (𝒜.chart a).symm x ∈ tsupport η
  · exact Or.inl ⟨hx, hsub h⟩
  · exact Or.inr ⟨hx, h⟩

theorem cutoffField_eq_zero_of_mem_chartTargetOffTSupport (w : 𝒜.LocalFamily RealFourSpace) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetOffTSupport 𝒜 η a) :
    cutoffField 𝒜 Ω η w a x = 0 := by
  unfold cutoffField
  by_cases h : x ∈ 𝒜.chartTargetOver Ω a
  · rw [Set.indicator_of_mem h, localize_eq_zero_of_mem_chartTargetOffTSupport hx, zero_smul]
  · rw [Set.indicator_of_notMem h]

theorem cutoffField_eventuallyEq_smul (w : 𝒜.LocalFamily RealFourSpace) {a : Fin 𝒜.numCharts} (hUO : IsOpen (𝒜.chartTargetOver Ω a)) {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTargetOver Ω a) : cutoffField 𝒜 Ω η w a =ᶠ[𝓝 x] fun y => 𝒜.localize η a y • w a y := by
  filter_upwards [hUO.mem_nhds hx] with y hy
  simp only [cutoffField, Set.indicator_of_mem hy]

theorem cutoffField_eventuallyEq_zero (w : 𝒜.LocalFamily RealFourSpace) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetOffTSupport 𝒜 η a) :
    cutoffField 𝒜 Ω η w a =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_chartTargetOffTSupport a).mem_nhds hx] with y hy
  exact cutoffField_eq_zero_of_mem_chartTargetOffTSupport w hy

theorem localize_eventuallyEq_zero {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetOffTSupport 𝒜 η a) :
    𝒜.localize η a =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_chartTargetOffTSupport a).mem_nhds hx] with y hy
  exact localize_eq_zero_of_mem_chartTargetOffTSupport hy

theorem covariantDeriv_const_zero (e : Frame) (x : RealFourSpace) : covariantDeriv e (0 : Connection ℝ) (fun _ => (0 : ℝ)) x = 0 := by
  ext i
  simp [covariantDeriv, covariantDerivAlong]

theorem divergence_const_zero (e : Frame) (x : RealFourSpace) : divergence e (0 : Connection ℝ) (fun _ => (0 : RealFourSpace)) x = 0 := by
  simp [divergence, covariantDeriv, covariantDerivAlong]

theorem covariantDeriv_localize_eq_zero (e : Frame) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetOffTSupport 𝒜 η a) :
    covariantDeriv e (0 : Connection ℝ) (𝒜.localize η a) x = 0 := by
  rw [(covariantDeriv_congr (localize_eventuallyEq_zero hx)).eq_of_nhds, covariantDeriv_const_zero]

theorem divergence_cutoffField_eq_zero (e : Frame) (w : 𝒜.LocalFamily RealFourSpace) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetOffTSupport 𝒜 η a) :
    divergence e (0 : Connection ℝ) (cutoffField 𝒜 Ω η w a) x = 0 := by
  rw [(divergence_congr (cutoffField_eventuallyEq_zero w hx)).eq_of_nhds, divergence_const_zero]

theorem chart_symm_transition_and_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x ∧ 𝒜.transition a b x ∈ 𝒜.chartTarget b := by
  refine ⟨(𝒜.chart b).left_inv hx.2, (𝒜.chart b).map_source hx.2⟩

theorem localize_transition (f : X → ℝ) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.localize f b (𝒜.transition a b x) = 𝒜.localize f a x := by
  simp only [FiniteAtlas.localize, Function.comp_apply, (chart_symm_transition_and_mem_chartTarget hx).1]

theorem transition_mem_chartTargetOver_iff {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver Ω b ↔ x ∈ 𝒜.chartTargetOver Ω a := by
  simp only [FiniteAtlas.chartTargetOver, Set.mem_inter_iff, Set.mem_preimage, (chart_symm_transition_and_mem_chartTarget hx).1, (chart_symm_transition_and_mem_chartTarget hx).2, true_and]
  exact ⟨fun h => ⟨hx.1, h⟩, fun h => h.2⟩

theorem transition_mem_chartTargetOffTSupport_iff {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.transition a b x ∈ chartTargetOffTSupport 𝒜 η b ↔ x ∈ chartTargetOffTSupport 𝒜 η a := by
  simp only [chartTargetOffTSupport, Set.mem_inter_iff, Set.mem_preimage, (chart_symm_transition_and_mem_chartTarget hx).1, (chart_symm_transition_and_mem_chartTarget hx).2, true_and]
  exact ⟨fun h => ⟨hx.1, h⟩, fun h => h.2⟩

end
end CutoffFieldDivergence
end MonopoleEquations
