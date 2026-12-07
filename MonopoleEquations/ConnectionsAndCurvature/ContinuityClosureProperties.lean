import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionCutoffEstimates
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

theorem isContinuous_sub {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x - g a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).sub (hg.2 a)⟩

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous (fun a x => c * f a x) :=
  isContinuous_mul (isContinuous_const c) hf

theorem isContinuous_congr {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (h : ∀ a x, f a x = g a x) : 𝒜.IsContinuous g := by
  have : f = g := funext fun a => funext fun x => h a x
  exact this ▸ hf

theorem chart_symm_transition_eq_and_mem {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x ∧ 𝒜.transition a b x ∈ 𝒜.chartTarget b := by
  have h2 : (𝒜.chart a).symm x ∈ (𝒜.chart b).source := hx.2
  exact ⟨(𝒜.chart b).left_inv h2, (𝒜.chart b).map_source h2⟩

theorem isContinuous_of_eq_zero_outside_closed [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [Fact AtlasPropertiesHold]
    {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω) {h : 𝒜.LocalFamily ℝ}
    (hc : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, h a x = h b (𝒜.transition a b x))
    (hcont : ∀ a, ContinuousOn (h a) (𝒜.chartTargetOver Ω a))
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (𝒜.chart a).symm x ∉ K → h a x = 0) : 𝒜.IsContinuous h := by
  have hadm : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜
  refine ⟨fun a b x hx => ?_, fun a => ?_⟩
  · by_cases hxΩ : (𝒜.chart a).symm x ∈ Ω
    · exact hc a b x ⟨hx, hx.1, hxΩ⟩
    · have hnK : (𝒜.chart a).symm x ∉ K := fun h => hxΩ (hKΩ h)
      obtain ⟨e1, e2⟩ := chart_symm_transition_eq_and_mem hx
      rw [h0 a x hx.1 hnK, h0 b _ e2 (by rw [e1]; exact hnK)]
  · intro x hx
    by_cases hxΩ : (𝒜.chart a).symm x ∈ Ω
    · have hO : IsOpen (𝒜.chartTargetOver Ω a) := hadm.isOpen_chartImage Ω hΩ a
      exact ((hcont a).continuousAt (hO.mem_nhds ⟨hx, hxΩ⟩)).continuousWithinAt
    · have hnK : (𝒜.chart a).symm x ∉ K := fun h => hxΩ (hKΩ h)
      have hS : IsOpen ((𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' Kᶜ) :=
        (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target hK.isOpen_compl
      have hev : h a =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (hS.mem_nhds ⟨hx, hnK⟩) fun y hy => h0 a y hy.1 hy.2
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
end

end CutoffEnergyDensityEstimate
end MonopoleEquations
