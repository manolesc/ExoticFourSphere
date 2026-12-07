import MonopoleEquations.RadialAndCylinderGauges.WeightedVariationInfinitesimalGaugeAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

theorem equations_congr_of_eventuallyEq [Fact SeedReferenceProperties] {m : WarpedMetric} {c c' : ℂ → FieldSpace} {z : ℂ} (h : ∀ᶠ x in 𝓝 z, c x = c' x) :
    (∀ t, fieldEquations t m c z = fieldEquations t m c' z) ∧ ∀ (t : GaugeFactor 2 2 → ℝ) (v v' : ℂ → FieldSpace), (∀ᶠ x in 𝓝 z, v x = v' x) →
      linearizedEquations t m c v z = linearizedEquations t m c' v' z ∧ gaugeFixingCondition t m c v z = gaugeFixingCondition t m c' v' z := by
  obtain ⟨-, -, -, -, -, -, hloc⟩ := (Fact.out : SeedReferenceProperties)
  have := hloc m m c c' z (h.mono fun x hx => ⟨rfl, rfl, rfl, hx⟩)
  exact ⟨fun t => (this.1 t).1, this.2.2.2⟩

section
variable [Fact WeightedAlgebraMapProperties]
theorem weightedGauge_one (y : Fin 4 → ℝ) : WeightedGauge y 1 :=
  ⟨((Fact.out : WeightedAlgebraMapProperties) y).1, fun _ _ => one_mem _⟩
theorem weightedGauge_mul {y : Fin 4 → ℝ} {g h : ℂ → GaugeAmbientAlgebra 2 2} (hg : WeightedGauge y g) (hh : WeightedGauge y h) : WeightedGauge y (g * h) := by
  refine ⟨?_, fun z hz => mul_mem (hg.2 z hz) (hh.2 z hz)⟩
  have := (((Fact.out : WeightedAlgebraMapProperties) y).2.1 1 g hg.1).2.2.2.2 1 h hh.1
  rwa [mul_one] at this
theorem weightedGauge_star {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : WeightedGauge y g) : WeightedGauge y (star g) := by
  refine ⟨?_, fun z hz => Unitary.star_mem (hg.2 z hz)⟩
  have := (((Fact.out : WeightedAlgebraMapProperties) y).2.1 1 g hg.1).2.2.2.1
  rwa [star_one] at this
end

variable [Fact WeightedAlgebraMapProperties] [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] [Fact SeedReferenceProperties]
  [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact LinearizationCoordFormulas] [Fact ConformalCoordChangeCovariance]

theorem isSmoothUnitaryGauge_of_weightedGauge {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : WeightedGauge y g) : IsSmoothUnitaryGauge puncturedPlane g := ⟨hg.1.contDiffOn, hg.2⟩

theorem gaugeAction_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) {z : ℂ}
    (hz : z ∈ puncturedPlane) : planarGaugeAction (warpedMetric τ) 1 c z = c z :=
  ((Fact.out : GaugeActionCoordFormulas) (warpedMetric τ) puncturedPlane (warpedMetric_isSmoothPositiveOn hτ) 1 ⟨contDiffOn_const, fun _ _ => one_mem _⟩ c hc).2.2.1 z hz

theorem gaugeAction_mul {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {g h : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge puncturedPlane g) (hh : IsSmoothUnitaryGauge puncturedPlane h)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane) :
    planarGaugeAction (warpedMetric τ) (g * h) c z = planarGaugeAction (warpedMetric τ) g (planarGaugeAction (warpedMetric τ) h c) z :=
  ((Fact.out : GaugeActionCoordFormulas) (warpedMetric τ) puncturedPlane (warpedMetric_isSmoothPositiveOn hτ) g hg c hc).2.1 h hh z hz

theorem weightedGaugeEquivalent_symm_trans {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} (hc : WeightedConfiguration τ y c)
    (h : WeightedGaugeEquivalent τ y c c') : WeightedConfiguration τ y c' ∧ WeightedGaugeEquivalent τ y c' c ∧ ∀ c'', WeightedGaugeEquivalent τ y c' c'' → WeightedGaugeEquivalent τ y c c'' := by
  obtain ⟨g, hg, hgc⟩ := h
  have hm := warpedMetric_isSmoothPositiveOn hτ
  have hgc' : WeightedConfiguration τ y (planarGaugeAction (warpedMetric τ) g c) := weightedConfiguration_gaugeAction hτ hg hc
  have hc' : WeightedConfiguration τ y c' := weightedVariation_congr hτ hgc' fun z hz => by simp [hgc z hz]
  obtain ⟨csm, -⟩ := contDiffOn_and_tendsto_sub_seed_of_weightedConfiguration hτ hc
  obtain ⟨c'sm, -⟩ := contDiffOn_and_tendsto_sub_seed_of_weightedConfiguration hτ hc'
  obtain ⟨gcsm, -⟩ := contDiffOn_and_tendsto_sub_seed_of_weightedConfiguration hτ hgc'
  have hG := isSmoothUnitaryGauge_of_weightedGauge hg
  refine ⟨hc', ⟨star g, weightedGauge_star hg, fun z hz => ?_⟩, fun c'' ⟨h, hh, hhc⟩ => ⟨h * g, weightedGauge_mul hh hg, fun z hz => ?_⟩⟩
  · have hS := isSmoothUnitaryGauge_of_weightedGauge (weightedGauge_star hg)
    have hSg : IsSmoothUnitaryGauge puncturedPlane (star g * g) := ⟨hS.contDiffOn.mul hG.contDiffOn, fun z hz => mul_mem (hS.mem_unitary z hz) (hG.mem_unitary z hz)⟩
    rw [gaugeAction_congr hm hS hS gcsm c'sm hz (fun _ _ => rfl) (hgc z hz), ← gaugeAction_mul hτ hS hG csm hz,
      gaugeAction_congr (g := 1) hm ⟨contDiffOn_const, fun _ _ => one_mem _⟩ hSg csm csm hz
        (fun x hx => Unitary.star_mul_self_of_mem (hG.mem_unitary x hx)) rfl, gaugeAction_one hτ csm hz]
  · rw [hhc z hz, gaugeAction_congr hm (isSmoothUnitaryGauge_of_weightedGauge hh) (isSmoothUnitaryGauge_of_weightedGauge hh) gcsm c'sm hz (fun _ _ => rfl) (hgc z hz),
      ← gaugeAction_mul hτ (isSmoothUnitaryGauge_of_weightedGauge hh) hG csm hz]

end FieldGaugeAction
end MonopoleEquations
