import MonopoleEquations.RadialAndCylinderGauges.WeightedGaugeGroup
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

variable [Fact WeightedAlgebraMapProperties] [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] [Fact SeedReferenceProperties]
  [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact LinearizationCoordFormulas] [Fact ConformalCoordChangeCovariance]

theorem boundedWeightedSolution_of_weightedGaugeEquivalent {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {t₀ t' R₁ : ℝ} {e : ℂ → BoundedPolynomialMap}
    {c c' : ℂ → FieldSpace} (he : ∀ z, (e z).IsEquivariant) (hR : 0 < R₁) (h : WeightedGaugeEquivalent τ y c c') (hs : BoundedWeightedSolution t₀ t' τ y R₁ e c) :
    BoundedWeightedSolution t₀ t' τ y R₁ e c' ∧ (HasTrivialWeightedKernel t₀ t' τ e c → HasTrivialWeightedKernel t₀ t' τ e c') := by
  obtain ⟨⟨hcfg, hsol⟩, hbd⟩ := hs
  have hc' := (weightedGaugeEquivalent_symm_trans hτ hcfg h).1
  obtain ⟨g, hg, hgc⟩ := h
  have hm := warpedMetric_isSmoothPositiveOn hτ
  obtain ⟨csm, -⟩ := contDiffOn_and_tendsto_sub_seed_of_weightedConfiguration hτ hcfg
  have hG := isSmoothUnitaryGauge_of_weightedGauge hg
  obtain ⟨-, -, -, hGz⟩ := (Fact.out : GaugeActionCoordFormulas) (warpedMetric τ) puncturedPlane hm g hG c csm
  have evq : ∀ z ∈ puncturedPlane, c' =ᶠ[𝓝 z] planarGaugeAction (warpedMetric τ) g c := fun z hz =>
    Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun x hx => hgc x hx
  refine ⟨⟨⟨hc', fun z hz => ?_⟩, fun z hz => ?_⟩, fun hreg v hv hlin => ?_⟩
  · have h12 := (hGz z hz).2.2.2.2.2.2.2.2.2.2.2.1 e (doubletCouplings t₀ t') (he z)
    have : perturbedEquations (doubletCouplings t₀ t') (warpedMetric τ) e c' z = perturbedEquations (doubletCouplings t₀ t') (warpedMetric τ) e (planarGaugeAction (warpedMetric τ) g c) z := by
      simp only [perturbedEquations]; rw [(equations_congr_of_eventuallyEq (evq z hz)).1, hgc z hz]
    rw [this, h12, hsol z hz, map_zero]
  · have hO : z ∈ puncturedPlane := by
      show z ≠ 0; rintro rfl; simp at hz; linarith
    rw [hgc z hO]
    show ‖bifundamentalDoubletFirstRep.groupAction (g z) (c z).snd‖ ≤ 2
    rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_groupAction (hg.2 z hO)]
    exact hbd z hz
  · intro z hz
    have hw := weightedVariation_fieldSymmetryAction_of_weightedGauge hτ (weightedGauge_star hg) hv
    set w := fun z => fieldSymmetryAction (1, 1, (star g) z) (v z) with hwdef
    obtain ⟨wsm, -⟩ := (weightedVariation_iff hτ w).1 hw
    have hvw : ∀ z ∈ puncturedPlane, v z = fieldSymmetryAction (1, 1, g z) (w z) := fun z hz => by
      show v z = constGaugeFrameChange (g z) (constGaugeFrameChange (star (g z)) (v z))
      rw [← constGaugeFrameChange_mul (hG.mem_unitary z hz) (Unitary.star_mem (hG.mem_unitary z hz)), Unitary.mul_star_self_of_mem (hG.mem_unitary z hz),
        constGaugeFrameChange_one]; rfl
    have evw : ∀ z ∈ puncturedPlane, v =ᶠ[𝓝 z] fun y => fieldSymmetryAction (1, 1, g y) (w y) := fun z hz =>
      Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun x hx => hvw x hx
    have key : ∀ z ∈ puncturedPlane, perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) e c w z = 0 ∧ gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) c w z = 0 := by
      intro z hz
      obtain ⟨l1, l2⟩ := (hGz z hz).2.2.2.2.2.2.2.2.2.2.2.2 w wsm (doubletCouplings t₀ t') e (he z)
      have e1 : perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) e c' v z =
          perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) e (planarGaugeAction (warpedMetric τ) g c) (fun y => fieldSymmetryAction (1, 1, g y) (w y)) z := by
        simp only [perturbedLinearization]
        rw [((equations_congr_of_eventuallyEq (evq z hz)).2 (doubletCouplings t₀ t') v _ (evw z hz)).1, hgc z hz, hvw z hz]
      have e2 : gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) c' v z =
          gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) (planarGaugeAction (warpedMetric τ) g c) (fun y => fieldSymmetryAction (1, 1, g y) (w y)) z :=
        ((equations_congr_of_eventuallyEq (evq z hz)).2 (doubletCouplings t₀ t') v _ (evw z hz)).2
      obtain ⟨hl1, hl2⟩ := hlin z hz
      rw [e1, l1] at hl1
      rw [e2, l2] at hl2
      obtain ⟨hA, -⟩ := (Fact.out : FrameChangeActionProperties)
      constructor
      · rw [← norm_eq_zero, ← (hA _ _ (mk_one_one_mem_unitary_spinGaugeMonoid (hG.mem_unitary z hz)) (mk_one_one_mem_unitary_spinGaugeMonoid (hG.mem_unitary z hz))).2.2.2.2.1, hl1, norm_zero]
      · rw [← norm_eq_zero, ← InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (hG.mem_unitary z hz), hl2, norm_zero]
    rw [hvw z hz, hreg w hw key z hz, map_zero]

end FieldGaugeAction

open PlanarFieldEquations FieldGaugeAction in
theorem weightedGaugeGroupAction_holds [Fact WeightedAlgebraMapProperties] [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus]
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact LinearizationCoordFormulas] [Fact ConformalCoordChangeCovariance] : WeightedGaugeGroupAction := by
  intro τ hτ y
  refine ⟨weightedGauge_one y, fun g h hg hh => weightedGauge_mul hg hh, fun g hg => weightedGauge_star hg, fun g c hg hc => weightedConfiguration_gaugeAction hτ hg hc,
    fun g v hg hv => weightedVariation_fieldSymmetryAction_of_weightedGauge hτ hg hv, fun c ξ hc hξ => weightedVariation_infinitesimalGaugeAction hτ hc hξ,
    fun c c' h hc => weightedVariation_congr hτ hc fun z hz => by simp [h z hz], fun c hc => ?_,
    fun t₀ t' R₁ e c c' he hR h hs => boundedWeightedSolution_of_weightedGaugeEquivalent hτ he hR h hs⟩
  obtain ⟨csm, ceq, -, hT⟩ := contDiffOn_and_tendsto_sub_seed_of_weightedConfiguration hτ hc
  exact ⟨csm, ceq, ⟨1, weightedGauge_one y, fun z hz => (gaugeAction_one hτ csm hz).symm⟩, hT, fun c' h => weightedGaugeEquivalent_symm_trans hτ hc h⟩

instance instFactWeightedGaugeProperties
    [Fact WeightedAlgebraMapProperties] [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact LinearizationCoordFormulas] [Fact ConformalCoordChangeCovariance] : Fact WeightedGaugeGroupAction := ⟨weightedGaugeGroupAction_holds⟩

end MonopoleEquations
