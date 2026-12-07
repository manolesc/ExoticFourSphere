import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

namespace SeedConfiguration
theorem one_mem_Icc_zero_one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton
theorem exp_mem_puncturedPlane (w : ℂ) : Complex.exp w ∈ puncturedPlane := Complex.exp_ne_zero w

def starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_) <;> simp }

theorem seed_sub_referenceConfiguration [Fact SeedReferenceProperties] (z : ℂ) : (hyperbolicProductSeed - referenceConfiguration 1 0) z = radialCutoff z • hyperbolicProductSeed z := by
  have h0 : torusVector 0 = 0 := by simp [torusVector]
  have : referenceConfiguration 1 0 z = (1 - radialCutoff z) • hyperbolicProductSeed z := by
    unfold referenceConfiguration
    rw [h0]
    simp only [smul_zero]
    have e : (WithLp.toLp 2 (WithLp.toLp 2 ![(0 : GaugeAlgebra), 0, 0, 0], (0 : MatterSpace)) : FieldSpace) = 0 := by
      have : (WithLp.toLp 2 ![(0 : GaugeAlgebra), 0, 0, 0] : CotangentTensor GaugeAlgebra) = 0 := by
        ext i; fin_cases i <;> rfl
      rw [this]; rfl
    rw [e, add_zero]
  rw [Pi.sub_apply, this, sub_smul, one_smul, sub_sub_cancel]

theorem weightedConfiguration_seed [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] : WeightedConfiguration 1 0 hyperbolicProductSeed := by
  have hS : SeedReferenceProperties := Fact.out
  have hM : InterpolatedMetricFamilyProperties := Fact.out
  have e : hyperbolicProductSeed - referenceConfiguration 1 0 = fun z => radialCutoff z • hyperbolicProductSeed z := funext seed_sub_referenceConfiguration
  have sm : ContDiff ℝ ∞ fun z => radialCutoff z • hyperbolicProductSeed z := hM.1.smul hS.1
  unfold WeightedConfiguration
  rw [e]
  refine ((Fact.out : WeightedVariationCharacterization) 1 one_mem_Icc_zero_one).2.1 _ sm.contDiffOn (fun z _ => ?_) ⟨1, one_pos, ?_⟩ ?_
  · rw [map_smul, (hM.2.1 z).2.2.2.2.1, ← (hS.2.2.2.1 z).1]
  · exact (((Fact.out : ScaledDerivBigOCalculus) FieldSpace FieldSpace FieldSpace 1 one_pos).2.2.2.1 _ sm.contDiffOn).1
  · refine ((Fact.out : AwayFromOriginCalculus) FieldSpace FieldSpace FieldSpace).2.1 _ (fun _ => 0) 1 0 sm.contDiffOn le_rfl (fun z hz => ?_) fun j => ⟨0, 0, ?_⟩
    · rw [(hM.2.1 z).2.2.2.1 hz.le, zero_smul]
    · have : ∀ z, iteratedFDerivNorm j (fun _ : ℂ => (0 : FieldSpace)) z = 0 := fun z => by simp [iteratedFDerivNorm]
      simp [ExpWeightedDerivL2BoundOutsideBall, this]

theorem exists_actionKernel_mul_isNegationEquivariant [Fact CoverIntertwinerDescends] [Fact CylinderCoverProperties] [Fact WeightedVariationCharacterization] {y y' : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hc : WeightedConfiguration 1 y c) (hc' : WeightedConfiguration 1 y' c') (hg : IsSmoothUnitaryGauge puncturedPlane g) (h : ∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric 1) g c z) :
    ∃ γ ∈ actionKernel, ∃ g', IsSmoothUnitaryGauge puncturedPlane g' ∧ IsNegationEquivariant g' ∧ (∀ z ∈ puncturedPlane, g' z = γ * g z) ∧ (∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric 1) g' c z) ∧
      Tendsto g' (cocompact ℂ) (𝓝 1) := by
  have sc := (((Fact.out : WeightedVariationCharacterization) 1 one_mem_Icc_zero_one).2.2 y c hc).1
  have hG : IsSmoothUnitaryGauge Set.univ fun w => g (Complex.exp w) :=
    ⟨hg.contDiffOn.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn fun w _ => exp_mem_puncturedPlane w, fun w _ => hg.mem_unitary _ (exp_mem_puncturedPlane w)⟩
  have key : toCylinderFrame c' = planarGaugeAction (cylinderMetric 1) (fun w => g (Complex.exp w)) (toCylinderFrame c) := by
    rw [← (Fact.out : CylinderCoverProperties).2.2.2.2.1 1 one_mem_Icc_zero_one g c hg sc]
    funext w
    simp only [toCylinderFrame, fieldPullback, h _ (exp_mem_puncturedPlane w)]
  obtain ⟨γ, hγ, g', h1, h2, h3, h4, h5⟩ := (Fact.out : CoverIntertwinerDescends) 1 one_mem_Icc_zero_one y y' c c' _ hc hc' hG key
  refine ⟨γ, hγ, g', h1, h2, fun z hz => ?_, h4, h5⟩
  have := h3 (Complex.log z)
  rwa [Complex.exp_log hz] at this
end SeedConfiguration
open SeedConfiguration

theorem seedStabilizerIsWeightedGauge_holds [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact CoverIntertwinerDescends]
    [Fact CylinderCoverProperties] [Fact IntertwinerIsWeightedGauge] [Fact ActionKernelProperties] : SeedStabilizerIsWeightedGauge := by
  have hm : warpedMetric 1 = hyperbolicPlaneProductMetric := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.1
  refine ⟨weightedConfiguration_seed, fun c g hc hg h hlim => ?_⟩
  rw [← hm] at h
  obtain ⟨γ, hγ, g', -, h2, h3, -, h5⟩ := exists_actionKernel_mul_isNegationEquivariant weightedConfiguration_seed hc hg h
  have hev : ∀ᶠ z in cocompact ℂ, z ∈ puncturedPlane := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  have h6 : Tendsto g' (cocompact ℂ) (𝓝 (γ * 1)) :=
    (hlim.const_mul γ).congr' (hev.mono fun z hz => (h3 z hz).symm)
  have hγ1 : γ = 1 := by simpa using tendsto_nhds_unique h6 h5
  subst hγ1
  refine (Fact.out : IntertwinerIsWeightedGauge) 1 one_mem_Icc_zero_one 0 hyperbolicProductSeed c g weightedConfiguration_seed hc hg (fun z hz => ?_) h hlim
  have hz' : -z ∈ puncturedPlane := neg_ne_zero.2 hz
  have := h2 z hz
  rwa [h3 z hz, h3 _ hz', one_mul, one_mul] at this

theorem seedOrbitExponentsNeHalf_holds [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact CoverIntertwinerDescends]
    [Fact CylinderCoverProperties] [Fact TypeGaugeInvariance] : SeedOrbitExponentsNeHalf := by
  have hm : warpedMetric 1 = hyperbolicPlaneProductMetric := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.1
  intro y c g hc hg h
  rw [← hm] at h
  obtain ⟨γ, -, g', h1, h2, -, h4, -⟩ := exists_actionKernel_mul_isNegationEquivariant weightedConfiguration_seed hc hg h
  obtain ⟨s0, s1, -, -⟩ := (Fact.out : TypeGaugeInvariance) 1 one_mem_Icc_zero_one 0 y hyperbolicProductSeed c g' weightedConfiguration_seed hc h1 h2 h4
  have hs : Real.sin (Real.pi * (-1 / 2)) = -1 := by
    rw [show Real.pi * (-1 / 2) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  constructor
  · intro e; rw [e, hs] at s0; simp at s0
  · intro e; rw [e, hs] at s1; simp at s1

theorem zeroDefectIsGaugeSeed_holds [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact CoverIntertwinerDescends]
    [Fact ParallelSpinorGaugeToSeed] [Fact GaugeActionCoordFormulas] : ZeroDefectIsGaugeSeed := by
  have hM : InterpolatedMetricFamilyProperties := Fact.out
  have hm : warpedMetric 1 = hyperbolicPlaneProductMetric := hM.2.2.2.1
  intro t₀ t' ht₀ ht' y c hc h
  obtain ⟨k, hk, key⟩ := (Fact.out : ParallelSpinorGaugeToSeed) t₀ t' ht₀ ht' y c hc fun z hz => (h z hz).2
  obtain ⟨γ, -, g, h1, -, -, h4, h5⟩ := (Fact.out : CoverIntertwinerDescends) 1 one_mem_Icc_zero_one y 0 c hyperbolicProductSeed k hc weightedConfiguration_seed hk key
  have sc := (((Fact.out : WeightedVariationCharacterization) 1 one_mem_Icc_zero_one).2.2 y c hc).1
  have hs : IsSmoothUnitaryGauge puncturedPlane (star g) :=
    ⟨starCLM.contDiff.comp_contDiffOn h1.contDiffOn,
      fun z hz => Unitary.star_mem (h1.mem_unitary z hz)⟩
  have hsm := (hM.2.2.2.2.2.1 1 one_mem_Icc_zero_one).1
  refine ⟨star g, hs, fun z hz => ?_, ?_⟩
  · rw [← hm]
    have GF := (Fact.out : GaugeActionCoordFormulas) (warpedMetric 1) puncturedPlane hsm (star g) hs c sc
    have e1 := GF.2.1 g h1 z hz
    have e2 : planarGaugeAction (warpedMetric 1) (star g) (planarGaugeAction (warpedMetric 1) g c) z = planarGaugeAction (warpedMetric 1) (star g) hyperbolicProductSeed z := by
      simp only [planarGaugeAction, gaugeTransform, liftedPotential]
      have : planeComplexCoord (complexEmbedding z) = z := by simp [planeComplexCoord, complexEmbedding]
      simp only [this]
      have h4' := h4 z hz
      simp only [planarGaugeAction, gaugeTransform, liftedPotential, this] at h4'
      rw [h4']
    have e3 : planarGaugeAction (warpedMetric 1) (star g * g) c z = planarGaugeAction (warpedMetric 1) 1 c z := by
      have hev : (fun x => (star g * g) (planeComplexCoord x)) =ᶠ[𝓝 (complexEmbedding z)] fun x => (1 : ℂ → GaugeAmbientAlgebra 2 2) (planeComplexCoord x) := by
        have hc : Continuous planeComplexCoord := by
          unfold planeComplexCoord
          exact Complex.equivRealProdCLM.symm.continuous.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).prodMk (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)
        have : planeComplexCoord ⁻¹' puncturedPlane ∈ 𝓝 (complexEmbedding z) := hc.continuousAt.preimage_mem_nhds (by
          rw [show planeComplexCoord (complexEmbedding z) = z by simp [planeComplexCoord, complexEmbedding]]; exact isOpen_puncturedPlane.mem_nhds hz)
        filter_upwards [this] with x hx
        exact (Unitary.mem_iff.1 (h1.mem_unitary _ hx)).1
      have h0 : (star g * g) z = (1 : ℂ → GaugeAmbientAlgebra 2 2) z := (Unitary.mem_iff.1 (h1.mem_unitary _ hz)).1
      simp only [planarGaugeAction, gaugeTransform, Frame.directionalDeriv, hev.fderiv_eq, hev.eq_of_nhds, h0]
    rw [← e2, ← e1, e3, GF.2.2.1 z hz]
  · have := (continuous_star.tendsto (1 : GaugeAmbientAlgebra 2 2)).comp h5
    rw [star_one] at this
    exact this

instance instFactUnitDefectClassification
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact CoverIntertwinerDescends]
    [Fact CylinderCoverProperties] [Fact IntertwinerIsWeightedGauge] [Fact ActionKernelProperties] : Fact SeedStabilizerIsWeightedGauge := ⟨seedStabilizerIsWeightedGauge_holds⟩
instance instFactEmptyDefectClassification
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact CoverIntertwinerDescends]
    [Fact CylinderCoverProperties] [Fact TypeGaugeInvariance] : Fact SeedOrbitExponentsNeHalf := ⟨seedOrbitExponentsNeHalf_holds⟩
instance instFactZeroDefectIsGaugeSeed
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact CoverIntertwinerDescends]
    [Fact ParallelSpinorGaugeToSeed] [Fact GaugeActionCoordFormulas] : Fact ZeroDefectIsGaugeSeed := ⟨zeroDefectIsGaugeSeed_holds⟩
end MonopoleEquations
