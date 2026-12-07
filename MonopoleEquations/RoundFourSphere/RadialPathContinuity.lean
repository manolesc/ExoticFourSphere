import MonopoleEquations.RoundFourSphere.WeightedSquareIntegrability
import MonopoleEquations.RoundFourSphere.ZeroRepresentationQuaternionicUnitary
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedSquareIntegral
variable {r s : ℕ}

def contractCLM (q : RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] InfinitesimalGaugeAlgebra r s := ∑ m, q m • piLpProj (InfinitesimalGaugeAlgebra r s) m

theorem contraction_eq_contractionLinear (q : RealFourSpace) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : contract q a = contractCLM q a := by
  simp [contract, contractCLM]

theorem inv_roundConformalFactor_le_two (y : RealFourSpace) : (roundConformalFactor y)⁻¹ ≤ 2 := by
  have : (1 : ℝ) / 2 ≤ roundConformalFactor y := by unfold roundConformalFactor; have := sq_nonneg ‖y‖; linarith
  calc (roundConformalFactor y)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) this
    _ = 2 := by norm_num

theorem continuous_roundConformalFactor : Continuous roundConformalFactor := by
  unfold roundConformalFactor; exact (continuous_const.add (continuous_norm.pow 2)).div_const 2

theorem exists_continuousLinear_segmentPath {E W W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] (q : RealFourSpace) (K : W →L[ℝ] W')
    (ev : RealFourSpace → E →L[ℝ] W) (hc : ∀ x, Continuous fun y => ev y x) (C : ℝ) (hC : ∀ y, ‖ev y‖ ≤ C) :
    ∃ L : E →L[ℝ] C(unitInterval, W'), ∀ x t, L x t = (roundConformalFactor ((t : ℝ) • q))⁻¹ • K (ev ((t : ℝ) • q) x) := by
  have h1 : Continuous fun t : unitInterval => (t : ℝ) • q :=
    continuous_subtype_val.smul continuous_const
  refine exists_continuousLinearMap_continuousMap_of_bounded (fun t => (roundConformalFactor ((t : ℝ) • q))⁻¹ • (K ∘L ev ((t : ℝ) • q))) (fun x => ?_)
    (2 * (‖K‖ * C)) (fun t => ?_)
  · exact ((continuous_roundConformalFactor.comp h1).inv₀ fun t => (roundConformalFactor_pos _).ne').smul (K.continuous.comp ((hc x).comp h1))
  · refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (roundConformalFactor_pos _))]
    refine mul_le_mul (inv_roundConformalFactor_le_two _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (norm_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

end WeightedSquareIntegral
open WeightedSquareIntegral

theorem antiSelfDualSystem_radialPath_continuous [Fact AntiSelfDualCurvatureMapSmooth] [Fact PointEvaluationProperties] [Fact BundleCocyclesOrthogonal] [Fact FramingAtInfinityProperties] [Fact OrderedExponentialProperties]
    [Fact ParallelTransportContDiff] : FramedCurvatureSmooth := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ p hp
  obtain ⟨hκ, σ, Fm, hσ, hFm, hf⟩ := (Fact.out : AntiSelfDualCurvatureMapSmooth) X T r s v hv Γ
  have hU : ∀ a, T.toFiniteAtlas.chartTarget a = univ := fun a => T.chart_target_eq_univ a
  have hκX : Γ.bundleData.bundle.configCocycle.IsOrthogonalCocycle :=
    ((Fact.out : BundleCocyclesOrthogonal) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle).1
  obtain ⟨ev1, -, ⟨C, hC⟩, -, evc⟩ := (Fact.out : PointEvaluationProperties) X T.toFiniteAtlas (ConfigurationFibre r s ZeroDimensionalInnerProductSpace) Γ.bundleData.bundle.configCocycle hκX
    Γ.scaledSystem.configScale Γ.isGeodesic.configScale_isEquivalentToCoordinateNorm (7 + 1) (by norm_num)
  obtain ⟨evF, -⟩ := (Fact.out : PointEvaluationProperties) X T.toFiniteAtlas (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle) hκ
    σ hσ 7 (by norm_num)
  have hc1 : ∀ x, Continuous fun y => pointEvaluation Γ.scaledSystem.configScale (7 + 1) T.infinityChartIndex y x := fun x =>
    continuousOn_univ.1 ((hU T.infinityChartIndex) ▸ evc x T.infinityChartIndex)
  have hb1 : ∀ y, ‖pointEvaluation Γ.scaledSystem.configScale (7 + 1) T.infinityChartIndex y‖ ≤ C := fun y => hC T.infinityChartIndex y ((hU T.infinityChartIndex).symm ▸ mem_univ y)
  obtain ⟨L, hL⟩ := exists_continuousLinear_segmentPath (quaternionNegInv p) (contractCLM (quaternionNegInv p) ∘L orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace) _ hc1 C hb1
  have hJ0c : Continuous fun t : unitInterval => contract (quaternionNegInv p) (v.potentialAtInfinity ((t : ℝ) • quaternionNegInv p)) := by
    simp only [contraction_eq_contractionLinear]
    exact (contractCLM (quaternionNegInv p)).continuous.comp
      (hv.contDiff_potentialAtInfinity.continuous.comp (continuous_subtype_val.smul continuous_const))
  let J0 : C(unitInterval, InfinitesimalGaugeAlgebra r s) := ⟨fun t => contract (quaternionNegInv p) (v.potentialAtInfinity ((t : ℝ) • quaternionNegInv p)), hJ0c⟩
  let τ : Γ.ConfigCompletion → GaugeAmbientAlgebra r s := fun x => parallelTransport fun t => (J0 + L x) (projIcc 0 1 zero_le_one t)
  have hτ : ContDiff ℝ ∞ τ := ((Fact.out : ParallelTransportContDiff) r s).1.comp (contDiff_const.add L.contDiff)
  have hs : ContDiff ℝ ∞ fun x => star (v.clutchingMap p * τ x) :=
    (ambientAlgebraStarCLM (r := r) (s := s)).contDiff.comp (contDiff_const.mul hτ)
  refine ⟨fun x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (v.clutchingMap p * τ x)))
    ((roundConformalFactor p ^ 2)⁻¹ • pointEvaluation σ 7 T.originChartIndex p (Fm x)), ?_, ?_⟩
  · exact (contDiff_selfDualTensorMap_one _ _ (contDiff_adjointAction.comp hs)
      (((pointEvaluation σ 7 T.originChartIndex p).contDiff.comp hFm).const_smul _)).of_le (by simp)
  · intro u hu
    obtain ⟨f, hfe, hfy⟩ := hf u
    obtain ⟨hi1, -, hi3, -⟩ := (Fact.out : FramingAtInfinityProperties) r s (Γ.connectionOfSection u) hu
    have e1 : (Γ.connectionOfSection u).transportFromInfinity p (‖p‖⁻¹ • p) = v.clutchingMap p * segmentParallelTransport (Γ.connectionOfSection u).potentialAtInfinity 0 (quaternionNegInv p) := by
      rw [(hi1 p p hp).2.2.1 _ (inv_pos.2 (norm_pos_iff.2 hp)), hi3 p hp]; rfl
    have e2 : segmentParallelTransport (Γ.connectionOfSection u).potentialAtInfinity 0 (quaternionNegInv p) = τ (Γ.toConfigCompletion u) := by
      refine (segmentParallelTransport_eq_parallelTransport _ _ _).trans ?_
      symm
      have hb : ContinuousOn (fun t => (J0 + L (Γ.toConfigCompletion u)) (projIcc 0 1 zero_le_one t)) (Icc 0 1) :=
        ((J0 + L (Γ.toConfigCompletion u)).continuous.comp continuous_projIcc).continuousOn
      refine ((Fact.out : OrderedExponentialProperties) r s _ hb).2.2.1 _ fun t ht => ?_
      have hev : pointEvaluation Γ.scaledSystem.configScale (7 + 1) T.infinityChartIndex (t • quaternionNegInv p) (Γ.toConfigCompletion u) = u.1 T.infinityChartIndex (t • quaternionNegInv p) :=
        ev1 T.infinityChartIndex _ ((hU T.infinityChartIndex).symm ▸ mem_univ _) u
      simp only [projIcc_of_mem _ ht, ContinuousMap.add_apply, hL]
      show contract (quaternionNegInv p) (v.potentialAtInfinity (t • quaternionNegInv p)) + _ = contract (quaternionNegInv p - 0) (v.potentialAtInfinity (0 + t • (quaternionNegInv p - 0)) +
        (roundConformalFactor (0 + t • (quaternionNegInv p - 0)))⁻¹ • (u.1 T.infinityChartIndex (0 + t • (quaternionNegInv p - 0))).fst)
      simp only [sub_zero, zero_add, ContinuousLinearMap.comp_apply, hev, contraction_eq_contractionLinear, map_add, map_smul]
      rfl
    have e3 : pointEvaluation σ 7 T.originChartIndex p (Fm (Γ.toConfigCompletion u)) = roundConformalFactor p ^ 2 • antiSelfDualFieldStrength Frame.flat (Γ.connectionOfSection u).potential p := by
      rw [hfe]; exact (evF T.originChartIndex p ((hU T.originChartIndex).symm ▸ mem_univ p) f).trans (hfy p)
    have e4 : (roundConformalFactor p ^ 2)⁻¹ • pointEvaluation σ 7 T.originChartIndex p (Fm (Γ.toConfigCompletion u)) = antiSelfDualFieldStrength Frame.flat (Γ.connectionOfSection u).potential p := by
      rw [e3, inv_smul_smul₀ (pow_pos (roundConformalFactor_pos p) 2).ne']
    have e5 : star (v.clutchingMap p * τ (Γ.toConfigCompletion u)) = star ((Γ.connectionOfSection u).transportFromInfinity p (‖p‖⁻¹ • p)) :=
      (congrArg (fun z => star (v.clutchingMap p * z)) e2.symm).trans (congrArg star e1.symm)
    exact congrArg₂ (fun g w => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w) e5 e4

instance instFactFramedCurvatureSmooth
    [Fact AntiSelfDualCurvatureMapSmooth] [Fact PointEvaluationProperties] [Fact BundleCocyclesOrthogonal] [Fact FramingAtInfinityProperties] [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] :
    Fact FramedCurvatureSmooth := ⟨antiSelfDualSystem_radialPath_continuous⟩

end MonopoleEquations
