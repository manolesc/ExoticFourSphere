import MonopoleEquations.ThinTubeGluing.CounterexampleDeformationConvergence
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

variable {N₀ : RealFourSpace → MatterSpace → EquationSpace} {Z : RealFourSpace → FieldSpace} {h : GaugeAmbientAlgebra 2 2} {R₀ η : ℝ} {J θ θ' ρ : ℕ → ℝ}
  {L : ℕ → DeckLattice} {N : ℕ → RealFourSpace → MatterSpace → EquationSpace} {c w : ℕ → RealFourSpace → FieldSpace}
  {a : ℕ → RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget} {b : ℕ → RealFourSpace → FieldSpace →L[ℝ] DeformationTarget}

theorem ApproxKernelCounterexampleSeq.comp_strictMono (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ApproxKernelCounterexampleSeq N₀ Z h R₀ η (fun n => J (φ n)) (fun n => θ (φ n)) (fun n => θ' (φ n)) (fun n => ρ (φ n))
      (fun n => L (φ n)) (fun n => N (φ n)) (fun n => c (φ n)) (fun n => w (φ n)) (fun n => a (φ n))
      (fun n => b (φ n)) where
  twist_mem_unitary := H.twist_mem_unitary
  contDiff_limitRhs := H.contDiff_limitRhs
  limitRhs_equivariant := H.limitRhs_equivariant
  contDiff_limitConfig := H.contDiff_limitConfig
  limitConfig_deckEquivariant := fun n => H.limitConfig_deckEquivariant _
  isTubeBackground_limitRhs := fun n => H.isTubeBackground_limitRhs _
  natCast_le_radius := fun n => le_trans (by exact_mod_cast hφ.id_le n) (H.natCast_le_radius (φ n))
  innerRadius_le_radius := fun n => H.innerRadius_le_radius _
  one_le_innerRadius := H.one_le_innerRadius
  radius_lt_tubeRadius := fun n => H.radius_lt_tubeRadius _
  tendsto_errorBound_zero := H.tendsto_errorBound_zero.comp hφ.tendsto_atTop
  tendsto_perturbationBound_zero := H.tendsto_perturbationBound_zero.comp hφ.tendsto_atTop
  perturbationBound_nonneg := fun n => H.perturbationBound_nonneg _
  isTubeBackground := fun n => H.isTubeBackground _
  mesh_le_errorBound := fun n => H.mesh_le_errorBound _
  contDiffOn_config := fun n => H.contDiffOn_config _
  config_deckEquivariant := fun n => H.config_deckEquivariant _
  contDiffOn_approxKernel := fun n => H.contDiffOn_approxKernel _
  approxKernel_deckEquivariant := fun n => H.approxKernel_deckEquivariant _
  normalizedIntegral_sq_le_one := fun n => H.normalizedIntegral_sq_le_one _
  normalizedIntegral_operator_sq_le_errorBound := fun n => H.normalizedIntegral_operator_sq_le_errorBound _
  lt_normalizedIntegral_innerRadius := fun n => H.lt_normalizedIntegral_innerRadius _
  contDiffOn_firstOrderCoeff := fun n => H.contDiffOn_firstOrderCoeff _
  contDiffOn_zeroOrderCoeff := fun n => H.contDiffOn_zeroOrderCoeff _
  coeff_jet_le_perturbationBound := fun n => H.coeff_jet_le_perturbationBound _
  operator_eq_limit_sub_perturbation := fun n => H.operator_eq_limit_sub_perturbation _

theorem setIntegral_le_two_mul_add_two_mul_of_le {B : Set RealFourSpace} (cB : IsCompact B) {p q r : RealFourSpace → ℝ} (hp : ContinuousOn p B)
    (hq : ContinuousOn q B) (hr : ContinuousOn r B) (h : ∀ x ∈ B, p x ≤ 2 * q x + 2 * r x) :
    (∫ x in B, p x) ≤ 2 * (∫ x in B, q x) + 2 * ∫ x in B, r x := by
  have iq := (hq.integrableOn_compact (μ := volume) cB).const_mul 2
  have ir := (hr.integrableOn_compact (μ := volume) cB).const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add iq ir]
  exact setIntegral_mono_on (hp.integrableOn_compact cB) (by exact iq.add ir) cB.measurableSet h

theorem ApproxKernelCounterexampleSeq.exists_setIntegral_normSq_box_bounds (hC : CoverCoordinateDeckProperties) (hP : NormalizedIntegralProperties) (hO : DeformationOperatorCalculus) (hE : DeformationOperatorDeckEquivariance)
    (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) (g : RealFourSpace → FieldSpace) (hg : Continuous g) (R : ℝ) :
    ∃ M, 0 < M ∧ ∀ᶠ n in atTop,
      (∫ x in box 1 R, ‖g x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ 200 + 2 * M * integralJetNormSq (box 1 R) 0 (w n - g) ∧
      (L n).normalizedIntegral 0 R (fun x => ‖w n x‖ ^ 2) ≤
        2 * (∫ x in box 1 R, ‖g x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) + 2 * M * integralJetNormSq (box 1 R) 0 (w n - g) := by
  have hvc : Continuous fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x) := hC.2.2.1
  have hv0 : ∀ x, 0 ≤ branchedCoverMetric.volumeDensity (planeComplexCoord x) := fun x => (hC.2.1 x).2.le
  set B := box 1 R with hB
  have cB : IsCompact B := (hC.2.2.2.2.2.2.2.2.2.2.2.1 1 R).1
  obtain ⟨M, hM, hMcmp⟩ := exists_setIntegral_comparable_weighted_of_isCompact hC cB
  refine ⟨M, hM, ?_⟩
  filter_upwards [H.tendsto_integrationRadius_atTop.eventually_ge_atTop R,
    (H.tendsto_mesh_zero hC).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with n hJ hm
  have hρ : R < ρ n := lt_of_le_of_lt hJ (H.radius_lt_tubeRadius n)
  have hsub : B ⊆ tube (ρ n) := fun x hx => lt_of_le_of_lt hx.2.2 hρ
  have cw : ContinuousOn (fun x => ‖w n x‖ ^ 2) (tube (ρ n)) := (H.continuousOn_field n).norm.pow 2
  have h7 := (hP (L n) (ρ n) _ cw (fun x _ => by positivity) 0 R hρ).2.2.2.2.2.2.1
    (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.2.1 hm.le 1 le_rfl (by norm_num)
  rw [annularBox_zero_eq_box hC] at h7
  have hn1 : (L n).normalizedIntegral 0 R (fun x => ‖w n x‖ ^ 2) ≤ 1 :=
    (normalizedIntegral_le_of_le hP cw (fun x _ => by positivity) hJ (H.radius_lt_tubeRadius n)).trans (H.normalizedIntegral_sq_le_one n)
  have cwB : ContinuousOn (w n) B := (H.continuousOn_field n).mono hsub
  have cd : ContinuousOn (fun x => ‖(w n - g) x‖ ^ 2) B := ((cwB.sub hg.continuousOn).norm.pow 2)
  have hd : (∫ x in B, ‖(w n - g) x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ M * integralJetNormSq B 0 (w n - g) := by
    rw [integralJetNormSq_zero]; exact (hMcmp _ cd fun x _ => by positivity).2
  have cgv : ContinuousOn (fun x => ‖g x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) B :=
    ((hg.norm.pow 2).mul hvc).continuousOn
  have cwv : ContinuousOn (fun x => ‖w n x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) B :=
    (cwB.norm.pow 2).mul hvc.continuousOn
  have cdv : ContinuousOn (fun x => ‖(w n - g) x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) B := cd.mul hvc.continuousOn
  have a1 := setIntegral_le_two_mul_add_two_mul_of_le cB cgv cwv cdv fun x _ => by
    have := norm_add_sq_le (w n x) (g x - w n x)
    rw [add_sub_cancel, norm_sub_rev] at this
    have := mul_le_mul_of_nonneg_right this (hv0 x)
    simp only [Pi.sub_apply]; linarith
  have a2 := setIntegral_le_two_mul_add_two_mul_of_le cB cwv cgv cdv fun x _ => by
    have := norm_add_sq_le (g x) (w n x - g x)
    rw [add_sub_cancel] at this
    have := mul_le_mul_of_nonneg_right this (hv0 x)
    simp only [Pi.sub_apply]; linarith
  constructor
  · linarith [h7.2]
  · linarith [h7.1]

end PeriodicTubeKernelCompactness
end MonopoleEquations
