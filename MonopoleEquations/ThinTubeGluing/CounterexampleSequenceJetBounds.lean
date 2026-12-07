import MonopoleEquations.ThinTubeGluing.ApproxKernelCounterexampleSequence
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

variable {N₀ : RealFourSpace → MatterSpace → EquationSpace} {Z : RealFourSpace → FieldSpace} {h : GaugeAmbientAlgebra 2 2} {R₀ η : ℝ} {J θ θ' ρ : ℕ → ℝ}
  {L : ℕ → DeckLattice} {N : ℕ → RealFourSpace → MatterSpace → EquationSpace} {c w : ℕ → RealFourSpace → FieldSpace}
  {a : ℕ → RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget} {b : ℕ → RealFourSpace → FieldSpace →L[ℝ] DeformationTarget}

theorem ApproxKernelCounterexampleSeq.eventually_setIntegral_le_normalizedIntegral (hC : CoverCoordinateDeckProperties) (hP : NormalizedIntegralProperties) (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) {K : Set RealFourSpace}
    (hK : IsCompact K) :
    ∃ C R, 0 ≤ C ∧ 0 ≤ R ∧ (∀ x ∈ K, threeHalvesRadius x ≤ R) ∧ ∀ u : ℕ → RealFourSpace → ℝ,
      (∀ n, ContinuousOn (u n) (tube (ρ n))) → (∀ n, ∀ x ∈ tube (ρ n), 0 ≤ u n x) →
      (∀ n, IsDeckInvariant (L n) (ρ n) (u n)) → ∀ᶠ n in atTop,
        (∫ x in K, u n x) ≤ C * (L n).normalizedIntegral 0 R (u n) ∧ (L n).normalizedIntegral 0 R (u n) ≤ (L n).normalizedIntegral 0 (J n) (u n) := by
  obtain ⟨C, R, hC0, hR0, hKR, hb⟩ := exists_setIntegral_le_mul_normalizedIntegral hC hP hK
  refine ⟨C, R, hC0, hR0, hKR, fun u hu h0 hD => ?_⟩
  filter_upwards [H.tendsto_integrationRadius_atTop.eventually_ge_atTop R,
    (H.tendsto_mesh_zero hC).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hJ hm
  have hρ : R < ρ n := lt_of_le_of_lt hJ (H.radius_lt_tubeRadius n)
  exact ⟨hb (L n) (ρ n) (u n) hρ hm.le (hu n) (h0 n) (hD n), normalizedIntegral_le_of_le hP (hu n) (h0 n) hJ (H.radius_lt_tubeRadius n)⟩

theorem ApproxKernelCounterexampleSeq.exists_eventually_integralJetNormSq_field_le (hC : CoverCoordinateDeckProperties) (hP : NormalizedIntegralProperties) (hO : DeformationOperatorCalculus) (hE : DeformationOperatorDeckEquivariance)
    (H : ApproxKernelCounterexampleSeq N₀ Z h R₀ η J θ θ' ρ L N c w a b) {K : Set RealFourSpace} (hK : IsCompact K) :
    ∃ C, ∀ᶠ n in atTop, integralJetNormSq K 0 (w n) ≤ C := by
  obtain ⟨C, R, hC0, -, -, hb⟩ := H.eventually_setIntegral_le_normalizedIntegral hC hP hK
  refine ⟨C, ?_⟩
  filter_upwards [hb (fun n x => ‖w n x‖ ^ 2) (fun n => (H.continuousOn_field n).norm.pow 2)
    (fun n x _ => by positivity) (fun n => (H.continuousOn_and_isDeckInvariant_densities hC hO hE n).2.2.1)] with n hn
  rw [integralJetNormSq_zero]
  calc (∫ x in K, ‖w n x‖ ^ 2) ≤ C * (L n).normalizedIntegral 0 R (fun x => ‖w n x‖ ^ 2) := hn.1
    _ ≤ C * (L n).normalizedIntegral 0 (J n) (fun x => ‖w n x‖ ^ 2) := mul_le_mul_of_nonneg_left hn.2 hC0
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (H.normalizedIntegral_sq_le_one n) hC0
    _ = C := mul_one C

theorem norm_add_sq_le {W : Type} [NormedAddCommGroup W] (p q : W) : ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  have h := norm_add_le p q
  have h0 : 0 ≤ ‖p + q‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖p‖ - ‖q‖)]

end PeriodicTubeKernelCompactness
end MonopoleEquations
