import MonopoleEquations.ThinTubeGluing.TubeKernelSquareSumBound
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

theorem norm_threeHalvesPow (hC : CoverCoordinateDeckProperties) (u : ℂ) : ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := by
  have h1 := (hC.2.2.2.2.2.1 (ofCoords u 0 0)).1
  have h2 := (hC.2.2.2.2.2.2.1 u 0 0).1
  simp only [threeHalvesRadius, h2] at h1
  exact h1

theorem integrable_of_setIntegral_le (hC : CoverCoordinateDeckProperties) (f : ℂ → ℝ) (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) (I : ℝ)
    (hI : ∀ R : ℝ, 0 ≤ R → (∫ u in {u : ℂ | 0 ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ < R}, f u) ≤ I) : Integrable f := by
  set φ : ℕ → Set ℂ := fun n => {u : ℂ | 0 ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ < n} with hφ
  have hφ' : ∀ n : ℕ, φ n = {u : ℂ | ‖u‖ ^ (3 / 2 : ℝ) < n} := by
    intro n; ext u; simp only [φ, mem_ofPred_eq, norm_threeHalvesPow hC]
    exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩
  have hcont : Continuous fun u : ℂ => ‖u‖ ^ (3 / 2 : ℝ) :=
    continuous_norm.rpow_const fun _ => Or.inr (by norm_num)
  have hcov : AECover volume atTop φ :=
    { ae_eventually_mem := ae_of_all _ fun u => by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (‖u‖ ^ (3 / 2 : ℝ))] with n hn
        rw [hφ' n]; exact hn
      measurableSet := fun n => by
        rw [hφ' n]; exact (isOpen_lt hcont continuous_const).measurableSet }
  refine hcov.integrable_of_integral_bounded_of_nonneg_ae I (fun n => ?_) (ae_of_all _ h0)
    (Eventually.of_forall fun n => hI n n.cast_nonneg)
  have hsub : φ n ⊆ closedBall 0 (max 1 n) := by
    intro u hu
    rw [hφ' n] at hu
    rw [mem_closedBall, dist_zero_right]
    rcases le_or_gt ‖u‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · have : ‖u‖ ≤ ‖u‖ ^ (3 / 2 : ℝ) := Real.self_le_rpow_of_one_le h.le (by norm_num)
      exact (this.trans hu.le).trans (le_max_right _ _)
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub

theorem annularBox_zero_eq_box (hC : CoverCoordinateDeckProperties) (a ρ : ℝ) : annularBox a 0 ρ = box a ρ := by
  ext x
  simp only [annularBox, box, mem_ofPred_eq]
  have := (hC.2.2.2.2.2.1 x).2.1
  tauto

theorem integralJetNormSq_zero_congr_norm {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] {K : Set RealFourSpace} (hK : MeasurableSet K) (f : RealFourSpace → A) (g : RealFourSpace → A')
    (h : ∀ x ∈ K, ‖f x‖ = ‖g x‖) : integralJetNormSq K 0 f = integralJetNormSq K 0 g := by
  rw [integralJetNormSq_zero, integralJetNormSq_zero]
  exact setIntegral_congr_fun hK fun x hx => by simp only [h x hx]

theorem norm_firstOrderOp_sq_le {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] (a : RealFourSpace → (RealFourSpace →L[ℝ] A) →L[ℝ] A') (b : RealFourSpace → A →L[ℝ] A') (f : RealFourSpace → A) (x : RealFourSpace)
    (θ : ℝ) (ha : jetNormSq 0 a x ≤ θ) (hb : jetNormSq 0 b x ≤ θ) :
    ‖firstOrderOp a b f x‖ ^ 2 ≤ 2 * θ * jetNormSq 1 f x := by
  rw [jetNormSq_zero] at ha hb
  have hj : jetNormSq 1 f x = ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 := by
    simp [jetNormSq, Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
  rw [hj]
  have h1 : ‖firstOrderOp a b f x‖ ≤ ‖a x‖ * ‖fderiv ℝ f x‖ + ‖b x‖ * ‖f x‖ :=
    (norm_add_le _ _).trans (add_le_add ((a x).le_opNorm _) ((b x).le_opNorm _))
  have h2 : 0 ≤ ‖firstOrderOp a b f x‖ := norm_nonneg _
  have h3 : ‖firstOrderOp a b f x‖ ^ 2 ≤ (‖a x‖ * ‖fderiv ℝ f x‖ + ‖b x‖ * ‖f x‖) ^ 2 :=
    pow_le_pow_left₀ h2 h1 2
  have h4 : (‖a x‖ * ‖fderiv ℝ f x‖ + ‖b x‖ * ‖f x‖) ^ 2 ≤
      2 * (‖a x‖ ^ 2 * ‖fderiv ℝ f x‖ ^ 2) + 2 * (‖b x‖ ^ 2 * ‖f x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a x‖ * ‖fderiv ℝ f x‖ - ‖b x‖ * ‖f x‖)]
  have h5 : ‖a x‖ ^ 2 * ‖fderiv ℝ f x‖ ^ 2 ≤ θ * ‖fderiv ℝ f x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  have h6 : ‖b x‖ ^ 2 * ‖f x‖ ^ 2 ≤ θ * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right hb (by positivity)
  nlinarith

theorem isTubeBackground_zero {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} (hB : IsTubeBackground L ρ e N) : IsTubeBackground L ρ e 0 where
  isTransition_screw := hB.isTransition_screw
  isTransition_translation := hB.isTransition_translation
  volumeDensity_eq := hB.volumeDensity_eq
  norm_covariantDeriv_radius_le_one := hB.norm_covariantDeriv_radius_le_one
  contDiffOn_rhs := contDiffOn_const
  map_groupAction := fun x _ g _ v => by simp
  map_screwLift := fun x _ v => by simp
  eq_comp_translation := fun x _ v => by simp

theorem deckTransform_eq_ofCoords (L : DeckLattice) (a b : ℤ) (x : RealFourSpace) :
    L.deckTransform a b x = ofCoords (cubeRootOfUnity ^ a * planeComplexCoord x) (x 1 + a * L.screwShift) (x 3 + b * L.translationPeriod) := rfl

end PeriodicTubeKernelCompactness
end MonopoleEquations
