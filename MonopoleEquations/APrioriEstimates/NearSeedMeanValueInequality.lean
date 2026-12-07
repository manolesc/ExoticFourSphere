import MonopoleEquations.APrioriEstimates.FrameSecondDerivativeInequality
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace LocalMeanValueEstimate

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have hc : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn h.contDiffOn.continuousOn
  exact hc.abs.inv₀ fun x hx => abs_ne_zero.2 (det_ne_zero_of_isInvertible (h.isInvertible x hx))

theorem mul_setIntegral_ball_le_of_le_volumeDensity {e : Frame} {u g : RealFourSpace → ℝ} {ρ cv : ℝ} (hρ : ρ < 1)
    (he : e.IsSmoothOn (ball 0 1)) (hu : ContinuousOn u (ball 0 1)) (hu0 : ∀ y ∈ ball (0 : RealFourSpace) 1, 0 ≤ u y)
    (hcv : ∀ y ∈ ball (0 : RealFourSpace) 1, cv ≤ e.volumeDensity y) (hcv0 : 0 < cv)
    (hg : ∀ y ∈ ball (0 : RealFourSpace) 1, g y = u y * e.volumeDensity y) :
    cv * ∫ y in ball (0 : RealFourSpace) ρ, u y ≤ ∫ y in ball (0 : RealFourSpace) ρ, g y := by
  have hsub : closedBall (0 : RealFourSpace) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have hs1 : ball (0 : RealFourSpace) ρ ⊆ ball 0 1 := ball_subset_ball hρ.le
  have hint : IntegrableOn (fun y => u y * e.volumeDensity y) (ball (0 : RealFourSpace) ρ) :=
    (((hu.mul (continuousOn_volumeDensity he)).mono hsub).integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  rw [setIntegral_congr_fun measurableSet_ball (fun y hy => hg y (hs1 hy)), ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ hint ?_
  · exact ae_restrict_of_forall_mem measurableSet_ball fun y hy =>
      mul_nonneg hcv0.le (hu0 y (hs1 hy))
  · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    have h1 := hu0 y (hs1 hy)
    have h2 := hcv y (hs1 hy)
    show cv * u y ≤ u y * e.volumeDensity y
    nlinarith

theorem le_sq_div_four_of_meanValue_bound {C Cs ρ δ cv I u0 : ℝ} (hC : 0 < C) (hCs : 0 ≤ Cs) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hρ2 : ρ ≤ 1 / (8 * C * (Cs + 1))) (hcv : 0 < cv) (hδ : 0 < δ)
    (hI : cv * I ≤ cv * ρ ^ 4 * δ ^ 2 / (8 * C))
    (hmv : u0 ≤ C * (I / ρ ^ 4 + Cs * δ ^ 2 * ρ ^ 2 + ρ * δ ^ 2)) : u0 ≤ δ ^ 2 / 4 := by
  have hI' : I ≤ ρ ^ 4 * δ ^ 2 / (8 * C) := by
    have : cv * I ≤ cv * (ρ ^ 4 * δ ^ 2 / (8 * C)) := by
      calc cv * I ≤ cv * ρ ^ 4 * δ ^ 2 / (8 * C) := hI
        _ = cv * (ρ ^ 4 * δ ^ 2 / (8 * C)) := by ring
    exact le_of_mul_le_mul_left this hcv
  have h1 : C * (I / ρ ^ 4) ≤ δ ^ 2 / 8 := by
    calc C * (I / ρ ^ 4) ≤ C * ((ρ ^ 4 * δ ^ 2 / (8 * C)) / ρ ^ 4) := by gcongr
      _ = δ ^ 2 / 8 := by field_simp
  have h8 : ρ * (8 * C * (Cs + 1)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hρ2; exact hρ2
  have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
  have h2 : C * (Cs * δ ^ 2 * ρ ^ 2 + ρ * δ ^ 2) ≤ δ ^ 2 / 8 := by
    have h3 : Cs * δ ^ 2 * ρ ^ 2 ≤ Cs * δ ^ 2 * ρ :=
      mul_le_mul_of_nonneg_left hρρ (by positivity)
    have h4 : C * (Cs * δ ^ 2 * ρ + ρ * δ ^ 2) = δ ^ 2 * (ρ * (8 * C * (Cs + 1))) / 8 := by ring
    calc C * (Cs * δ ^ 2 * ρ ^ 2 + ρ * δ ^ 2) ≤ C * (Cs * δ ^ 2 * ρ + ρ * δ ^ 2) := by gcongr
      _ = δ ^ 2 * (ρ * (8 * C * (Cs + 1))) / 8 := h4
      _ ≤ δ ^ 2 * 1 / 8 := by gcongr
      _ = δ ^ 2 / 8 := by ring
  have : C * (I / ρ ^ 4 + Cs * δ ^ 2 * ρ ^ 2 + ρ * δ ^ 2) =
      C * (I / ρ ^ 4) + C * (Cs * δ ^ 2 * ρ ^ 2 + ρ * δ ^ 2) := by ring
  linarith

end LocalMeanValueEstimate

open LocalMeanValueEstimate in
theorem nearSeedMeanValueInequality_holds [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact NormSqDivCovariantDerivLowerBound] [Fact MeanValueInequality] [Fact FrameSumSecondDerivRules]
    [Fact LocalMaxAndSecondDerivInCoordinates] [Fact ScalarIdentities] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact UniformContDiffBoundClosure] : NearSeedMeanValueInequality := by
  obtain ⟨δP, hδP, mP, hmP, KP, hKP, hPI⟩ := (Fact.out : NormSqDivCovariantDerivLowerBound)
  refine ⟨δP, hδP, fun δ₀ n hT K δ hδ hδ1 hδ0 => ?_⟩
  obtain ⟨M, hM, hseed⟩ := exists_norm_seedTerms_le_of_frameBoundedOn (Fact.out : UniformContDiffBoundClosure) K
  obtain ⟨cv, hcv, hcvb⟩ := exists_pos_le_volumeDensity K
  obtain ⟨C, hC, hMV⟩ := (Fact.out : MeanValueInequality) K
  have hCs0 : 0 ≤ KP * (2 * M ^ 2 + M) + M ^ 2 / mP := by positivity
  set Cs := KP * (2 * M ^ 2 + M) + M ^ 2 / mP with hCs
  set ρ : ℝ := min (1 / 2) (1 / (8 * C * (Cs + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / (8 * C * (Cs + 1)) := min_le_right _ _
  refine ⟨cv * ρ ^ 4 * δ ^ 2 / (8 * C), by positivity, fun D f lam hU1 hPin hFe hFf hyb hint => ?_⟩
  have hok := hPin.isSmooth
  have hf : ContDiffOn ℝ ∞ f D.domain := hPin.contDiffOn_f
  have hUG := (Fact.out : LocalUnitaryGaugeExistsUnique) δ₀ n hT D f hok hf
  obtain ⟨a, φ, hug, hφ, hloc⟩ := hUG.1 fun y hy => (hyb y hy).2.trans_le hδ0
  obtain ⟨-, hPin', hinv⟩ := hUG.2.2 _ _ hloc
  obtain ⟨-, -, -, -, -, -, -, hfin⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) D.frame D.domain f hok.frame_isSmoothOn hf
  have hsol : IsUnitaryGaugeSolution D.frame D.domain f lam a φ := hfin δ₀ n (fun _ => 1) lam a φ hT hug
    (fun x hx => ⟨hφ x hx, rfl, (hyb x hx).1⟩) (hPin' (fun _ => 1) lam hPin)
  have hdU : ∀ y ∈ D.domain, distSeedOrbit (D.spinor y) = ‖φ y‖ := fun y hy => by
    have h1 := (hinv y hy).1
    rw [← h1]
    exact (hT.apply_seed_add_of_mem_normalSlice (φ y) (hug.mem_normalSlice y hy) (hφ y hy)).2
  have hlt : ∀ y ∈ D.domain, ‖φ y‖ < δ := fun y hy => hdU y hy ▸ (hyb y hy).2
  have he1 : D.frame.IsSmoothOn (ball 0 1) := hU1 ▸ hok.frame_isSmoothOn
  have hf1 : ContDiffOn ℝ ∞ f (ball 0 1) := hU1 ▸ hf
  have hin : ∀ {y : RealFourSpace}, y ∈ ball (0 : RealFourSpace) 1 → y ∈ D.domain := fun hy => by rw [hU1]; exact hy
  rw [hU1] at hFe hFf
  have hsub : ∀ y ∈ ball (0 : RealFourSpace) 1, -(Cs * ‖φ y‖ ^ 2) ≤ frameSumSecondDeriv D.frame (fun y => ‖φ y‖ ^ 2) y :=
    fun y hy => neg_mul_norm_sq_le_frameSumSecondDeriv_norm_sq Fact.out Fact.out Fact.out Fact.out (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) Fact.out hmP hKP.le hM hug
      (hin hy) (hyb y (hin hy)).1 (hPI _ _ _ _ _ _ hsol y (hin hy) ((hlt y (hin hy)).le.trans hδ1))
      (hseed D.frame f he1 hFe hf1 hFf y hy)
  have hs1 : ball (0 : RealFourSpace) ρ ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have heρ : D.frame.IsSmoothOn (ball 0 ρ) :=
    ⟨isOpen_ball, he1.contDiffOn.mono hs1, fun x hx => he1.isInvertible x (hs1 hx)⟩
  have hFρ : FrameBoundedOn D.frame (ball 0 ρ) 2 K := fun x hx =>
    ⟨(hFe x (hs1 hx)).1, fun j hj => (hFe x (hs1 hx)).2 j (by omega)⟩
  have hu1 : ContDiffOn ℝ ∞ (fun y => ‖φ y‖ ^ 2) (ball 0 1) := by
    have := ContDiffOn.norm_sq (𝕜 := ℝ) hug.contDiffOn_spinor
    rwa [hU1] at this
  have hmv := hMV D.frame (fun y => ‖φ y‖ ^ 2) 0 ρ (δ ^ 2) (Cs * δ ^ 2) hρ0 (by linarith) (by positivity)
    heρ hFρ (hu1.mono hs1) fun y hy => by
      have h1 := hlt y (hin (hs1 hy))
      have h2 : ‖φ y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
      refine ⟨by positivity, h2, ?_⟩
      have := hsub y (hs1 hy)
      nlinarith [mul_le_mul_of_nonneg_left h2 hCs0]
  have hvol : ∀ y ∈ ball (0 : RealFourSpace) 1, cv ≤ D.frame.volumeDensity y := fun y hy =>
    hcvb D.frame y (he1.isInvertible y hy)
      (by simpa [norm_iteratedFDeriv_zero] using (hFe y hy).2 0 (Nat.zero_le _))
  have hI := mul_setIntegral_ball_le_of_le_volumeDensity (u := fun y => ‖φ y‖ ^ 2) (g := fun y => distSeedOrbit (D.spinor y) ^ 2 * D.frame.volumeDensity y)
    (by linarith : ρ < 1) he1 hu1.continuousOn (fun y _ => by positivity) hvol hcv
    (fun y hy => by simp only [hdU y (hin hy)])
  have hI2 := hint ρ (by linarith)
  have h0 : (0 : RealFourSpace) ∈ D.domain := hin (mem_ball_self one_pos)
  have hfa := le_sq_div_four_of_meanValue_bound hC hCs0 hρ0 hρ1 hρ2 hcv hδ (hI.trans hI2) hmv
  rw [hdU 0 h0]
  by_contra hc
  push Not at hc
  have : (δ / 2) ^ 2 < ‖φ 0‖ ^ 2 := by
    have := norm_nonneg (φ 0)
    nlinarith
  nlinarith

instance instFactNearSeedMeanValueInequality
    [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact NormSqDivCovariantDerivLowerBound] [Fact MeanValueInequality] [Fact FrameSumSecondDerivRules]
    [Fact LocalMaxAndSecondDerivInCoordinates] [Fact ScalarIdentities] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact UniformContDiffBoundClosure] : Fact NearSeedMeanValueInequality :=
  ⟨nearSeedMeanValueInequality_holds⟩

end MonopoleEquations
