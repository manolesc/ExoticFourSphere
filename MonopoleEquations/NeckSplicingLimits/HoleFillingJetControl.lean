import MonopoleEquations.NeckSplicingLimits.PointwiseCurvatureBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open PointwiseCurvatureBound

set_option maxHeartbeats 1600000 in
theorem holeFillingUnderJetControl_holds [Fact AnnulusCurvatureEnergyBoundByEndCurvature] [Fact SmallEnergyRegularity] [Fact JetInequalitiesRestrictLocalLimit] : HoleFillingUnderJetControl := by
  intro r s C K
  obtain ⟨εR, C', hεR, hC', hR⟩ := (Fact.out : SmallEnergyRegularity) (K 2) C
  obtain ⟨εE, CE, hεE, hCE, hE⟩ := (Fact.out : AnnulusCurvatureEnergyBoundByEndCurvature) r s (K 0)
  set M : ℝ := C' * (|K 0| ^ 6 + 65536) + 1 with hMdef
  have hM : 0 < M := by positivity
  set β : ℝ := min (min 1 εR) (min εE (εE ^ 2 / M)) with hβdef
  have hβ1 : β ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hβR : β ≤ εR := (min_le_left _ _).trans (min_le_right _ _)
  have hβE : β ≤ εE := (min_le_right _ _).trans (min_le_left _ _)
  have hβM : β * M ≤ εE ^ 2 := by
    have : β ≤ εE ^ 2 / M := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hM] at this
  refine ⟨β, CE * C' * 65536 + 2 * CE * C' * |K 0| ^ 6 + CE * |K 0| ^ 2 + |K 0|,
    lt_min (lt_min one_pos hεR) (lt_min hεE (div_pos (pow_pos hεE 2) hM)), ?_⟩
  intro e A U j z a b hc ha hb hU hint a' b' h1 h2 h3
  have hK0 : 0 ≤ K 0 := (hc.jetDensityInequalities 0).scale_nonneg
  rw [abs_of_nonneg hK0]
  have he : e.IsSmoothOn U := (hc.jetDensityInequalities 0).frame_isSmoothOn
  have h0 : ∀ x ∈ U, 0 ≤ j 0 x := (hc.jetDensityInequalities 0).nonneg 0
  have ha' : 0 < a' := by linarith
  have hb' : 0 < b' := by linarith
  have hbβ : b' ≤ β := by linarith
  have hb'1 : b' ≤ 1 := by linarith
  have ha'1 : a' ≤ 1 := by linarith
  have hsubAB : annulus z a b ⊆ U := (annulus_subset_ball _ _ _).trans hU
  have hbsub : ∀ t, t ≤ b → ball z t ⊆ U := fun t ht => (ball_subset_ball ht).trans hU
  have hI : IntegrableOn (j 0) U := hc.integrableOn_and_integral_le.1
  set E₁ : ℝ := ∫ y in annulus z (a' / 16) a', j 0 y with hE₁
  set E₂ : ℝ := ∫ y in annulus z b' (16 * b'), j 0 y with hE₂
  have hsub1 : annulus z (a' / 16) a' ⊆ annulus z a b := annulus_mono h1 (by linarith)
  have hsub2 : annulus z b' (16 * b') ⊆ annulus z a b := annulus_mono (by linarith) h3
  have hE₁β : E₁ ≤ β := (setIntegral_mono_of_nonneg_of_subset hI h0 (measurableSet_annulus _ _ _) hsubAB hsub1).trans hint
  have hE₂β : E₂ ≤ β := (setIntegral_mono_of_nonneg_of_subset hI h0 (measurableSet_annulus _ _ _) hsubAB hsub2).trans hint
  have hE₁0 : 0 ≤ E₁ := setIntegral_nonneg (measurableSet_annulus _ _ _) fun x hx => h0 x (hsubAB (hsub1 hx))
  have hE₂0 : 0 ≤ E₂ := setIntegral_nonneg (measurableSet_annulus _ _ _) fun x hx => h0 x (hsubAB (hsub2 hx))
  set δ₁ : ℝ := a' ^ 2 * √(C' * (K 0 ^ 6 * (a' / 16) ^ 2 + E₁ / (a' / 16) ^ 4)) with hδ₁
  set δ₂ : ℝ := b' ^ 2 * √(C' * (K 0 ^ 6 * (b' / 1) ^ 2 + E₂ / (b' / 1) ^ 4)) with hδ₂
  have hB₁ : 0 ≤ C' * (K 0 ^ 6 * (a' / 16) ^ 2 + E₁ / (a' / 16) ^ 4) := by positivity
  have hB₂ : 0 ≤ C' * (K 0 ^ 6 * (b' / 1) ^ 2 + E₂ / (b' / 1) ^ 4) := by positivity
  have hd₁ := sq_sq_mul_sqrt_rescaled_eq a' 16 C' (K 0) E₁ ha' (by norm_num) hB₁
  have hd₂ := sq_sq_mul_sqrt_rescaled_eq b' 1 C' (K 0) E₂ hb' one_pos hB₂
  rw [← hδ₁] at hd₁
  rw [← hδ₂] at hd₂
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have hδ₂0 : 0 ≤ δ₂ := by positivity
  have ha6 : a' ^ 6 ≤ b' := (pow_le_of_le_one ha'.le ha'1 (by norm_num)).trans h2
  have hb6 : b' ^ 6 ≤ b' := pow_le_of_le_one hb'.le hb'1 (by norm_num)
  have hb4 : b' ^ 4 ≤ b' := pow_le_of_le_one hb'.le hb'1 (by norm_num)
  have hMK : M = C' * (K 0 ^ 6 + 65536) + 1 := by rw [hMdef, abs_of_nonneg hK0]
  have hβ0 : 0 ≤ β := hb'.le.trans hbβ
  have hCK : 0 ≤ C' * K 0 ^ 6 := by positivity
  have hδ₁sq : δ₁ ^ 2 ≤ β * M := by
    rw [hd₁, hMK]
    have q1 := mul_le_mul_of_nonneg_left (ha6.trans hbβ) hCK
    have q2 := mul_le_mul_of_nonneg_left hE₁β hC'.le
    have q3 : 0 ≤ C' * K 0 ^ 6 * a' ^ 6 := by positivity
    nlinarith
  have hδ₂sq : δ₂ ^ 2 ≤ β * M := by
    rw [hd₂, hMK]
    have q1 := mul_le_mul_of_nonneg_left (hb6.trans hbβ) hCK
    have q2 := mul_le_mul_of_nonneg_left hE₂β hC'.le
    nlinarith
  have hδ₁E : δ₁ ≤ εE := (pow_le_pow_iff_left₀ hδ₁0 hεE.le two_ne_zero).1 (hδ₁sq.trans hβM)
  have hδ₂E : δ₂ ≤ εE := (pow_le_pow_iff_left₀ hδ₂0 hεE.le two_ne_zero).1 (hδ₂sq.trans hβM)
  have end1 : ∀ y ∈ annulus z (a' / 8) (a' / 2), ∀ i i', ‖fieldStrength e A y i i'‖ ≤ δ₁ / a' ^ 2 := by
    intro y hy i i'
    have hy1 : a' / 8 < dist y z := lt_of_not_ge fun h => hy.2 (mem_closedBall.2 h)
    have hy2 : dist y z < a' / 2 := mem_ball.1 hy.1
    rw [hδ₁, mul_div_cancel_left₀ _ (by positivity : a' ^ 2 ≠ 0)]
    exact norm_fieldStrength_apply_le_of_integral_le hC' hR hc y (a' / 16) (annulus z (a' / 16) a') (by positivity) (by linarith)
      (ball_subset_annulus (by linarith) (by linarith)) (measurableSet_annulus _ _ _) (hsub1.trans hsubAB)
      (hE₁β.trans hβR) i i'
  have end2 : ∀ y ∈ annulus z (2 * b') (8 * b'), ∀ i i', ‖fieldStrength e A y i i'‖ ≤ δ₂ / b' ^ 2 := by
    intro y hy i i'
    have hy1 : 2 * b' < dist y z := lt_of_not_ge fun h => hy.2 (mem_closedBall.2 h)
    have hy2 : dist y z < 8 * b' := mem_ball.1 hy.1
    rw [hδ₂, mul_div_cancel_left₀ _ (by positivity : b' ^ 2 ≠ 0)]
    exact norm_fieldStrength_apply_le_of_integral_le hC' hR hc y (b' / 1) (annulus z b' (16 * b')) (by positivity) (by linarith)
      (ball_subset_annulus (by linarith) (by linarith)) (measurableSet_annulus _ _ _) (hsub2.trans hsubAB)
      (hE₂β.trans hβR) i i'
  have hGj : ∀ x ∈ U, ‖fieldStrength e A x‖ ^ 2 ≤ j 0 x := by
    intro x hx
    have hd := hc.iteratedDerivNormSq_fieldStrength_le 0 x hx
    simp only [iteratedCovariantDerivNormSq_zero] at hd
    rw [norm_fieldStrength_sq]; exact hd
  have hGc := continuousOn_norm_fieldStrength_sq he hc.contDiffOn
  have hIb : IntegrableOn (j 0) (ball z b) := hI.mono_set hU
  have hGI : IntegrableOn (fun y => ‖fieldStrength e A y‖ ^ 2) (ball z b) :=
    Integrable.mono' hIb ((hGc.mono hU).aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hGj x (hU hx))
  have hann4 : annulus z (a' / 4) (4 * b') ⊆ ball z b :=
    (annulus_subset_ball _ _ _).trans (ball_subset_ball (by linarith))
  have hEn : (∫ y in annulus z (a' / 4) (4 * b'), ‖fieldStrength e A y‖ ^ 2) ≤ β :=
    calc (∫ y in annulus z (a' / 4) (4 * b'), ‖fieldStrength e A y‖ ^ 2)
        ≤ ∫ y in annulus z (a' / 4) (4 * b'), j 0 y :=
          setIntegral_mono_on (hGI.mono_set hann4) (hIb.mono_set hann4) (measurableSet_annulus _ _ _)
            fun x hx => hGj x (hU (hann4 hx))
      _ ≤ ∫ y in annulus z a b, j 0 y :=
          setIntegral_mono_of_nonneg_of_subset hI h0 (measurableSet_annulus _ _ _) hsubAB (annulus_mono (by linarith) (by linarith))
      _ ≤ β := hint
  have hsq : ∀ y, ∑ i, ∑ i', ‖fieldStrength e A y i i'‖ ^ 2 = ‖fieldStrength e A y‖ ^ 2 := fun y => (norm_fieldStrength_sq e A y).symm
  have hCE := hE e A z a' b' (K 0) δ₁ δ₂ ha' h2 hδ₁E hδ₂E
    (isSmoothOn_mono he isOpen_ball (hbsub _ (by linarith)))
    (frameBoundedOn_mono (hc.frameBoundedOn 0) (hbsub _ (by linarith)))
    (hc.contDiffOn.mono ((annulus_subset_ball _ _ _).trans (hbsub _ (by linarith))))
    (fun y hy => hc.norm_selfDualCurvature_le y (hU (hann4 hy))) end1 end2 (by simp only [hsq]; linarith)
  simp only [hsq] at hCE
  have hann : annulus z a' b' ⊆ annulus z (a' / 4) (4 * b') := annulus_mono (by linarith) (by linarith)
  have hS1 : (∫ y in annulus z a' b', ‖fieldStrength e A y‖ ^ 2) ≤ ∫ y in annulus z (a' / 4) (4 * b'), ‖fieldStrength e A y‖ ^ 2 :=
    setIntegral_mono_of_nonneg_of_subset hGI (fun x _ => by positivity) (measurableSet_annulus _ _ _) hann4 hann
  have hS2 : (∫ y in annulus z a' b', (j 0 y - ‖fieldStrength e A y‖ ^ 2)) ≤ K 0 * b' :=
    (setIntegral_mono_of_nonneg_of_subset (f := fun x => j 0 x - ‖fieldStrength e A x‖ ^ 2) (hIb.sub hGI)
      (fun x hx => sub_nonneg.2 (hGj x (hU hx))) measurableSet_ball
      (ball_subset_ball (by linarith)) (annulus_subset_ball _ _ _)).trans
      (hc.integral_ball_sub_normSq_le z b' hb' (hbsub _ (by linarith)))
  have hA' : annulus z a' b' ⊆ ball z b := (annulus_subset_ball _ _ _).trans (ball_subset_ball (by linarith))
  have hsplit : (∫ y in annulus z a' b', j 0 y) =
      (∫ y in annulus z a' b', ‖fieldStrength e A y‖ ^ 2) + ∫ y in annulus z a' b', (j 0 y - ‖fieldStrength e A y‖ ^ 2) := by
    rw [integral_sub (hIb.mono_set hA') (hGI.mono_set hA')]; ring
  rw [Real.rpow_one, hsplit]
  rw [hd₁, hd₂] at hCE
  have p1 := mul_le_mul_of_nonneg_left ha6 (by positivity : 0 ≤ CE * (C' * K 0 ^ 6))
  have p2 := mul_le_mul_of_nonneg_left hb6 (by positivity : 0 ≤ CE * (C' * K 0 ^ 6))
  have p3 := mul_le_mul_of_nonneg_left hb4 (by positivity : 0 ≤ CE * K 0 ^ 2)
  have p4 : 0 ≤ (2 * CE * C' * K 0 ^ 6 + CE * K 0 ^ 2 + K 0) * (E₁ + E₂) := by positivity
  have p5 : 0 ≤ CE * C' * E₂ := by positivity
  have p6 : 0 ≤ CE * C' * b' := by positivity
  have p7 : 0 ≤ CE * (C' * K 0 ^ 6) * a' ^ 6 := by positivity
  linarith

instance instFactControlNearPuncture [Fact AnnulusCurvatureEnergyBoundByEndCurvature] [Fact SmallEnergyRegularity]
    [Fact JetInequalitiesRestrictLocalLimit] : Fact HoleFillingUnderJetControl := ⟨holeFillingUnderJetControl_holds⟩

end MonopoleEquations
