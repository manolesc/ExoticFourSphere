import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PunctureDecayEstimates

theorem exists_frameBoundedOn_of_isCompact {e : Frame} {O K : Set RealFourSpace} (hO : IsOpen O) (he : e.IsSmoothOn O)
    (hK : IsCompact K) (hKO : K ⊆ O) (k : ℕ) : ∃ C, FrameBoundedOn e K k C := by
  have hcont : ContinuousOn (fun x => ‖(e x).inverse‖ +
      ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖) O := by
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.norm ?_
      intro x hx
      obtain ⟨E, hE⟩ := he.isInvertible x hx
      have h0 := (contDiffAt_map_inverse (n := 0) E).continuousAt
      rw [hE] at h0
      exact (h0.comp (he.contDiffOn.continuousOn.continuousAt (hO.mem_nhds hx))).continuousWithinAt
    · refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((he.contDiffOn.continuousOn_iteratedFDerivWithin (m := j) (WithTop.coe_le_coe.2 le_top)
        hO.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen j hO hx).symm).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKO)
  refine ⟨C, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  have h' := (le_abs_self _).trans h
  have hs : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn : 0 ≤ ‖(e x).inverse‖ := norm_nonneg _
  refine ⟨(by simpa [Frame.coframe] using (by linarith : ‖(e x).inverse‖ ≤ C)), fun j hj => ?_⟩
  have h1 := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j e x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  linarith

theorem exists_norm_iteratedFDeriv_le_of_isCompact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F}
    {O K : Set RealFourSpace} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hK : IsCompact K) (hKO : K ⊆ O)
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ k f x‖) O :=
    ((hf.continuousOn_iteratedFDerivWithin (m := k) (WithTop.coe_le_coe.2 le_top)
      hO.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen k hO hx).symm).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKO)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
  exact h.trans (le_max_left _ _)

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem exists_pos_setIntegral_ball_le {f : RealFourSpace → ℝ} {z : RealFourSpace} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : IntegrableOn f (ball z R)) : ∃ r0 > 0, r0 ≤ R ∧ (∫ y in ball z r0, f y) ≤ ε := by
  have hvol : Tendsto (fun r : ℝ => (volume : Measure RealFourSpace) (ball z r)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 4) * (volume : Measure RealFourSpace) (ball 0 1))
        (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 4)) (𝓝[>] 0) (𝓝 0) := by
        have h3 : Tendsto (fun r : ℝ => r ^ 4) (𝓝[>] 0) (𝓝 0) := by
          have := ((continuous_pow 4).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simpa using this
        simpa using ENNReal.tendsto_ofReal h3
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr measure_ball_lt_top.ne)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Measure.addHaar_ball volume z (le_of_lt hr), finrank_euclideanSpace_fin]
  have hs : Tendsto ((volume.restrict (ball z R)) ∘ fun r => ball z r) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol (fun _ => bot_le) ?_
    intro r
    simp only [Function.comp]
    exact Measure.restrict_apply_le _ _
  have hT := (Integrable.tendsto_setIntegral_nhds_zero (μ := volume.restrict (ball z R)) hf hs)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ y in ball z r, f y ∂(volume.restrict (ball z R))) < ε ∧
      r ∈ Ioo 0 R := Filter.Eventually.and (hT (Iio_mem_nhds hε)) (Ioo_mem_nhdsGT hR)
  obtain ⟨r0, h1, h2⟩ := hev.exists
  refine ⟨r0, h2.1, h2.2.le, ?_⟩
  rw [Measure.restrict_restrict_of_subset (ball_subset_ball h2.2.le)] at h1
  exact h1.le

theorem jetDensityInequalities_restrict {C : ℕ → ℝ → ℝ} {N : ℕ} {e : Frame} {S S' : Set RealFourSpace} {κ : ℝ}
    {j : ℕ → RealFourSpace → ℝ} (h : JetDensityInequalities C N e S κ j) (hS' : IsOpen S') (hsub : S' ⊆ S) :
    JetDensityInequalities C 0 e S' κ j where
  frame_isSmoothOn := ⟨hS', h.frame_isSmoothOn.contDiffOn.mono hsub, fun y hy => h.frame_isSmoothOn.isInvertible y (hsub hy)⟩
  scale_nonneg := h.scale_nonneg
  contDiffOn := fun k => (h.contDiffOn k).mono hsub
  nonneg := fun k x hx => h.nonneg k x (hsub hx)
  frameGradientSq_le := fun k hk x hx => h.frameGradientSq_le k (by omega) x (hsub hx)
  le_frameSumSecondDeriv := fun k hk ε hε x hx t ht hj => h.le_frameSumSecondDeriv k (by omega) ε hε x (hsub hx) t ht hj

theorem exists_le_div_norm_sub_pow_four [Fact SmallEnergyRegularity] {C : ℕ → ℝ → ℝ} {e : Frame} {j : ℕ → RealFourSpace → ℝ} {z : RealFourSpace} {R1 K κ : ℝ}
    (hR1 : 0 < R1) (hfr : FrameBoundedOn e (ball z R1) 2 K) (hB : JetDensityInequalities C 0 e (ball z R1 \ {z}) κ j)
    (hint : IntegrableOn (j 0) (ball z R1)) (hnn : ∀ y, 0 ≤ j 0 y) :
    ∃ r1 > 0, ∃ M, 0 ≤ M ∧ ∀ y, 0 < ‖y - z‖ → ‖y - z‖ ≤ r1 → j 0 y ≤ M / ‖y - z‖ ^ 4 := by
  obtain ⟨ε, C', hε, hC', hreg⟩ := (Fact.out : SmallEnergyRegularity) K C
  obtain ⟨r0, hr0, hr0R, hI⟩ := exists_pos_setIntegral_ball_le hR1 hε hint
  have hκ := hB.scale_nonneg
  refine ⟨min (r0 / 2) 1, by positivity, C' * (κ ^ 6 + 16 * ε), by positivity, ?_⟩
  intro y hy hyr
  set r := ‖y - z‖ with hr
  have hr2 : r ≤ r0 / 2 := hyr.trans (min_le_left _ _)
  have hr1' : r ≤ 1 := hyr.trans (min_le_right _ _)
  have hsub0 : ball y (r / 2) ⊆ ball z r0 := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r0 := by linarith
  have hsub : ball y (r / 2) ⊆ ball z R1 \ {z} := by
    intro x hx
    refine ⟨ball_subset_ball hr0R (hsub0 hx), ?_⟩
    rintro rfl
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hx
    linarith
  have hρ : 0 < r / 2 := by positivity
  have hIy : (∫ x in ball y (r / 2), j 0 x) ≤ ε :=
    (setIntegral_mono_set (hint.mono_set (ball_subset_ball hr0R))
      (Eventually.of_forall fun x => hnn x) hsub0.eventuallyLE).trans hI
  have hI0 : 0 ≤ ∫ x in ball y (r / 2), j 0 x := setIntegral_nonneg measurableSet_ball fun x _ => hnn x
  have h := hreg e j y (r / 2) κ hρ (by linarith)
    (fun x hx => hfr x (ball_subset_ball hr0R (hsub0 hx)))
    (jetDensityInequalities_restrict hB isOpen_ball hsub) (hint.mono_set (hsub.trans sdiff_subset)) hIy
  set I := ∫ x in ball y (r / 2), j 0 x
  rw [le_div_iff₀ (pow_pos hy 4)]
  have hp : (r / 2) ^ 2 * r ^ 4 ≤ 1 := by
    have : (r / 2) ^ 2 ≤ 1 := pow_le_one₀ hρ.le (by linarith)
    have : r ^ 4 ≤ 1 := pow_le_one₀ hy.le hr1'
    nlinarith [pow_nonneg hy.le 4, pow_nonneg hρ.le 2]
  have heq : C' * (κ ^ 6 * (r / 2) ^ 2 + I / (r / 2) ^ 4) * r ^ 4 =
      C' * (κ ^ 6 * ((r / 2) ^ 2 * r ^ 4) + 16 * I) := by
    field_simp
    ring
  calc j 0 y * r ^ 4 ≤ C' * (κ ^ 6 * (r / 2) ^ 2 + I / (r / 2) ^ 4) * r ^ 4 :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = C' * (κ ^ 6 * ((r / 2) ^ 2 * r ^ 4) + 16 * I) := heq
    _ ≤ C' * (κ ^ 6 + 16 * ε) := by
        have : κ ^ 6 * ((r / 2) ^ 2 * r ^ 4) ≤ κ ^ 6 := by
          have := pow_nonneg hκ 6; nlinarith
        gcongr

end PunctureDecayEstimates
end MonopoleEquations
