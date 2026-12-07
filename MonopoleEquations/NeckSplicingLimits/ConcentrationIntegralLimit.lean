import MonopoleEquations.NeckSplicingLimits.WeightedIntegralSumEstimate
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeMeasureConvergence

lemma tendsto_volume_ball_zero (x : RealFourSpace) :
    Tendsto (fun r => volume (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 4)) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 4).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using ENNReal.tendsto_ofReal this
  have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 4) * volume (ball (0 : RealFourSpace) 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr measure_ball_lt_top.ne)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_realFourSpace]

lemma exists_pos_radius_disjoint_balls_small {J : Type} (C : Finset J) (a : J → RealFourSpace) (ha : InjOn a C) (φ : RealFourSpace → ℝ) (hφ : Continuous φ)
    (g₀ : RealFourSpace → ℝ) (hg₀ : Integrable g₀) (τ : ℝ) (hτ : 0 < τ) :
    ∃ r > 0, (∀ c ∈ C, ∀ y ∈ ball (a c) r, |φ y - φ (a c)| ≤ τ) ∧
      (∀ c ∈ C, (∫ y in ball (a c) r, |g₀ y|) ≤ τ) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (ball (a c) r) (ball (a d) r)) := by
  have e1 : ∀ c ∈ C, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ ball (a c) r, |φ y - φ (a c)| ≤ τ := by
    intro c _
    obtain ⟨δ, hδ, hh⟩ := Metric.continuous_iff.1 hφ (a c) τ hτ
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr y hy
    have := hh y (lt_trans (mem_ball.1 hy) hr)
    rw [Real.dist_eq] at this
    exact this.le
  have e2 : ∀ c ∈ C, ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ y in ball (a c) r, |g₀ y|) ≤ τ := by
    intro c _
    have := hg₀.abs.tendsto_setIntegral_nhds_zero (s := fun r => ball (a c) r) (tendsto_volume_ball_zero (a c))
    exact ((tendsto_order.1 this).2 τ hτ).mono fun r hr => hr.le
  have e3 : ∀ c ∈ C, ∀ d ∈ C, ∀ᶠ r in 𝓝[>] (0 : ℝ), c ≠ d → Disjoint (ball (a c) r) (ball (a d) r) := by
    intro c hc d hd
    by_cases hcd : c = d
    · exact Eventually.of_forall fun _ h => (h hcd).elim
    have hpos : 0 < dist (a c) (a d) := dist_pos.2 (fun h => hcd (ha hc hd h))
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hpos))] with r hr _
    exact ball_disjoint_ball (by linarith)
  have E1 := (eventually_all_finset C).2 e1
  have E2 := (eventually_all_finset C).2 e2
  have E3 := (eventually_all_finset C).2 fun c hc => (eventually_all_finset C).2 (e3 c hc)
  have E0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr0, h1, h2, h3⟩ := (E0.and (E1.and (E2.and E3))).exists
  exact ⟨r, hr0, h1, h2, h3⟩

theorem tendsto_integral_mul_of_concentration {ι J : Type} {l : Filter ι} (C : Finset J) (a : J → RealFourSpace) (ha : InjOn a C)
    (g : ι → RealFourSpace → ℝ) (g₀ : RealFourSpace → ℝ) (M : J → ℝ) (B : ℝ) (φ : RealFourSpace → ℝ)
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) (hg₀ : Integrable g₀)
    (H1 : ∀ K ⊆ (a '' C)ᶜ, IsCompact K → TendstoUniformlyOn g g₀ l K)
    (H2 : ∀ c ∈ C, ∀ η > 0, ∀ r > 0, ∃ s > 0, ∀ᶠ n in l, ∃ S : Set RealFourSpace, MeasurableSet S ∧
      ball (a c) s ⊆ S ∧ S ⊆ ball (a c) r ∧ |(∫ y in S, g n y) - M c| ≤ η ∧ (∫ y in S, |g n y|) ≤ B)
    (H3 : ∀ R, ∀ᶠ n in l, IntegrableOn (g n) (closedBall 0 R)) :
    Tendsto (fun n => ∫ y, φ y * g n y) l (𝓝 ((∫ y, φ y * g₀ y) + ∑ c ∈ C, M c * φ (a c))) := by
  obtain ⟨Φ0, hΦ0⟩ := hφ.bounded_above_of_compact_support hφs
  set Φ := max Φ0 1 with hΦdef
  have hΦ : 0 < Φ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hφb : ∀ y, |φ y| ≤ Φ := fun y => (hΦ0 y).trans (le_max_left _ _)
  have hφg : Integrable (fun y => φ y * g₀ y) :=
    hg₀.bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall fun y => hφb y)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set N : ℝ := (C.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set D := N * (|B| + 2 * Φ) + 1 with hD
  have hD0 : 0 < D := by positivity
  set τ := ε / (2 * D) with hτdef
  have hτ : 0 < τ := by positivity
  obtain ⟨r, hr, hr1, hr2, hr3⟩ := exists_pos_radius_disjoint_balls_small C a ha φ hφ g₀ hg₀ τ hτ
  have hH2 := fun c hc => H2 c hc τ hτ r hr
  choose! s hs0 hsev using hH2
  set K := tsupport φ \ ⋃ c ∈ C, ball (a c) (s c) with hKdef
  have hK : IsCompact K := IsCompact.diff hφs (isOpen_biUnion fun c _ => isOpen_ball)
  have hKa : K ⊆ (a '' C)ᶜ := by
    rintro y ⟨_, hy2⟩ ⟨c, hc, rfl⟩
    exact hy2 (mem_biUnion hc (mem_ball_self (hs0 c hc)))
  set m := (volume K).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  set τ' := τ / (Φ * (m + 1)) with hτ'def
  have hτ' : 0 < τ' := by positivity
  have hU := (Metric.tendstoUniformlyOn_iff.1 (H1 K hKa hK)) τ' hτ'
  obtain ⟨R₀, hR₀⟩ := hφs.isBounded.subset_closedBall 0
  have hI0 := H3 R₀
  have hI1 : ∀ᶠ n in l, ∀ c ∈ C, IntegrableOn (g n) (closedBall 0 (‖a c‖ + r)) :=
    (eventually_all_finset C).2 fun c _ => H3 _
  have hS := (eventually_all_finset C).2 hsev
  filter_upwards [hU, hI0, hI1, hS] with n hUn hI0n hI1n hSn
  choose! S hmeasS hS1 hS2 hS3 hS4 using hSn
  have hG : Integrable (fun y => φ y * g n y) := by
    have : IntegrableOn (fun y => φ y * g n y) (closedBall 0 R₀) :=
      IntegrableOn.continuousOn_mul hφ.continuousOn hI0n (isCompact_closedBall _ _)
    refine this.integrable_of_forall_notMem_eq_zero fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hR₀ h)), zero_mul]
  have hGS : ∀ c ∈ C, IntegrableOn (g n) (S c) := by
    intro c hc
    refine (hI1n c hc).mono_set fun y hy => ?_
    have h1 := mem_ball.1 (hS2 c hc hy)
    rw [mem_closedBall_zero_iff]
    rw [dist_eq_norm] at h1
    have := norm_le_norm_sub_add y (a c)
    linarith
  have hSd : Set.Pairwise (↑C) (fun c d => Disjoint (S c) (S d)) :=
    fun c hc d hd hcd => (hr3 c hc d hd hcd).mono (hS2 c hc) (hS2 d hd)
  have h5 : ∀ c ∈ C, |∫ y in S c, φ y * g₀ y| ≤ Φ * τ := by
    intro c hc
    have i1 : Integrable (fun y => Φ * |g₀ y|) := hg₀.abs.const_mul Φ
    have := norm_integral_le_of_norm_le (μ := volume.restrict (S c)) (f := fun y => φ y * g₀ y)
      i1.integrableOn (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hφb y) (abs_nonneg _))
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have := setIntegral_mono_set i1.integrableOn
      (Eventually.of_forall fun y => by positivity) (hS2 c hc).eventuallyLE
    refine this.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hr2 c hc) hΦ.le
  have h4 : |∫ y in (⋃ c ∈ C, S c)ᶜ, (φ y * g n y - φ y * g₀ y)| ≤ τ := by
    have iK : Integrable (K.indicator fun _ => Φ * τ') :=
      (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
    have := norm_integral_le_of_norm_le (μ := volume.restrict (⋃ c ∈ C, S c)ᶜ)
      (f := fun y => φ y * g n y - φ y * g₀ y) iK.integrableOn
      ((ae_restrict_iff' (Finset.measurableSet_biUnion C hmeasS).compl).2 (Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]
        by_cases hyt : y ∈ tsupport φ
        · have hyK : y ∈ K := by
            refine ⟨hyt, fun h => hy ?_⟩
            obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 h
            exact mem_iUnion₂.2 ⟨c, hc, hS1 c hc hyc⟩
          rw [indicator_of_mem hyK, show φ y * g n y - φ y * g₀ y = φ y * (g n y - g₀ y) by ring, abs_mul]
          have h1 := hUn y hyK
          rw [Real.dist_eq, abs_sub_comm] at h1
          exact mul_le_mul (hφb y) h1.le (abs_nonneg _) hΦ.le
        · rw [image_eq_zero_of_notMem_tsupport hyt]
          simp only [zero_mul, sub_self, abs_zero]
          exact indicator_nonneg (fun _ _ => by positivity) _))
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    refine (setIntegral_le_integral iK (Eventually.of_forall fun _ =>
      indicator_nonneg (fun _ _ => by positivity) _)).trans ?_
    rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul]
    change m * (Φ * τ') ≤ τ
    rw [hτ'def, show Φ * (τ / (Φ * (m + 1))) = τ / (m + 1) by field_simp, mul_div_assoc',
      div_le_iff₀ (by positivity)]
    nlinarith
  have key := abs_integral_mul_sub_sum_le C a S φ (g n) g₀ M Φ τ B τ (Φ * τ) hτ.le hφb hmeasS hSd hG hφg hGS
    (fun c hc y hy => hr1 c hc y (hS2 c hc hy)) hS3 hS4 h4 h5
  rw [Real.dist_eq]
  refine lt_of_le_of_lt key ?_
  have hB : τ * B ≤ τ * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hτ.le
  have h2D : τ * D = ε / 2 := by rw [hτdef]; field_simp
  have : (C.card : ℝ) * (τ * B + Φ * τ + Φ * τ) + τ ≤ τ * D := by
    rw [hD, ← hN]; nlinarith
  linarith

end BubbleTreeMeasureConvergence
end MonopoleEquations
