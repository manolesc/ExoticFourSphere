import MonopoleEquations.NeckSplicingLimits.NeckTransitionShellBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
open NeckTransitionShellBounds

theorem neckGaugeCoordinateChange [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] : NeckGaugeCoordinateChange := by
  intro r s ι l A A₂ z z' z₂ z₂' lam ρ L L' L₂ L₂' M M' g g' g₂ g₂' G h t ι₀ χ O U U₂ W₂ x₀ att₂
    hND hι₀ hE hO hx₀ hU hχm hχ hinv hh hz₂ hev hG ht hin hout
  obtain ⟨θ, hθ, hND⟩ := hND
  obtain ⟨τ, hτ, c, C, hc, hc1, hC1, hball, hχb⟩ := exists_ball_norm_sub_bounds_of_fderiv_isInvertible hO hx₀ hχ hinv
  obtain ⟨a₁, b₁, ha₁, ha₁1, hb₁, hL₂⟩ := exists_norm_bounds_of_tendsto_isInvertible hE.tendsto_linear_isInvertible.1 hE.tendsto_linear_isInvertible.2.1
  obtain ⟨a₂, b₂, ha₂, ha₂1, hb₂, hL₂'⟩ := exists_norm_bounds_of_tendsto_isInvertible hE.tendsto_linear_isInvertible.2.2.1 hE.tendsto_linear_isInvertible.2.2.2
  obtain ⟨δ₁, hδ₁, hout⟩ := hout
  obtain ⟨yA, hyA, hzA⟩ := hE.exists_tendsto_center
  have hC : 0 < C := by linarith
  have hcC : c ≤ C := by linarith
  refine ⟨θ, hθ, fun η hη Λ hΛ R₀ δ₀ hδ₀ => ?_⟩
  obtain ⟨εt, hεt, htc⟩ := Metric.continuousAt_iff.1 ht (η / 4) (by positivity)
  set η' := η * c / (4 * C) with hη'd
  have hη'0 : 0 < η' := by positivity
  have hη'2 : 2 * C * η' ≤ η * c := by
    rw [hη'd]; field_simp; nlinarith
  have hη'1 : η' ≤ η / 4 := by
    rw [hη'd, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set Λ' := Λ * C / c with hΛ'd
  have hΛ'Λ : Λ ≤ Λ' := by rw [hΛ'd, le_div_iff₀ hc]; nlinarith
  have hΛ' : 1 ≤ Λ' := hΛ.trans hΛ'Λ
  set m := min δ₀ (min (τ / 4) (min (a₂ * δ₁ / 4) (a₂ * εt / 4))) with hmd
  have hm : 0 < m := by positivity
  obtain ⟨R, hR, δ, ⟨hδ, hδm⟩, hev2⟩ := hND η' hη'0 Λ' hΛ' (max (c * R₀) 1) (C * m) (by positivity)
  have hR1 : 1 ≤ R := le_of_max_le_right hR
  have hR0 : c * R₀ ≤ R := le_of_max_le_left hR
  set R₂ := R / c with hR₂d
  set δ₂ := δ / C with hδ₂d
  have hR₂ : 0 < R₂ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  have hδ₂m : δ₂ ≤ m := by rw [hδ₂d, div_le_iff₀ hC]; linarith
  have hm1 : m ≤ δ₀ := min_le_left _ _
  have hm2 : m ≤ τ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ a₂ * δ₁ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm4 : m ≤ a₂ * εt / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R₂, ?_, δ₂, ⟨hδ₂, hδ₂m.trans hm1⟩, ?_⟩
  · show R₀ ≤ R / c
    rw [le_div_iff₀ hc]; linarith
  set Q := {y : RealFourSpace | R₂ / (2 * b₁) ≤ ‖y - 0‖ ∧ ‖y - 0‖ ≤ 2 * Λ * R₂ / a₁} with hQd
  set Q2 := {y : RealFourSpace | R₂ / (4 * b₁) ≤ ‖y - 0‖ ∧ ‖y - 0‖ ≤ 4 * Λ * R₂ / a₁} with hQ2d
  have hQ2c : ContinuousOn G Q2 := hG.mono fun y hy => by
    have : 0 < ‖y - 0‖ := lt_of_lt_of_le (by positivity) hy.1
    simp only [sub_zero, norm_pos_iff] at this
    exact this
  obtain ⟨εG, hεG, hGu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_setOf_norm_sub_mem_Icc 0 _ _).uniformContinuousOn_of_continuous hQ2c) (η / 2) (by positivity)
  set ηi := min (εG / 2) (R₂ / (4 * b₁)) with hηid
  have hηi : 0 < ηi := by positivity
  have hin' := hin Q (isCompact_setOf_norm_sub_mem_Icc 0 _ _) ηi hηi
  set Qo := {y : RealFourSpace | δ₂ / (2 * Λ * b₂) ≤ ‖y - att₂‖ ∧ ‖y - att₂‖ ≤ 2 * δ₂ / a₂} with hQod
  have hQo : Qo ⊆ ball att₂ δ₁ \ {att₂} := by
    intro y hy
    have h1 : 0 < ‖y - att₂‖ := lt_of_lt_of_le (by positivity) hy.1
    have h2 : 2 * δ₂ / a₂ < δ₁ := by rw [div_lt_iff₀ ha₂]; nlinarith
    refine ⟨by rw [mem_ball, dist_eq_norm]; linarith [hy.2], fun hy' => ?_⟩
    rw [mem_singleton_iff] at hy'
    rw [hy', sub_self, norm_zero] at h1
    exact lt_irrefl _ h1
  have hout' := hout Qo hQo (isCompact_setOf_norm_sub_mem_Icc _ _ _) (η / 4) (by positivity)
  have e2 := hE.tendsto_scale_ratio_zero.eventually (gt_mem_nhds (show (0:ℝ) < τ / (4 * (Λ * R₂)) by positivity))
  have e3 := hz₂.eventually (ball_mem_nhds x₀ (half_pos hτ))
  have e4 := hyA.eventually (ball_mem_nhds att₂ (show 0 < δ₂ / (2 * Λ * b₂) by positivity))
  filter_upwards [hE.eventually_scale_pos, e2, e3, e4, hzA, hev, hL₂, hL₂', hev2, hin', hout'] with n ⟨hlam, hρ, hρ1⟩
    hrat hzn hyn hzAn ⟨hχz, hAU, hA₂⟩ hL₂n hL₂'n hold hinn houtn
  obtain ⟨σ, hσ, hσb, hσi, hσo⟩ := hold
  have hz₂B : z₂ n ∈ ball x₀ τ := ball_subset_ball (by linarith) hzn
  have hnear : ∀ x, ‖x - z₂ n‖ < τ / 2 → x ∈ ball x₀ τ := by
    intro x hx
    rw [dist_eq_norm] at hzn
    rw [mem_ball, dist_eq_norm]
    calc ‖x - x₀‖ = ‖(x - z₂ n) + (z₂ n - x₀)‖ := by congr 1; abel
      _ ≤ ‖x - z₂ n‖ + ‖z₂ n - x₀‖ := norm_add_le _ _
      _ < τ / 2 + τ / 2 := add_lt_add hx hzn
      _ = τ := by ring
  have hbl : ∀ x ∈ ball x₀ τ, c * ‖x - z₂ n‖ ≤ ‖χ x - z n‖ ∧ ‖χ x - z n‖ ≤ C * ‖x - z₂ n‖ := by
    intro x hx; rw [← hχz]; exact (hχb x hx).2 _ hz₂B
  have hδ₂ρ : δ₂ * ρ n ≤ τ / 4 := by nlinarith
  have hVnB : annulus (z₂ n) (R₂ * lam n) (δ₂ * ρ n) ⊆ ball x₀ τ := fun x hx =>
    hnear x (by linarith [(mem_annulus.1 hx).2])
  have hVnO : annulus (z₂ n) (R₂ * lam n) (δ₂ * ρ n) ⊆ O := hVnB.trans hball
  have hmap : MapsTo χ (annulus (z₂ n) (R₂ * lam n) (δ₂ * ρ n)) (annulus (z n) (R * lam n) (δ * ρ n) ∩ U) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_annulus.1 hx
    obtain ⟨h3, h4⟩ := hbl x (hVnB hx)
    refine ⟨mem_annulus.2 ⟨?_, ?_⟩, hχm (hVnO hx)⟩
    · calc R * lam n = c * (R₂ * lam n) := by rw [hR₂d]; field_simp
        _ < c * ‖x - z₂ n‖ := by gcongr
        _ ≤ _ := h3
    · calc ‖χ x - z n‖ ≤ C * ‖x - z₂ n‖ := h4
        _ < C * (δ₂ * ρ n) := by gcongr
        _ = δ * ρ n := by rw [hδ₂d]; field_simp
  have hσV : IsSmoothUnitaryOn σ (annulus (z n) (R * lam n) (δ * ρ n) ∩ U) := isSmoothUnitaryOn_mono hσ inter_subset_left
  have hhV : IsSmoothUnitaryOn h (annulus (z₂ n) (R₂ * lam n) (δ₂ * ρ n)) := isSmoothUnitaryOn_mono hh hVnO
  have hχV : ContDiffOn ℝ ∞ χ (annulus (z₂ n) (R₂ * lam n) (δ₂ * ρ n)) := hχ.mono hVnO
  refine ⟨fun x => σ (χ x) * star (h x), isSmoothUnitaryOn_comp_mul_star hσV hhV hχV hmap, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_annulus.1 hx
    obtain ⟨h3, h4⟩ := hbl x (hVnB hx)
    rw [gaugeTransform_comp_mul_star_eq_pullbackPotential (isOpen_annulus _ _ _) ((isOpen_annulus _ _ _).inter hU) hχV hmap (hAU.mono inter_subset_right)
      hσV hhV (hA₂.mono hVnO) x hx]
    have hB := hσb (χ x) (hmap hx).1
    have hD : 0 < ‖x - z₂ n‖ := lt_trans (by positivity) h1
    exact le_neckWeight_div_of_rescale hθ hc hcC (by linarith) hδ hlam hρ hD h3 h4 hη'0.le hη'2 (norm_nonneg _)
      ((hχb x (hVnB hx)).1) (norm_nonneg _) hB (norm_pullbackPotential_le _ _ _ _)
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_annulus.1 hy
    set X := affineRescale (z₂ n) (lam n) (L₂ n) y with hXd
    have hXz : ‖X - z₂ n‖ = lam n * ‖L₂ n y‖ := by
      rw [hXd]; simp only [affineRescale, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    rw [hXz] at h1 h2
    obtain ⟨hl1, hl2⟩ := hL₂n y
    have hLy1 : R₂ < ‖L₂ n y‖ := lt_of_mul_lt_mul_comm hlam h1
    have hLy2 : ‖L₂ n y‖ < Λ * R₂ := lt_mul_of_mul_lt_mul_mul hlam h2
    have hyS := innerShell_bounds_of_comparable hR₂ ha₁ hb₁ hl1 hl2 hLy1 hLy2 (norm_nonneg y)
    have hyQ : y ∈ Q := by
      simp only [hQd, mem_setOf_eq, sub_zero]; exact hyS
    obtain ⟨y', hy'y, hy'eq, hg₂⟩ := hinn y hyQ
    have hl := lt_of_div_lt_of_le_one hlam hρ hρ1 hrat
    rw [lt_div_iff₀ (by positivity)] at hl
    have hm2 := mul_lt_mul_of_pos_left hLy2 hlam
    have hXB : X ∈ ball x₀ τ := hnear X (by rw [hXz]; linarith)
    obtain ⟨h3, h4⟩ := hbl X hXB
    have hχX : affineRescale (z n) (lam n) (L n) y' ∈ annulus (z n) (R * lam n) (Λ' * R * lam n) := by
      rw [hy'eq]; refine mem_annulus.2 ⟨?_, ?_⟩
      · calc R * lam n = c * (R₂ * lam n) := by rw [hR₂d]; field_simp
          _ < c * ‖X - z₂ n‖ := by rw [hXz]; gcongr
          _ ≤ _ := h3
      · calc ‖χ X - z n‖ ≤ C * ‖X - z₂ n‖ := h4
          _ < C * (Λ * R₂ * lam n) := by rw [hXz]; gcongr
          _ = Λ' * R * lam n := by rw [hR₂d, hΛ'd]; field_simp
    have hold := hσi y' hχX
    rw [hy'eq] at hold
    show ‖g₂ n y * star (σ (χ X) * star (h X)) - G y‖ ≤ η
    rw [hg₂, mul_star_mul_star_cancel_of_mem_unitary (hh.mem_unitary X (hball hXB))]
    have hηR : ‖y' - y‖ ≤ R₂ / (4 * b₁) := hy'y.trans (min_le_right _ _)
    have hηG : ‖y' - y‖ < εG := by
      have := hy'y.trans (min_le_left _ _); linarith
    have n1 := norm_sub_norm_le y' y
    have n2 := norm_sub_norm_le y y'
    rw [norm_sub_rev y y'] at n2
    have hS2 := innerShell_bounds_of_near hR₂ ha₁ ha₁1 hb₁ hΛ hyS hηR n1 n2
    have hy'Q2 : y' ∈ Q2 := by
      simp only [hQ2d, mem_setOf_eq, sub_zero]; exact hS2.1
    have hyQ2 : y ∈ Q2 := by
      simp only [hQ2d, mem_setOf_eq, sub_zero]; exact hS2.2
    have hGd := hGu y' hy'Q2 y hyQ2 (by rw [dist_eq_norm]; exact hηG)
    rw [dist_eq_norm] at hGd
    calc ‖g n y' * star (σ (χ X)) - G y‖ ≤ ‖g n y' * star (σ (χ X)) - G y'‖ + ‖G y' - G y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η' + η / 2 := add_le_add hold hGd.le
      _ ≤ η := by linarith
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_annulus.1 hy
    set X := affineRescale (z₂' n) (ρ n) (L₂' n) y with hXd
    have hXz : ‖X - z₂ n‖ = ρ n * ‖L₂' n (y - yA n)‖ := by
      rw [hXd, hzAn]
      simp only [affineRescale, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ]
    rw [hXz] at h1 h2
    obtain ⟨hl1, hl2⟩ := hL₂'n (y - yA n)
    have hLy1 : δ₂ / Λ < ‖L₂' n (y - yA n)‖ := by
      have e : δ₂ * ρ n / Λ = ρ n * (δ₂ / Λ) := by ring
      rw [e] at h1; exact lt_of_mul_lt_mul_left h1 hρ.le
    have hLy2 : ‖L₂' n (y - yA n)‖ < δ₂ := by
      have e : δ₂ * ρ n = ρ n * δ₂ := by ring
      rw [e] at h2; exact lt_of_mul_lt_mul_left h2 hρ.le
    rw [dist_eq_norm] at hyn
    have w1 := norm_sub_norm_le (y - yA n) (att₂ - yA n)
    have w2 := norm_add_le (y - yA n) (yA n - att₂)
    rw [sub_sub_sub_cancel_right, norm_sub_rev att₂] at w1
    rw [sub_add_sub_cancel] at w2
    have hS := outerShell_bounds hδ₂ ha₂ ha₂1 hb₂ hΛ _ hl1 hl2 hLy1 hLy2 rfl (by linarith) (by linarith)
    have hyQo : y ∈ Qo := by simp only [hQod, mem_setOf_eq]; exact hS
    obtain ⟨y', hy'eq, hg'u, hg₂'u, hclose⟩ := houtn y hyQo
    have hXB : X ∈ ball x₀ τ := hnear X (by
      rw [hXz]
      have := mul_lt_mul_of_pos_left hLy2 hρ
      have e : ρ n * δ₂ = δ₂ * ρ n := mul_comm _ _
      linarith)
    obtain ⟨h3, h4⟩ := hbl X hXB
    have hχX : affineRescale (z' n) (ρ n) (L' n) y' ∈ annulus (z n) (δ * ρ n / Λ') (δ * ρ n) := by
      rw [hy'eq]; refine mem_annulus.2 ⟨?_, ?_⟩
      · calc δ * ρ n / Λ' = c * (δ₂ * ρ n / Λ) := by rw [hΛ'd, hδ₂d]; field_simp
          _ < c * ‖X - z₂ n‖ := by rw [hXz]; gcongr
          _ ≤ _ := h3
      · calc ‖χ X - z n‖ ≤ C * ‖X - z₂ n‖ := h4
          _ < C * (δ₂ * ρ n) := by rw [hXz]; gcongr
          _ = δ * ρ n := by rw [hδ₂d]; field_simp
    have hold := hσo y' hχX
    rw [hy'eq] at hold
    have hty : ‖t y - t att₂‖ ≤ η / 4 := by
      have hlt : dist y att₂ < εt := by
        rw [dist_eq_norm]
        have : 2 * δ₂ / a₂ < εt := by
          rw [div_lt_iff₀ ha₂]; have := mul_pos ha₂ hεt; linarith
        linarith [hS.2]
      have := htc hlt
      rw [dist_eq_norm] at this; exact this.le
    show ‖σ (χ X) * star (h X) * star (g₂' n y) - star (star (t att₂) * ι₀)‖ ≤ η
    rw [mul_star_mul_star_eq_of_mem_unitary hg'u]
    have hbu : g' n y' * star (h X) * star (g₂' n y) ∈ unitary (GaugeAmbientAlgebra r s) :=
      mul_mem (mul_mem hg'u (Unitary.star_mem (hh.mem_unitary X (hball hXB)))) (Unitary.star_mem hg₂'u)
    refine (norm_mul_sub_star_le_of_mem_unitary hbu hι₀).trans ?_
    have hb : ‖g' n y' * star (h X) * star (g₂' n y) - t att₂‖ ≤ η / 4 + η / 4 :=
      (norm_sub_le_norm_sub_add_norm_sub _ (t y) _).trans (add_le_add hclose hty)
    linarith

instance instFactNeckGaugeCoordinateChange [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] : Fact NeckGaugeCoordinateChange :=
  ⟨neckGaugeCoordinateChange⟩

end MonopoleEquations
