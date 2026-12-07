import MonopoleEquations.BubblingCompactness.FlatSecondDerivTraceOfNormSq
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FlatSecondDerivTraceRadial

theorem natCast_le_top (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem two_le_top : (2 : WithTop ℕ∞) ≤ ∞ := by
  have h := natCast_le_top 2
  exact_mod_cast h

theorem sq_norm_rpow_neg_half_eq_inv_norm (y : RealFourSpace) : (‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖y‖⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
  norm_num [Real.rpow_neg_one]

theorem flat_divCovariantDeriv_inv_norm_neg [Fact ScalarIdentities] [Fact LocalMaxAndSecondDerivInCoordinates] {x : RealFourSpace} (hx : x ≠ 0) :
    divCovariantDeriv Frame.flat (0 : Connection ℝ) (fun y : RealFourSpace => (‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) x < 0 := by
  have ht : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hF : ContDiffAt ℝ 2 (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (‖x‖ ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne ht.ne'
  have h := (Fact.out : ScalarIdentities).traceSecondCovariantDeriv_comp (e := Frame.flat) (U := univ)
    (f := fun y : RealFourSpace => ‖y‖ ^ 2) (F := fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
    (Frame.isSmoothOn_flat isOpen_univ) (contDiff_norm_sq ℝ).contDiffOn x (mem_univ x) hF
  rw [h, flat_divCovariantDeriv_norm_sq, sq_norm_flat_covariantDeriv_norm_sq, Real.deriv_rpow_const', deriv_const_mul_field']
  beta_reduce
  rw [Real.deriv_rpow_const]
  set t := ‖x‖ ^ 2 with ht_def
  set a := t ^ (-(1 / 2 : ℝ) - 1 - 1) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have h1 : t ^ (-(1 / 2 : ℝ) - 1) = a * t := by
    rw [ha_def, ← Real.rpow_add_one ht.ne']
    congr 1; ring
  rw [h1]
  nlinarith [mul_pos ha ht]

end FlatSecondDerivTraceRadial

open FlatSecondDerivTraceRadial in
theorem decayingSubharmonicSectionVanishes : DecayingSubharmonicSectionVanishes := by
  intro W _ _ _ Γ u hΓ hu hsub hb hinf y0 hy0
  by_contra hne
  have hopen : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  set f : RealFourSpace → ℝ := fun y => ‖u y‖ ^ 2 with hf_def
  set g : RealFourSpace → ℝ := fun y => (‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) with hg_def
  have hg_eq : ∀ y, g y = ‖y‖⁻¹ := sq_norm_rpow_neg_half_eq_inv_norm
  have hfC : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 f y := fun y hy =>
    (contDiff_norm_sq ℝ).contDiffAt.comp y
      ((hu.contDiffAt (hopen.mem_nhds hy)).of_le two_le_top)
  have hgC : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 g y := fun y hy =>
    (Real.contDiffAt_rpow_const_of_ne (pow_pos (norm_pos_iff.2 hy) 2).ne').comp y
      (contDiff_norm_sq ℝ).contDiffAt
  have hlapf : ∀ y, y ≠ 0 → 0 ≤ divCovariantDeriv Frame.flat (0 : Connection ℝ) f y := fun y hy => by
    rw [(Fact.out : ScalarIdentities).traceSecondCovariantDeriv_normSq (Frame.isSmoothOn_flat hopen) hΓ hu y hy]
    have := hsub y hy
    positivity
  have hlapg : ∀ y, y ≠ 0 → divCovariantDeriv Frame.flat (0 : Connection ℝ) g y < 0 := fun y hy => flat_divCovariantDeriv_inv_norm_neg hy
  obtain ⟨C, hC⟩ := hb
  set B := max C 0 with hB_def
  have hfB : ∀ y, y ≠ 0 → ‖y‖ < 1 → f y ≤ B ^ 2 := fun y hy h1 =>
    pow_le_pow_left₀ (norm_nonneg _) ((hC y hy h1).trans (le_max_left _ _)) 2
  set a := f y0 with ha_def
  have ha : 0 < a := pow_pos (norm_pos_iff.2 hne) 2
  have hy0n : 0 < ‖y0‖ := norm_pos_iff.2 hy0
  set ε := a * ‖y0‖ / 2 with hε_def
  have hε : 0 < ε := by positivity
  set F : RealFourSpace → ℝ := fun y => f y - ε * g y with hF_def
  have hFy0 : F y0 = a / 2 := by
    have : ε * g y0 = a / 2 := by
      rw [hg_eq, hε_def]; field_simp
    show f y0 - ε * g y0 = a / 2
    linarith
  have hFle : ∀ y, F y ≤ f y := fun y => by
    show f y - ε * g y ≤ f y
    have : 0 ≤ g y := by rw [hg_eq]; positivity
    nlinarith
  have hfinf : Tendsto f (cocompact RealFourSpace) (𝓝 0) := by
    have : Tendsto (fun y => ‖u y‖ ^ 2) (cocompact RealFourSpace) (𝓝 (‖(0 : W)‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto (0 : W)).comp hinf
    rw [norm_zero, zero_pow two_ne_zero] at this
    exact this
  obtain ⟨R, hR⟩ : ∃ R, ∀ y : RealFourSpace, R ≤ ‖y‖ → f y < a / 2 := by
    have h := hfinf.eventually (gt_mem_nhds (half_pos ha))
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop] at h
    obtain ⟨R, hR⟩ := h
    exact ⟨R, fun y hy => hR _ hy y rfl⟩
  set r := min ‖y0‖ (min (1 / 2) (ε / (B ^ 2 + 1))) with hr_def
  have hr : 0 < r := lt_min hy0n (lt_min (by norm_num) (by positivity))
  have hsmall : ∀ y, y ≠ 0 → ‖y‖ < r → F y < 0 := by
    intro y hy hyr
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : ‖y‖ < 1 :=
      (hyr.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (by norm_num)
    have h2 : ‖y‖ < ε / (B ^ 2 + 1) := hyr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : B ^ 2 + 1 < ε * ‖y‖⁻¹ := by
      rw [lt_div_iff₀ (by positivity)] at h2
      rw [← div_eq_mul_inv, lt_div_iff₀ hyn]; linarith
    have := hfB y hy h1
    show f y - ε * g y < 0
    rw [hg_eq]; linarith
  set R' := max R ‖y0‖ + 1 with hR'_def
  set K := closedBall (0 : RealFourSpace) R' ∩ {y | r ≤ ‖y‖} with hK_def
  have hK : IsCompact K := (isCompact_closedBall 0 R').inter_right (isClosed_le continuous_const continuous_norm)
  have hK0 : ∀ y ∈ K, y ≠ 0 := fun y hy h => by
    have := hy.2
    simp only [mem_ofPred_eq, h, norm_zero] at this
    linarith
  have hy0K : y0 ∈ K := ⟨by rw [mem_closedBall, dist_zero_right]; linarith [le_max_right R ‖y0‖],
    show r ≤ ‖y0‖ from min_le_left _ _⟩
  have hFC : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 F y := fun y hy =>
    (hfC y hy).sub (contDiffAt_const.mul (hgC y hy))
  have hFcont : ContinuousOn F K := fun y hy =>
    (hFC y (hK0 y hy)).continuousAt.continuousWithinAt
  obtain ⟨y1, hy1K, hmax⟩ := hK.exists_isMaxOn ⟨y0, hy0K⟩ hFcont
  have hF1 : a / 2 ≤ F y1 := hFy0 ▸ hmax hy0K
  have hglob : ∀ y, y ≠ 0 → F y ≤ F y1 := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact hmax hyK
    · simp only [hK_def, mem_inter_iff, mem_closedBall, dist_zero_right, mem_ofPred_eq, not_and_or,
        not_le] at hyK
      rcases hyK with h | h
      · have := hR y (by linarith [le_max_left R ‖y0‖]); linarith [hFle y]
      · have := hsmall y hy h; linarith
  have hy1 : y1 ≠ 0 := hK0 y1 hy1K
  have hloc : IsLocalMax F y1 := Filter.eventually_of_mem (hopen.mem_nhds hy1) fun y hy => hglob y hy
  have hmx := ((Fact.out : LocalMaxAndSecondDerivInCoordinates).covariantDeriv_eq_zero_and_nonpos_of_isLocalMax (Frame.isSmoothOn_flat hopen) y1 hy1 (hFC y1 hy1) hloc).2
  have key : divCovariantDeriv Frame.flat (0 : Connection ℝ) F y1 =
      divCovariantDeriv Frame.flat (0 : Connection ℝ) f y1 - ε * divCovariantDeriv Frame.flat (0 : Connection ℝ) g y1 :=
    flat_divCovariantDeriv_sub_const_mul (hfC y1 hy1) (hgC y1 hy1) ε
  have h1 := hlapf y1 hy1
  have h2 := hlapg y1 hy1
  nlinarith [mul_neg_of_pos_of_neg hε h2]

instance instFactHarmonicFormsVanish : Fact DecayingSubharmonicSectionVanishes := ⟨decayingSubharmonicSectionVanishes⟩

end MonopoleEquations
