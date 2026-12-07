import MonopoleEquations.ControlledCharts.FaceHolomorphicChartChange
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection
section
variable [Fact OrthogonalComplexStructureFacts]

theorem norm_snd_realFourSpaceToComplexPair_le (v : RealFourSpace) : ‖(realFourSpaceToComplexPair v).2‖ ≤ ‖v‖ := by
  have h := norm_complexPairToRealFourSpace_sq (realFourSpaceToComplexPair v); rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h
  nlinarith [norm_nonneg v, norm_nonneg (realFourSpaceToComplexPair v).2, sq_nonneg ‖(realFourSpaceToComplexPair v).1‖]

theorem norm_realFourSpaceToComplexPair_le (v : RealFourSpace) : ‖realFourSpaceToComplexPair v‖ ≤ ‖v‖ := by
  rw [Prod.norm_def]; exact max_le (norm_fst_realFourSpaceToComplexPair_le v) (norm_snd_realFourSpaceToComplexPair_le v)

theorem norm_complexPairToRealFourSpace_le (z : ComplexTwoSpace) : ‖complexPairToRealFourSpace z‖ ≤ 2 * ‖z‖ := by
  have h := norm_complexPairToRealFourSpace_sq z
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have : ‖complexPairToRealFourSpace z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  exact (abs_le_of_sq_le_sq' this (by positivity)).2

theorem realFourSpaceToComplexPair_mem_ball {x ys : RealFourSpace} {r : ℝ} (h : x ∈ ball ys r) : realFourSpaceToComplexPair x ∈ ball (realFourSpaceToComplexPair ys) r := by
  rw [mem_ball, dist_eq_norm] at h ⊢; rw [← realFourSpaceToComplexPair_sub]; exact lt_of_le_of_lt (norm_realFourSpaceToComplexPair_le _) h

theorem complexPairToRealFourSpace_mem_ball_of_mem_ball_half {z z0 : ComplexTwoSpace} {r : ℝ} (h : z ∈ ball z0 (r / 2)) : complexPairToRealFourSpace z ∈ ball (complexPairToRealFourSpace z0) r := by
  rw [mem_ball, dist_eq_norm] at h ⊢; rw [← complexPairToRealFourSpace_sub]
  have := norm_complexPairToRealFourSpace_le (z - z0); linarith

theorem norm_fst_realFourSpaceToComplexPair_lt_of_mem_ball {x ys : RealFourSpace} {r : ℝ} (hys : (realFourSpaceToComplexPair ys).1 = 0) (h : x ∈ ball ys r) :
    ‖(realFourSpaceToComplexPair x).1‖ < r := by
  rw [mem_ball, dist_eq_norm] at h
  have := norm_fst_realFourSpaceToComplexPair_le (x - ys); rw [realFourSpaceToComplexPair_sub] at this; simp [hys] at this; linarith
end

theorem exists_pos_mul_sq_norm_le_inner_of_mem_posDefOperators {H : RealFourSpace →L[ℝ] RealFourSpace} (hH : H ∈ posDefOperators) : ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫ := by
  have hS : IsCompact (sphere (0 : RealFourSpace) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : RealFourSpace) 1).Nonempty := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hc : ContinuousOn (fun v => ⟪H v, v⟫) (sphere (0 : RealFourSpace) 1) := by
    apply Continuous.continuousOn; fun_prop
  obtain ⟨u₀, hv0, hmin⟩ := hS.exists_isMinOn hne hc
  have hv0n : u₀ ≠ 0 := by rintro rfl; simp at hv0
  refine ⟨⟪H u₀, u₀⟫, hH.2 u₀ hv0n, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : RealFourSpace) 1 := by
      simp [norm_smul, hn.ne']
    have h1 : ⟪H u₀, u₀⟫ ≤ ⟪H (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ := hmin hu
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
    have e : ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪H v, v⟫) = ⟪H v, v⟫ / ‖v‖ ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)] at h1
    exact h1

theorem exists_uniform_sq_norm_le_inner_near_of_continuousAt {U : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace} {x0 : RealFourSpace} (hc : ContinuousAt U x0) (hH : U x0 ∈ posDefOperators) :
    ∃ c > 0, ∃ r > 0, ∀ x ∈ ball x0 r, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪U x v, v⟫ := by
  obtain ⟨c, hc0, hcv⟩ := exists_pos_mul_sq_norm_le_inner_of_mem_posDefOperators hH
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hc (c / 2) (by positivity)
  refine ⟨c / 2, by positivity, r, hr, fun x hx v => ?_⟩
  have hd : ‖U x - U x0‖ < c / 2 := by rw [← dist_eq_norm]; exact hball hx
  have e : ⟪U x v, v⟫ = ⟪U x0 v, v⟫ + ⟪(U x - U x0) v, v⟫ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_left]; ring
  have b : |⟪(U x - U x0) v, v⟫| ≤ c / 2 * ‖v‖ ^ 2 := by
    refine le_trans (abs_real_inner_le_norm _ _) ?_
    have := (U x - U x0).le_opNorm v
    calc ‖(U x - U x0) v‖ * ‖v‖ ≤ (‖U x - U x0‖ * ‖v‖) * ‖v‖ := by gcongr
      _ ≤ (c / 2 * ‖v‖) * ‖v‖ := by gcongr
      _ = _ := by ring
  have := hcv v
  rw [e]; linarith [neg_abs_le ⟪(U x - U x0) v, v⟫]

theorem exists_norm_le_on_ball_half_of_continuousAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {ys : RealFourSpace} {r : ℝ}
    (h : ∀ x ∈ ball ys r, ContinuousAt f x) : ∃ C, ∀ x ∈ ball ys (r / 2), ‖f x‖ ≤ C := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, fun x hx => by rw [mem_ball] at hx; linarith [dist_nonneg (x := x) (y := ys)]⟩
  have hsub : closedBall ys (r / 2) ⊆ ball ys r := closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_closedBall ys (r / 2)).exists_bound_of_continuousOn
    (fun x hx => (h x (hsub hx)).continuousWithinAt)
  exact ⟨C, fun x hx => hC x (ball_subset_closedBall hx)⟩

theorem contDiffAt_fderiv_of_contDiffAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {x : RealFourSpace}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (m := ∞) (by simp)

theorem exists_bound_iterated_fderiv_three_on_ball_half {f : RealFourSpace → ℝ} {ys : RealFourSpace} {r : ℝ} (h : ∀ x ∈ ball ys r, ContDiffAt ℝ ∞ f x) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ ball ys (r / 2), |f x| ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ C := by
  obtain ⟨C0, h0⟩ := exists_norm_le_on_ball_half_of_continuousAt (f := f) fun x hx => (h x hx).continuousAt
  obtain ⟨C1, h1⟩ := exists_norm_le_on_ball_half_of_continuousAt (f := fderiv ℝ f) fun x hx => (contDiffAt_fderiv_of_contDiffAt (h x hx)).continuousAt
  obtain ⟨C2, h2⟩ := exists_norm_le_on_ball_half_of_continuousAt (f := fderiv ℝ (fderiv ℝ f)) fun x hx =>
    (contDiffAt_fderiv_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt (h x hx))).continuousAt
  obtain ⟨C3, h3⟩ := exists_norm_le_on_ball_half_of_continuousAt (f := fderiv ℝ (fderiv ℝ (fderiv ℝ f))) fun x hx =>
    (contDiffAt_fderiv_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt (h x hx)))).continuousAt
  refine ⟨max (max C0 C1) (max (max C2 C3) 0), le_max_of_le_right (le_max_right _ _), fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs]; exact le_trans (h0 x hx) (le_max_of_le_left (le_max_left _ _))
  · exact le_trans (h1 x hx) (le_max_of_le_left (le_max_right _ _))
  · exact le_trans (h2 x hx) (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
  · exact le_trans (h3 x hx) (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
end MonopoleEquations.FaceOverlapCorrection
