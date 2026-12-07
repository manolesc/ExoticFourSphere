import MonopoleEquations.NeckSplicingLimits.ExceptionalSetIntegralBounds
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeBallEstimates
variable {ι C : Type} {l : Filter ι} {u : ι → RealFourSpace → ℝ} {z : ι → RealFourSpace} {lam : ι → ℝ}
  {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {z₀ : RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} {f : RealFourSpace → ℝ} {att : C → RealFourSpace} {y zc : C → ι → RealFourSpace}

structure RescaledConvergence (l : Filter ι) (u : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (z₀ : RealFourSpace) (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (f : RealFourSpace → ℝ) (att : C → RealFourSpace) (y zc : C → ι → RealFourSpace) : Prop where
  shrinkingAffineChart : ShrinkingAffineChart l z lam L z₀ L₀
  eventually_continuousOn_ball : ∃ τ > 0, ∀ᶠ n in l, ContinuousOn (u n) (ball z₀ τ)
  tendstoUniformlyOn_rescale : ∀ K ⊆ (range att)ᶜ, IsCompact K → TendstoUniformlyOn
    (fun n y => lam n ^ 4 * u n (affineRescale (z n) (lam n) (L n) y)) f l K
  integrable_limit : Integrable f
  tendsto_attachingPoint : ∀ c, Tendsto (y c) l (𝓝 (att c))
  eventually_eq_affineRescale : ∀ c, ∀ᶠ n in l, zc c n = affineRescale (z n) (lam n) (L n) (y c n)
  injective_attachPoints : Function.Injective att

lemma RescaledConvergence.integrableOn_closedBall (h : RescaledConvergence l u z lam L z₀ L₀ f att y zc) (R : ℝ) :
    ∀ᶠ n in l, IntegrableOn (u n) (closedBall (z n) (R * lam n)) := by
  obtain ⟨τ, hτ, hc⟩ := h.eventually_continuousOn_ball
  have h1 : Tendsto (fun n => R * lam n + dist (z n) z₀) l (𝓝 0) := by
    simpa using (h.shrinkingAffineChart.tendsto_scale_zero.const_mul R).add (tendsto_iff_dist_tendsto_zero.1 h.shrinkingAffineChart.tendsto_center)
  filter_upwards [hc, h1.eventually (gt_mem_nhds hτ)] with n h2 h3
  exact (h2.mono (closedBall_subset_ball' h3)).integrableOn_compact (isCompact_closedBall _ _)

lemma dist_affineRescale (z : RealFourSpace) {lam : ℝ} (L : RealFourSpace →L[ℝ] RealFourSpace) (hl : 0 < lam) (a b : RealFourSpace) :
    dist (affineRescale z lam L a) (affineRescale z lam L b) = ‖L (a - b)‖ * lam := by
  rw [dist_eq_norm, affineRescale, affineRescale, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, map_sub,
    Real.norm_of_nonneg hl.le, mul_comm]

lemma dist_affineRescale_center (z : RealFourSpace) {lam : ℝ} (L : RealFourSpace →L[ℝ] RealFourSpace) (hl : 0 < lam) (a : RealFourSpace) :
    dist (affineRescale z lam L a) z = ‖L a‖ * lam := by
  simpa [affineRescale] using dist_affineRescale z L hl a 0

lemma RescaledConvergence.abs_integral_bulk_sub_le [Fintype C] (h : RescaledConvergence l u z lam L z₀ L₀ f att y zc) {η : ℝ} (hη : 0 < η) :
    ∃ R₀, ∃ δ₀ > 0, ∀ R ≥ R₀, ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ n in l,
      |(∫ x in closedBall (z n) (R * lam n) \ ⋃ c, ball (zc c n) (δ * lam n), u n x) -
        |L₀.det| * ∫ x, f x| ≤ η := by
  obtain ⟨c, hc, Cc, hC, hb⟩ := eventually_norm_bounds_of_tendsto_invertible h.shrinkingAffineChart.tendsto_linearPart h.shrinkingAffineChart.isInvertible_limitLinearPart
  set D := |L₀.det| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  set η' := η / (4 * (D + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨r, hr, hm⟩ := exists_integral_abs_exceptionalSet_le att h.integrable_limit hη'0
  refine ⟨Cc / r, c * r / 2, by positivity, fun R hR δ hδ => ?_⟩
  have hδ0 := hδ.1
  set K : Set RealFourSpace := closedBall 0 (R / c) \ ⋃ j, ball (att j) (δ / (2 * Cc)) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  have hKa : K ⊆ (range att)ᶜ := by
    rintro x hx ⟨j, rfl⟩
    exact hx.2 (mem_iUnion.2 ⟨j, mem_ball_self (by positivity)⟩)
  have hV : 0 ≤ volume.real K := measureReal_nonneg
  have hε : 0 < η' / (volume.real K + 1) := by positivity
  have hu := (Metric.tendstoUniformlyOn_iff.1 (h.tendstoUniformlyOn_rescale K hKa hKc)) _ hε
  have hd : Tendsto (fun n => |(L n).det|) l (𝓝 D) :=
    ((ContinuousLinearMap.continuous_det.tendsto _).comp h.shrinkingAffineChart.tendsto_linearPart).abs
  have hd1 : ∀ᶠ n in l, |(L n).det| < D + 1 := hd.eventually (gt_mem_nhds (by linarith))
  have hd2 : ∀ᶠ n in l, dist (|(L n).det| * ∫ x, f x) (D * ∫ x, f x) < η / 2 :=
    Metric.tendsto_nhds.1 (hd.mul_const _) _ (by positivity)
  have hy1 : ∀ᶠ n in l, ∀ j, dist (y j n) (att j) < δ / (2 * Cc) :=
    eventually_all.2 fun j => Metric.tendsto_nhds.1 (h.tendsto_attachingPoint j) _ (by positivity)
  have hy2 : ∀ᶠ n in l, ∀ j, dist (y j n) (att j) < r / 2 :=
    eventually_all.2 fun j => Metric.tendsto_nhds.1 (h.tendsto_attachingPoint j) _ (by positivity)
  filter_upwards [hb, hu, hd1, hd2, hy1, hy2, eventually_all.2 h.eventually_eq_affineRescale, h.integrableOn_closedBall R] with
    n hb hu hd1 hd2 hy1 hy2 hz hi
  have hl := h.shrinkingAffineChart.scale_pos n
  have hB : MeasurableSet (closedBall (z n) (R * lam n) \ ⋃ c, ball (zc c n) (δ * lam n)) :=
    measurableSet_closedBall.diff (MeasurableSet.iUnion fun _ => measurableSet_ball)
  obtain ⟨h1, h2⟩ := integral_eq_abs_det_mul_integral_affineRescale (z n) (L n) hl hc (fun y => (hb y).1) (u n) hB (hi.mono_set sdiff_subset)
  set E := affineRescale (z n) (lam n) (L n) ⁻¹'
    (closedBall (z n) (R * lam n) \ ⋃ c, ball (zc c n) (δ * lam n)) with hE
  have hmem : ∀ x, x ∈ E ↔ ‖L n x‖ ≤ R ∧ ∀ j, δ ≤ ‖L n (x - y j n)‖ := by
    intro x
    simp only [hE, mem_preimage, Set.mem_sdiff, mem_closedBall, mem_iUnion, mem_ball, hz,
      dist_affineRescale _ _ hl, dist_affineRescale_center _ _ hl, not_exists, not_lt, mul_le_mul_iff_left₀ hl]
  have hEm : MeasurableSet E := by
    refine Continuous.measurable ?_ hB
    unfold affineRescale; fun_prop
  have hEK : E ⊆ K := by
    intro x hx
    obtain ⟨h3, h4⟩ := (hmem x).1 hx
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, le_div_iff₀ hc]; linarith [(hb x).1]
    · intro h5
      obtain ⟨j, hj⟩ := mem_iUnion.1 h5
      have h6 := (h4 j).trans (hb _).2
      have h7 : ‖x - y j n‖ < δ / Cc := by
        rw [← dist_eq_norm]
        have := dist_triangle_right x (y j n) (att j)
        have e : δ / Cc = δ / (2 * Cc) + δ / (2 * Cc) := by field_simp; ring
        have := hy1 j
        rw [mem_ball] at hj
        linarith
      rw [lt_div_iff₀ hC] at h7
      linarith
  have hES : Eᶜ ⊆ exceptionalSet att r := by
    intro x hx
    rw [mem_compl_iff, hmem, not_and_or, not_le, not_forall] at hx
    rcases hx with hx | ⟨j, hj⟩
    · left
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt, div_le_iff₀ hr]
      have h3 : Cc / r < Cc * ‖x‖ := by linarith [(hb x).2]
      rw [div_lt_iff₀ hr] at h3
      nlinarith
    · right
      refine mem_iUnion.2 ⟨j, ?_⟩
      have h3 : c * ‖x - y j n‖ < c * (r / 2) := by
        linarith [(hb (x - y j n)).1, hδ.2, not_le.1 hj]
      have h4 := lt_of_mul_lt_mul_left h3 hc.le
      rw [← dist_eq_norm] at h4
      have := dist_triangle x (y j n) (att j)
      rw [mem_ball]; linarith [hy2 j]
  have h3 := abs_integral_sub_setIntegral_le_of_dist_lt hEm hEK hKc.measure_lt_top hES h.integrable_limit h1 hε.le hu
  have h4 : η' / (volume.real K + 1) * volume.real K ≤ η' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [h2]
  set I := ∫ y in E, lam n ^ 4 * u n (affineRescale (z n) (lam n) (L n) y)
  have h5 : abs (|(L n).det| * I - |(L n).det| * ∫ x, f x) ≤ η / 2 := by
    rw [← mul_sub, abs_mul, abs_abs]
    calc _ ≤ (D + 1) * (2 * η') := by gcongr; linarith
      _ = η / 2 := by rw [hη']; field_simp; ring
  rw [Real.dist_eq] at hd2
  have := abs_sub_le (|(L n).det| * I) (|(L n).det| * ∫ x, f x) (D * ∫ x, f x)
  linarith

lemma RescaledConvergence.exists_abs_integral_closedBall_sub_le [Fintype C] (h : RescaledConvergence l u z lam L z₀ L₀ f att y zc) {M : C → ℝ}
    (hM : ∀ j, MassConcentratesAt l u (zc j) lam (M j)) {η : ℝ} (hη : 0 < η) (R₁ : ℝ) :
    ∃ R ≥ R₁, ∀ᶠ n in l, |(∫ x in closedBall (z n) (R * lam n), u n x) -
      (|L₀.det| * (∫ x, f x) + ∑ j, M j)| ≤ η := by
  obtain ⟨c, hc, Cc, hC, hb⟩ := eventually_norm_bounds_of_tendsto_invertible h.shrinkingAffineChart.tendsto_linearPart h.shrinkingAffineChart.isInvertible_limitLinearPart
  obtain ⟨R₀, δ₀, hδ₀, hbd⟩ := h.abs_integral_bulk_sub_le (half_pos hη)
  set N : ℝ := (Fintype.card C : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hη' : 0 < η / (2 * (N + 1)) := by positivity
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ᶠ n in l,
      |(∫ x in ball (zc j n) (δ * lam n), u n x) - M j| ≤ η / (2 * (N + 1)) := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨d, hd, H⟩ := hM j _ hη'
    filter_upwards [Ioc_mem_nhdsGT hd] using H
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → δ < c * dist (att i) (att j) / 4 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have : 0 < dist (att i) (att j) := dist_pos.2 (h.injective_attachPoints.ne hij)
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < c * dist (att i) (att j) / 4)] with δ hδ _
        using hδ.2
  obtain ⟨δ, h1, h2, hδ⟩ := (e1.and (e2.and (Ioc_mem_nhdsGT hδ₀))).exists
  have e3 : ∀ᶠ R in (atTop : Filter ℝ), ∀ j, δ + Cc * (‖att j‖ + 1) ≤ R :=
    eventually_all.2 fun j => eventually_ge_atTop _
  obtain ⟨R, h3, hR0, hR1⟩ := (e3.and ((eventually_ge_atTop R₀).and (eventually_ge_atTop R₁))).exists
  refine ⟨R, hR1, ?_⟩
  have hy1 : ∀ᶠ n in l, ∀ j, ‖y j n‖ < ‖att j‖ + 1 :=
    eventually_all.2 fun j => (h.tendsto_attachingPoint j).norm.eventually (gt_mem_nhds (by linarith))
  have hy2 : ∀ᶠ n in l, ∀ i j, i ≠ j → dist (att i) (att j) / 2 < dist (y i n) (y j n) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have : 0 < dist (att i) (att j) := dist_pos.2 (h.injective_attachPoints.ne hij)
      filter_upwards [((h.tendsto_attachingPoint i).dist (h.tendsto_attachingPoint j)).eventually (lt_mem_nhds (half_lt_self this))] with
        n hn _ using hn
  filter_upwards [hb, hy1, hy2, eventually_all.2 h.eventually_eq_affineRescale, h.integrableOn_closedBall R, eventually_all.2 h1,
    hbd R hR0 δ hδ] with n hb hy1 hy2 hz hi h1 hbd
  have hl := h.shrinkingAffineChart.scale_pos n
  have hsub : ∀ j, ball (zc j n) (δ * lam n) ⊆ closedBall (z n) (R * lam n) := by
    intro j
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall' ?_)
    rw [hz, dist_affineRescale_center _ _ hl, ← add_mul]
    gcongr
    have : Cc * ‖y j n‖ ≤ Cc * (‖att j‖ + 1) := by gcongr; exact (hy1 j).le
    linarith [(hb (y j n)).2, h3 j]
  have hdis : Pairwise (Function.onFun Disjoint fun j => ball (zc j n) (δ * lam n)) := by
    intro i j hij
    refine ball_disjoint_ball ?_
    rw [hz, hz, dist_affineRescale _ _ hl, ← add_mul]
    gcongr
    have h4 := (hb (y i n - y j n)).1
    rw [← dist_eq_norm] at h4
    have : c * (dist (att i) (att j) / 2) ≤ c * dist (y i n) (y j n) := by
      gcongr; exact (hy2 i j hij).le
    linarith [h2 i j hij]
  rw [setIntegral_sdiff (MeasurableSet.iUnion fun _ => measurableSet_ball) hi (iUnion_subset hsub),
    integral_iUnion_fintype (fun _ => measurableSet_ball) hdis fun j => hi.mono_set (hsub j)] at hbd
  have h5 : |∑ j, ((∫ x in ball (zc j n) (δ * lam n), u n x) - M j)| ≤ η / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [Finset.sum_sub_distrib] at h5
  rw [abs_le] at *
  constructor <;> linarith [h5.1, h5.2, hbd.1, hbd.2]

lemma RescaledConvergence.massConcentratesAt_of_neck [Fintype C] (h : RescaledConvergence l u z lam L z₀ L₀ f att y zc) {M : C → ℝ}
    (hM : ∀ j, MassConcentratesAt l u (zc j) lam (M j)) {ρ : ι → ℝ} {w : ι → RealFourSpace} (hρ : ∀ n, 0 < ρ n)
    (h1 : Tendsto (fun n => lam n / ρ n) l (𝓝 0))
    (h2 : Tendsto (fun n => dist (z n) (w n) / ρ n) l (𝓝 0)) (hn : NeckMassVanishes l u z lam ρ) :
    MassConcentratesAt l u w ρ (|L₀.det| * (∫ x, f x) + ∑ j, M j) := by
  intro η hη
  obtain ⟨R₁, -, d, hd, hn⟩ := hn _ (half_pos hη)
  obtain ⟨R, hR, hi⟩ := h.exists_abs_integral_closedBall_sub_le hM (half_pos hη) R₁
  refine ⟨d / 2, half_pos hd, fun δ hδ => ?_⟩
  have h3 : Tendsto (fun n => R * (lam n / ρ n) + dist (z n) (w n) / ρ n) l (𝓝 0) := by
    simpa using (h1.const_mul R).add h2
  filter_upwards [hn, hi, h.integrableOn_closedBall R, h3.eventually (gt_mem_nhds hδ.1),
    h2.eventually (gt_mem_nhds hδ.1)] with n hn hi hI h3 h2
  have hr := hρ n
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hr] at h3
  rw [div_lt_iff₀ hr] at h2
  have h4 := abs_setIntegral_sub_integral_closedBall_le (S := ball (w n) (δ * ρ n)) hI hn.1 hn.2
    (mul_le_mul_of_nonneg_right hR (h.shrinkingAffineChart.scale_pos n).le) (closedBall_subset_ball' h3)
    (ball_subset_ball' (by rw [dist_comm]; nlinarith [hδ.2]))
  rw [abs_le] at *
  constructor <;> linarith [h4.1, h4.2, hi.1, hi.2]

end BubbleTreeBallEstimates
end MonopoleEquations
