import MonopoleEquations.NeckSplicingLimits.CutoffIntegralEstimates
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace MassConcentrationIdentity

variable {ι : Type} {l : Filter ι} {u : ι → RealFourSpace → ℝ} {z : ι → RealFourSpace} {lam : ι → ℝ}
  {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {z₀ : RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} {τ : ℝ} {f : RealFourSpace → ℝ} {K : Finset RealFourSpace}
  {m : RealFourSpace → ℝ}

def chartDensity (u : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (n : ι) (y : RealFourSpace) : ℝ :=
  lam n ^ 4 * |(L n).det| * u n (affineRescale (z n) (lam n) (L n) y)

theorem continuous_affineRescale (a : RealFourSpace) (r : ℝ) (M : RealFourSpace →L[ℝ] RealFourSpace) : Continuous (affineRescale a r M) := by
  unfold affineRescale; fun_prop

theorem eventually_affineRescale_mem_ball (hs : ShrinkingAffineChart l z lam L z₀ L₀) (hτ : 0 < τ) (p : RealFourSpace) (B : ℝ) :
    ∀ᶠ n in l, ∀ y ∈ closedBall p B, affineRescale (z n) (lam n) (L n) y ∈ ball z₀ τ := by
  have h1 : Tendsto (fun n => ‖z n - z₀‖ + lam n * (‖L n‖ * (‖p‖ + |B|))) l (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hs.tendsto_center).add
      (hs.tendsto_scale_zero.mul ((hs.tendsto_linearPart.norm).mul_const (‖p‖ + |B|)))
    simpa using this
  filter_upwards [h1.eventually (eventually_lt_nhds hτ)] with n hn y hy
  rw [mem_ball, dist_eq_norm]
  have hy' : ‖y‖ ≤ ‖p‖ + |B| := by
    have h := norm_sub_norm_le y p
    rw [mem_closedBall, dist_eq_norm] at hy
    linarith [le_abs_self B]
  have hl := (hs.scale_pos n).le
  calc ‖affineRescale (z n) (lam n) (L n) y - z₀‖ = ‖(z n - z₀) + lam n • L n y‖ := by
        congr 1; simp only [affineRescale]; abel
    _ ≤ ‖z n - z₀‖ + lam n * (‖L n‖ * ‖y‖) := by
        have h3 : ‖lam n • L n y‖ ≤ lam n * (‖L n‖ * ‖y‖) := by
          rw [norm_smul, Real.norm_of_nonneg hl]; gcongr; exact (L n).le_opNorm y
        linarith [norm_add_le (z n - z₀) (lam n • L n y)]
    _ ≤ ‖z n - z₀‖ + lam n * (‖L n‖ * (‖p‖ + |B|)) := by gcongr
    _ < τ := hn

theorem eventually_continuousOn_chartDensity_and_nonneg (hτ : 0 < τ) (hu : EventuallyContinuousNonnegOn l u (ball z₀ τ)) (hs : ShrinkingAffineChart l z lam L z₀ L₀) (p : RealFourSpace) (B : ℝ) :
    ∀ᶠ n in l, ContinuousOn (chartDensity u z lam L n) (closedBall p B) ∧
      ∀ y ∈ closedBall p B, 0 ≤ chartDensity u z lam L n y := by
  filter_upwards [hu, eventually_affineRescale_mem_ball hs hτ p B] with n hn hin
  refine ⟨continuousOn_const.mul (hn.1.comp (continuous_affineRescale _ _ _).continuousOn hin), fun y hy => ?_⟩
  exact mul_nonneg (by positivity) (hn.2 _ (hin y hy))

theorem exists_cutoffs_eventually_setIntegral_chartDensity_bounds (hτ : 0 < τ) (hu : EventuallyContinuousNonnegOn l u (ball z₀ τ)) (hs : ShrinkingAffineChart l z lam L z₀ L₀)
    (hM : TendstoDensityAddAtoms l (chartDensity u z lam L) f K m) (p : RealFourSpace) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ ≤ r₂)
    (E : ι → Set RealFourSpace) (hE : ∀ᶠ n in l, MeasurableSet (E n) ∧ ball p r₁ ⊆ E n ∧ E n ⊆ closedBall p r₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ ψ : RealFourSpace → ℝ, (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ Continuous φ ∧
      Continuous ψ ∧ (∀ y ∈ closedBall p (r₁ / 2), φ y = 1) ∧ (∀ y ∉ ball p r₁, φ y = 0) ∧
      (∀ y ∈ closedBall p r₂, ψ y = 1) ∧ (∀ y ∉ ball p (2 * r₂), ψ y = 0) ∧
      ∀ᶠ n in l, 0 ≤ ∫ y in E n, chartDensity u z lam L n y ∧
        (∫ y, φ y * f y) + (∑ w ∈ K, m w * φ w) - η ≤ ∫ y in E n, chartDensity u z lam L n y ∧
        ∫ y in E n, chartDensity u z lam L n y ≤ (∫ y, ψ y * f y) + (∑ w ∈ K, m w * ψ w) + η := by
  obtain ⟨φ, hφc, hφs, hφ0, hφ1, hφa, hφb⟩ := exists_continuous_cutoff_closedBall_ball p (half_pos h1) (half_lt_self h1)
  have h2 : 0 < r₂ := h1.trans_le h12
  obtain ⟨ψ, hψc, hψs, hψ0, hψ1, hψa, hψb⟩ := exists_continuous_cutoff_closedBall_ball p h2 (by linarith : r₂ < 2 * r₂)
  refine ⟨φ, ψ, fun y => ⟨hφ0 y, hφ1 y⟩, fun y => ⟨hψ0 y, hψ1 y⟩, hφc, hψc, hφa, hφb, hψa, hψb, ?_⟩
  have tφ := hM φ hφc hφs
  have tψ := hM ψ hψc hψs
  filter_upwards [hE, eventually_continuousOn_chartDensity_and_nonneg hτ hu hs p (2 * r₂), (tendsto_order.1 tφ).1 _ (sub_lt_self _ hη),
    (tendsto_order.1 tψ).2 _ (lt_add_of_pos_right _ hη)] with n hEn hv hφn hψn
  obtain ⟨hEm, hE1, hE2⟩ := hEn
  have hEQ : E n ⊆ closedBall p (2 * r₂) := hE2.trans (closedBall_subset_closedBall (by linarith))
  have hsand := integral_mul_le_setIntegral_and_setIntegral_le_integral_mul (isCompact_closedBall p (2 * r₂)) measurableSet_closedBall hv.1 hv.2 hEm hEQ
    hφc hψc hφ0 hφ1 (fun y hy => hφb y (fun h => hy (hE1 h))) hψ0 (fun y hy => (hψa y (hE2 hy)).ge)
    (fun y hy => hψb y (fun h => hy (ball_subset_closedBall h)))
  refine ⟨setIntegral_nonneg hEm (fun y hy => hv.2 y (hEQ hy)), ?_, ?_⟩
  · linarith [hsand.1]
  · linarith [hsand.2]

theorem exists_radius_eventually_integral_ball_near_atom (hτ : 0 < τ) (hu : EventuallyContinuousNonnegOn l u (ball z₀ τ)) (hs : ShrinkingAffineChart l z lam L z₀ L₀)
    (hfi : Integrable f) (hM : TendstoDensityAddAtoms l (chartDensity u z lam L) f K m) {w : RealFourSpace} (hw : w ∈ K) {η : ℝ}
    (hη : 0 < η) : ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ n in l,
      0 ≤ (∫ x in ball (affineRescale (z n) (lam n) (L n) w) (δ * lam n), u n x) ∧
      |(∫ x in ball (affineRescale (z n) (lam n) (L n) w) (δ * lam n), u n x) - m w| ≤ η := by
  obtain ⟨c, C, hc, hcC, hL⟩ := exists_eventually_norm_apply_bounds_of_tendsto hs.tendsto_linearPart hs.isInvertible_limitLinearPart
  obtain ⟨s₁, hs₁, hsep⟩ := exists_pos_lt_dist_of_ne K w
  obtain ⟨s₀, hs₀, hsmall⟩ := exists_integral_abs_closedBall_le hfi w (half_pos hη)
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨min (c * s₀ / 2) (c * s₁ / 4), by positivity, fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hδa : δ ≤ c * s₀ / 2 := hδ1.trans (min_le_left _ _)
  have hδb : δ ≤ c * s₁ / 4 := hδ1.trans (min_le_right _ _)
  set E : ι → Set RealFourSpace := fun n =>
    affineRescale (z n) (lam n) (L n) ⁻¹' ball (affineRescale (z n) (lam n) (L n) w) (δ * lam n) with hEdef
  have hr : δ / C ≤ δ / c := div_le_div_of_nonneg_left hδ0.le hc hcC
  have hrc : 0 < δ / c := by positivity
  have hEev : ∀ᶠ n in l, MeasurableSet (E n) ∧ ball w (δ / C) ⊆ E n ∧
      E n ⊆ closedBall w (δ / c) := by
    filter_upwards [hL] with n hn
    have hmem : ∀ y, y ∈ E n ↔ ‖L n (y - w)‖ < δ := by
      intro y
      simp only [hEdef, mem_preimage, mem_ball, dist_eq_norm, affineRescale]
      rw [show z n + lam n • L n y - (z n + lam n • L n w) = lam n • L n (y - w) by
          rw [map_sub, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (hs.scale_pos n).le, mul_comm δ]
      exact mul_lt_mul_iff_right₀ (hs.scale_pos n)
    refine ⟨(continuous_affineRescale _ _ _).measurable measurableSet_ball, fun y hy => ?_, fun y hy => ?_⟩
    · rw [hmem]; rw [mem_ball, dist_eq_norm] at hy
      calc ‖L n (y - w)‖ ≤ C * ‖y - w‖ := (hn _).2
        _ < C * (δ / C) := by gcongr
        _ = δ := by field_simp
    · rw [hmem] at hy; rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hc]
      nlinarith [(hn (y - w)).1]
  obtain ⟨φ, ψ, hφ, hψ, -, -, hφa, hφb, hψa, hψb, hev⟩ :=
    exists_cutoffs_eventually_setIntegral_chartDensity_bounds hτ hu hs hM w (by positivity) hr E hEev (half_pos hη)
  have h2s : 2 * (δ / c) ≤ s₀ := by
    rw [← mul_div_assoc, div_le_iff₀ hc]; linarith
  have h2s' : 2 * (δ / c) < s₁ := by
    rw [← mul_div_assoc, div_lt_iff₀ hc]; nlinarith
  have hfar : ∀ w' ∈ K, w' ≠ w → w' ∉ ball w (2 * (δ / c)) := by
    intro w' hw' hne hb
    rw [mem_ball] at hb
    linarith [hsep w' hw' hne]
  have hsφ : ∑ w' ∈ K, m w' * φ w' = m w := by
    rw [Finset.sum_eq_single w (fun w' hw' hne => by
        rw [hφb w' (fun h => hfar w' hw' hne (ball_subset_ball (by linarith) h)), mul_zero])
      (fun h => absurd hw h), hφa w (mem_closedBall_self (by positivity)), mul_one]
  have hsψ : ∑ w' ∈ K, m w' * ψ w' = m w := by
    rw [Finset.sum_eq_single w (fun w' hw' hne => by rw [hψb w' (hfar w' hw' hne), mul_zero])
      (fun h => absurd hw h), hψa w (mem_closedBall_self hrc.le), mul_one]
  have hfs := hsmall (2 * (δ / c)) (by positivity) h2s
  have hfφ : |∫ y, φ y * f y| ≤ η / 2 := (abs_integral_mul_le_of_support_subset_closedBall hfi (fun y => (hφ y).1) (fun y => (hφ y).2)
    (fun y hy => hφb y (fun h => hy (ball_subset_closedBall
      (ball_subset_ball (by linarith) h))))).trans hfs
  have hfψ : |∫ y, ψ y * f y| ≤ η / 2 := (abs_integral_mul_le_of_support_subset_closedBall hfi (fun y => (hψ y).1) (fun y => (hψ y).2)
    (fun y hy => hψb y (fun h => hy (ball_subset_closedBall h)))).trans hfs
  filter_upwards [hev, hL] with n hn hLn
  have hcov := setIntegral_eq_setIntegral_preimage_affineRescale (u n) (z n) (lam n) c (L n) (hs.scale_pos n) hc (fun h => (hLn h).1) _
    (measurableSet_ball (x := affineRescale (z n) (lam n) (L n) w) (ε := δ * lam n))
  have hI : (∫ x in ball (affineRescale (z n) (lam n) (L n) w) (δ * lam n), u n x) =
      ∫ y in E n, chartDensity u z lam L n y := hcov
  rw [hI]
  obtain ⟨h0, hlo, hhi⟩ := hn
  rw [hsφ] at hlo; rw [hsψ] at hhi
  refine ⟨h0, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(abs_le.1 hfφ).1]
  · linarith [(abs_le.1 hfψ).2]

theorem atom_nonneg_and_massConcentratesAt [l.NeBot] (hτ : 0 < τ) (hu : EventuallyContinuousNonnegOn l u (ball z₀ τ)) (hs : ShrinkingAffineChart l z lam L z₀ L₀)
    (hfi : Integrable f) (hM : TendstoDensityAddAtoms l (chartDensity u z lam L) f K m) {w : RealFourSpace} (hw : w ∈ K) :
    0 ≤ m w ∧ MassConcentratesAt l u (fun n => affineRescale (z n) (lam n) (L n) w) lam (m w) := by
  refine ⟨?_, fun η hη => ?_⟩
  · by_contra hneg
    rw [not_le] at hneg
    obtain ⟨δ₀, hδ₀, h⟩ := exists_radius_eventually_integral_ball_near_atom hτ hu hs hfi hM hw (η := -m w / 2) (by linarith)
    obtain ⟨n, hn1, hn2⟩ := (h δ₀ ⟨hδ₀, le_rfl⟩).exists
    have := (abs_le.1 hn2).2
    linarith
  · obtain ⟨δ₀, hδ₀, h⟩ := exists_radius_eventually_integral_ball_near_atom hτ hu hs hfi hM hw hη
    exact ⟨δ₀, hδ₀, fun δ hδ => (h δ hδ).mono fun n hn => hn.2⟩

end MassConcentrationIdentity
end MonopoleEquations
