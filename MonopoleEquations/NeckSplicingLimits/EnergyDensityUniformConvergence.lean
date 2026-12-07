import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EnergyDensityConvergence

theorem massConcentratesAt_unique {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → RealFourSpace → ℝ} {y : ι → RealFourSpace} {ρ : ι → ℝ}
    {M M' : ℝ} (h : MassConcentratesAt l u y ρ M) (h' : MassConcentratesAt l u y ρ M') : M = M' := by
  by_contra hne
  have hpos : 0 < |M - M'| / 3 := by
    have : 0 < |M - M'| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  obtain ⟨δ₀, hδ₀, H⟩ := h _ hpos
  obtain ⟨δ₁, hδ₁, H'⟩ := h' _ hpos
  have hδ : min δ₀ δ₁ ∈ Ioc 0 δ₀ := ⟨lt_min hδ₀ hδ₁, min_le_left _ _⟩
  have hδ' : min δ₀ δ₁ ∈ Ioc 0 δ₁ := ⟨lt_min hδ₀ hδ₁, min_le_right _ _⟩
  obtain ⟨n, h1, h2⟩ := ((H _ hδ).and (H' _ hδ')).exists
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have : |M - M'| ≤ 2 * (|M - M'| / 3) := by
    rw [abs_le]; constructor <;> linarith
  have : 0 < |M - M'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith

theorem massConcentratesAt_mul {ι : Type} {l : Filter ι} {u w : ι → RealFourSpace → ℝ} {b : RealFourSpace} {M W ρ : ℝ}
    (hρ : 0 < ρ) (hu0 : ∀ n x, 0 ≤ u n x)
    (hc : ∀ᶠ n in l, ContinuousOn (u n) (ball b ρ) ∧ ContinuousOn (w n) (ball b ρ))
    (hw : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in l, ∀ x ∈ ball b δ, |w n x - W| ≤ ε)
    (h : MassConcentratesAt l u (fun _ => b) (fun _ => 1) M) :
    MassConcentratesAt l (fun n x => u n x * w n x) (fun _ => b) (fun _ => 1) (M * W) := by
  intro η hη
  set η₁ : ℝ := min (η / (2 * (|W| + 1))) 1 with hη₁
  have hη₁p : 0 < η₁ := lt_min (by positivity) one_pos
  set ε : ℝ := η / (2 * (|M| + 2)) with hε
  have hεp : 0 < ε := by positivity
  obtain ⟨δ₀, hδ₀, H⟩ := h η₁ hη₁p
  obtain ⟨δw, hδw, Hw⟩ := hw ε hεp
  refine ⟨min (min δ₀ δw) (ρ / 2), lt_min (lt_min hδ₀ hδw) (by linarith), fun δ hδ => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ ≤ δ₀ := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb : δ ≤ δw := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ ≤ ρ / 2 := hδ.2.trans (min_le_right _ _)
  filter_upwards [H δ ⟨hδ0, hδa⟩, Hw, hc] with n hn hwn hcn
  simp only [mul_one] at hn ⊢
  have hsub : closedBall b δ ⊆ ball b ρ := closedBall_subset_ball (by linarith)
  have hiu : IntegrableOn (u n) (ball b δ) :=
    ((hcn.1.mono hsub).integrableOn_compact (isCompact_closedBall b δ)).mono_set ball_subset_closedBall
  have hiw : IntegrableOn (fun x => u n x * (w n x - W)) (ball b δ) :=
    (((hcn.1.mul (hcn.2.sub continuousOn_const)).mono hsub).integrableOn_compact
      (isCompact_closedBall b δ)).mono_set ball_subset_closedBall
  have e1 : (∫ x in ball b δ, u n x * w n x) =
      (∫ x in ball b δ, u n x * (w n x - W)) + (∫ x in ball b δ, u n x) * W := by
    rw [← integral_mul_const, ← integral_add hiw (hiu.mul_const W)]
    congr 1; ext x; ring
  have hb1 : |∫ x in ball b δ, u n x * (w n x - W)| ≤ (∫ x in ball b δ, u n x) * ε := by
    rw [← integral_mul_const]
    have := norm_integral_le_of_norm_le (f := fun x => u n x * (w n x - W)) (hiu.mul_const ε)
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 n x)]
        exact mul_le_mul_of_nonneg_left (hwn x (ball_subset_ball hδb hx)) (hu0 n x)))
    simpa [Real.norm_eq_abs] using this
  rw [abs_le] at hn
  have hI : (∫ x in ball b δ, u n x) ≤ |M| + 1 := by
    have := le_abs_self M; have : η₁ ≤ 1 := min_le_right _ _; linarith
  have hI0 : 0 ≤ ∫ x in ball b δ, u n x := setIntegral_nonneg measurableSet_ball fun x _ => hu0 n x
  have h2 : |((∫ x in ball b δ, u n x) - M) * W| ≤ η₁ * |W| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr hn) (abs_nonneg _)
  have h3 : η₁ * |W| ≤ η / 2 := by
    have : η₁ ≤ η / (2 * (|W| + 1)) := min_le_left _ _
    calc η₁ * |W| ≤ η / (2 * (|W| + 1)) * (|W| + 1) := by
          apply mul_le_mul this (by linarith) (abs_nonneg _) (by positivity)
      _ = η / 2 := by field_simp
  have h4 : (∫ x in ball b δ, u n x) * ε ≤ η / 2 := by
    calc (∫ x in ball b δ, u n x) * ε ≤ (|M| + 2) * ε := mul_le_mul_of_nonneg_right (by linarith) hεp.le
      _ = η / 2 := by rw [hε]; field_simp
  have key : ∀ A B : ℝ, |A + B * W - M * W| ≤ |A| + |(B - M) * W| := fun A B => by
    rw [show A + B * W - M * W = A + (B - M) * W by ring]; exact abs_add_le _ _
  rw [e1]
  refine (key _ _).trans ?_
  linarith

theorem det_ne_zero_of_isInvertible {f : RealFourSpace →L[ℝ] RealFourSpace} (h : f.IsInvertible) : f.det ≠ 0 := by
  obtain ⟨E, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have hc : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  exact hc.abs.inv₀ fun x hx => abs_ne_zero.mpr (det_ne_zero_of_isInvertible (he.isInvertible x hx))

theorem abs_volumeDensity_sub_le_of_tendstoUniformlyOn {ι : Type} {l : Filter ι} {e : ι → Frame} {e' : Frame} {b : RealFourSpace} {r : ℝ} (hr : 0 < r)
    (hu : TendstoUniformlyOn e e' l (closedBall b r)) (hc : ContinuousAt e' b) (hd : (e' b).det ≠ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in l, ∀ x ∈ ball b δ, |(e n).volumeDensity x - e'.volumeDensity b| ≤ ε := by
  have hg : ContinuousAt (fun M : RealFourSpace →L[ℝ] RealFourSpace => |M.det|⁻¹) (e' b) :=
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt).inv₀ (abs_ne_zero.mpr hd)
  intro ε hε
  obtain ⟨η, hη, hgη⟩ := Metric.continuousAt_iff.mp hg ε hε
  obtain ⟨δ₁, hδ₁, hcδ⟩ := Metric.continuousAt_iff.mp hc (η / 2) (by positivity)
  refine ⟨min δ₁ r, lt_min hδ₁ hr, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (η / 2) (by positivity)] with n hn x hx
  have hx1 : dist x b < δ₁ := lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _)
  have hx2 : x ∈ closedBall b r := ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hx)
  have h1 := hn x hx2
  have h2 := hcδ hx1
  have h3 : dist (e n x) (e' b) < η := by
    calc dist (e n x) (e' b) ≤ dist (e n x) (e' x) + dist (e' x) (e' b) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 h2
      _ = η := by ring
  have h4 := hgη h3
  rw [Real.dist_eq] at h4
  exact h4.le

theorem tendstoUniformlyOn_isCompact_of_locally {ι : Type} {l : Filter ι} {F : ι → RealFourSpace → ℝ} {f : RealFourSpace → ℝ} {s : Set RealFourSpace}
    (hs : IsOpen s) (h : ∀ y ∈ s, ∃ r > 0, TendstoUniformlyOn F f l (ball y r)) :
    ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn F f l K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp
    (tendstoLocallyUniformlyOn_of_forall_exists_nhds fun y hy => by
      obtain ⟨r, hr, h⟩ := h y hy
      exact ⟨ball y r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr), h⟩)

end MonopoleEquations.EnergyDensityConvergence
