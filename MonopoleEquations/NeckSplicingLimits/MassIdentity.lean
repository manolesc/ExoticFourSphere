import MonopoleEquations.NeckSplicingLimits.ChartDensityConcentration
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace MassConcentrationIdentity

variable {ι : Type} {l : Filter ι} {u : ι → RealFourSpace → ℝ} {z : ι → RealFourSpace} {lam : ι → ℝ}
  {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {z₀ : RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} {τ : ℝ} {f : RealFourSpace → ℝ} {K : Finset RealFourSpace}
  {m : RealFourSpace → ℝ} {y : ι → RealFourSpace} {ρ : ι → ℝ}

theorem eventually_norm_sub_lt_of_tendsto_norm_sub_div (hz : Tendsto z l (𝓝 z₀)) (hρ : ∀ᶠ n in l, 0 < ρ n ∧ ρ n ≤ 1)
    (hzy : Tendsto (fun n => ‖z n - y n‖ / ρ n) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ‖y n - z₀‖ < ε := by
  filter_upwards [hρ, hzy.eventually (eventually_lt_nhds (half_pos hε)),
    (tendsto_iff_norm_sub_tendsto_zero.1 hz).eventually (eventually_lt_nhds (half_pos hε))]
    with n hρn h1 h2
  have h3 : ‖z n - y n‖ ≤ ‖z n - y n‖ / ρ n := by
    rw [le_div_iff₀ hρn.1]; nlinarith [norm_nonneg (z n - y n)]
  calc ‖y n - z₀‖ = ‖(z n - z₀) - (z n - y n)‖ := by congr 1; abel
    _ ≤ ‖z n - z₀‖ + ‖z n - y n‖ := norm_sub_le _ _
    _ < ε := by linarith

theorem eventually_mul_add_mul_norm_sub_lt_mul (hρ : ∀ᶠ n in l, 0 < ρ n) (hl : Tendsto (fun n => lam n / ρ n) l (𝓝 0))
    (hzy : Tendsto (fun n => ‖z n - y n‖ / ρ n) l (𝓝 0)) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, a * lam n + b * ‖z n - y n‖ < δ * ρ n := by
  have h : Tendsto (fun n => a * (lam n / ρ n) + b * (‖z n - y n‖ / ρ n)) l (𝓝 0) := by
    simpa using (hl.const_mul a).add (hzy.const_mul b)
  filter_upwards [hρ, h.eventually (eventually_lt_nhds hδ)] with n hρn hn
  have e : a * lam n + b * ‖z n - y n‖ = (a * (lam n / ρ n) + b * (‖z n - y n‖ / ρ n)) * ρ n := by
    field_simp
  rw [e]; exact mul_lt_mul_of_pos_right hn hρn

theorem integrableOn_ball_of_closedBall_subset {g : RealFourSpace → ℝ} (hun : ContinuousOn g (ball z₀ τ)) {p : RealFourSpace} {r : ℝ}
    (h : closedBall p r ⊆ ball z₀ τ) : IntegrableOn g (ball p r) :=
  ((hun.mono h).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem concentratedMass_eq_integral_add_sum_atoms [l.NeBot] (hτ : 0 < τ) (hu : EventuallyContinuousNonnegOn l u (ball z₀ τ)) (hs : ShrinkingAffineChart l z lam L z₀ L₀)
    (hfi : Integrable f) (hM : TendstoDensityAddAtoms l (chartDensity u z lam L) f K m) {M : ℝ}
    (hρ : ∀ᶠ n in l, 0 < ρ n ∧ ρ n ≤ 1) (hl : Tendsto (fun n => lam n / ρ n) l (𝓝 0))
    (hzy : Tendsto (fun n => ‖z n - y n‖ / ρ n) l (𝓝 0)) (hC : MassConcentratesAt l u y ρ M)
    (hN : NeckMassVanishes l u z lam ρ) : M = (∫ x, f x) + ∑ w ∈ K, m w := by
  set T := (∫ x, f x) + ∑ w ∈ K, m w with hT
  suffices h : ∀ η > 0, |M - T| ≤ 4 * η by
    by_contra hne
    have hp : 0 < |M - T| := abs_pos.2 (sub_ne_zero.2 hne)
    have := h (|M - T| / 8) (by positivity); linarith
  intro η hη
  obtain ⟨c, C, hc, hcC, hL⟩ := exists_eventually_norm_apply_bounds_of_tendsto hs.tendsto_linearPart hs.isInvertible_limitLinearPart
  have hC0 : 0 < C := hc.trans_le hcC
  obtain ⟨Rf, hRf, htail⟩ := exists_integral_abs_sub_setIntegral_closedBall_le hfi 0 hη
  set A := ∑ w ∈ K, ‖w‖ with hAdef
  have hA : ∀ w ∈ K, ‖w‖ ≤ A := fun w hw =>
    Finset.single_le_sum (f := fun w => ‖w‖) (fun w _ => norm_nonneg w) hw
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun w _ => norm_nonneg w)
  obtain ⟨R₁, hR₁, δ₁, hδ₁, hneck⟩ := hN η hη
  obtain ⟨δ₀, hδ₀, hconc⟩ := hC η hη
  set R := R₁ + 2 * C * (Rf + A) with hRdef
  have hR : 0 < R := by positivity
  have hRR₁ : R₁ ≤ R := by
    have : 0 ≤ 2 * C * (Rf + A) := by positivity
    linarith
  have hR2 : Rf + A ≤ R / C / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
  set δ := min δ₀ (min (δ₁ / 2) (τ / 4)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ τ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set E : ι → Set RealFourSpace := fun n => affineRescale (z n) (lam n) (L n) ⁻¹' closedBall (z n) (R * lam n)
    with hEdef
  have hr : R / C ≤ R / c := div_le_div_of_nonneg_left hR.le hc hcC
  have hEev : ∀ᶠ n in l, MeasurableSet (E n) ∧ ball 0 (R / C) ⊆ E n ∧
      E n ⊆ closedBall 0 (R / c) := by
    filter_upwards [hL] with n hn
    have hmem : ∀ x, x ∈ E n ↔ ‖L n x‖ ≤ R := by
      intro x
      simp only [hEdef, mem_preimage, mem_closedBall, dist_eq_norm, affineRescale, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (hs.scale_pos n).le]
      rw [mul_comm R]; exact mul_le_mul_iff_right₀ (hs.scale_pos n)
    refine ⟨(continuous_affineRescale _ _ _).measurable measurableSet_closedBall, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hmem]; rw [mem_ball, dist_zero_right] at hx
      calc ‖L n x‖ ≤ C * ‖x‖ := (hn x).2
        _ ≤ C * (R / C) := by gcongr
        _ = R := by field_simp
    · rw [hmem] at hx; rw [mem_closedBall, dist_zero_right, le_div_iff₀ hc]
      nlinarith [(hn x).1]
  obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hφa, -, hψa, -, hev⟩ :=
    exists_cutoffs_eventually_setIntegral_chartDensity_bounds hτ hu hs hM 0 (by positivity) hr E hEev hη
  have hRC : R / C / 2 ≤ R / c := by
    have : 0 ≤ R / C := by positivity
    linarith
  have hsφ : ∑ w ∈ K, m w * φ w = ∑ w ∈ K, m w := Finset.sum_congr rfl fun w hw => by
    rw [hφa w (by rw [mem_closedBall, dist_zero_right]; linarith [hA w hw]), mul_one]
  have hsψ : ∑ w ∈ K, m w * ψ w = ∑ w ∈ K, m w := Finset.sum_congr rfl fun w hw => by
    rw [hψa w (by rw [mem_closedBall, dist_zero_right]; linarith [hA w hw]), mul_one]
  have hfφ := abs_integral_sub_integral_mul_le_of_eq_one_on_closedBall hfi hφc (fun y => (hφ y).1) (fun y => (hφ y).2) hφa
  have hfψ := abs_integral_sub_integral_mul_le_of_eq_one_on_closedBall hfi hψc (fun y => (hψ y).1) (fun y => (hψ y).2) (p := 0) (R := R / C / 2)
    (fun y hy => hψa y (closedBall_subset_closedBall hRC hy))
  have ht := htail (R / C / 2) (by linarith)
  have hδδ : 0 < δ₁ - δ := by linarith
  have hall : ∀ᶠ n in l, |M - T| ≤ 4 * η := by
    filter_upwards [hev, hL, hconc δ ⟨hδ, min_le_left _ _⟩, hneck, hρ, hu,
      eventually_mul_add_mul_norm_sub_lt_mul (hρ.mono fun n h => h.1) hl hzy R 1 hδ, eventually_mul_add_mul_norm_sub_lt_mul (hρ.mono fun n h => h.1) hl hzy 0 1 hδδ,
      eventually_norm_sub_lt_of_tendsto_norm_sub_div hs.tendsto_center hρ hzy (show 0 < τ / 4 by positivity)]
      with n hn hLn hcn hnk hρn hun hg1 hg2 hg3
    have hcov := setIntegral_eq_setIntegral_preimage_affineRescale (u n) (z n) (lam n) c (L n) (hs.scale_pos n) hc (fun h => (hLn h).1) _
      (measurableSet_closedBall (x := z n) (ε := R * lam n))
    have hI : (∫ x in closedBall (z n) (R * lam n), u n x) = ∫ y in E n, chartDensity u z lam L n y := hcov
    have hcl : closedBall (y n) (δ * ρ n) ⊆ ball z₀ τ := by
      intro q hq
      rw [mem_closedBall, dist_eq_norm] at hq
      rw [mem_ball, dist_eq_norm]
      have : δ * ρ n ≤ τ / 4 := by nlinarith [hρn.1, hρn.2]
      have h4 := norm_add_le (q - y n) (y n - z₀)
      rw [sub_add_sub_cancel] at h4
      linarith
    have hiA := integrableOn_ball_of_closedBall_subset hun.1 hcl
    have hsub : closedBall (z n) (R * lam n) ⊆ ball (y n) (δ * ρ n) := by
      intro q hq
      rw [mem_closedBall, dist_eq_norm] at hq
      rw [mem_ball, dist_eq_norm]
      have h4 := norm_add_le (q - z n) (z n - y n)
      rw [sub_add_sub_cancel] at h4
      linarith
    have hdiff := setIntegral_sdiff measurableSet_closedBall hiA hsub
    have hDsub : ball (y n) (δ * ρ n) \ closedBall (z n) (R * lam n) ⊆
        annulus (z n) (R₁ * lam n) (δ₁ * ρ n) := by
      intro q ⟨hq1, hq2⟩
      rw [mem_ball, dist_eq_norm] at hq1
      rw [mem_closedBall, dist_eq_norm, not_le] at hq2
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have h4 := norm_add_le (q - y n) (y n - z n)
        rw [sub_add_sub_cancel, norm_sub_rev (y n)] at h4
        nlinarith
      · rw [mem_closedBall, dist_eq_norm, not_le]
        have : R₁ * lam n ≤ R * lam n := mul_le_mul_of_nonneg_right hRR₁ (hs.scale_pos n).le
        linarith
    have hD : |∫ x in ball (y n) (δ * ρ n) \ closedBall (z n) (R * lam n), u n x| ≤ η := by
      refine (abs_integral_le_integral_abs).trans (le_trans ?_ hnk.2)
      exact setIntegral_mono_set hnk.1.abs (ae_of_all _ fun x => abs_nonneg _) hDsub.eventuallyLE
    obtain ⟨_, hlo, hhi⟩ := hn
    rw [hsφ] at hlo; rw [hsψ] at hhi
    rw [← hI] at hlo hhi
    rw [abs_le] at hcn hD hfφ hfψ ⊢
    constructor <;> linarith [hcn.1, hcn.2, hD.1, hD.2, hfφ.1, hfφ.2, hfψ.1, hfψ.2]
  obtain ⟨n, hn⟩ := hall.exists
  exact hn

theorem atom_lt_concentratedMass [l.NeBot] (hτ : 0 < τ) (hu : EventuallyContinuousNonnegOn l u (ball z₀ τ)) (hs : ShrinkingAffineChart l z lam L z₀ L₀)
    (hfi : Integrable f) (hM : TendstoDensityAddAtoms l (chartDensity u z lam L) f K m) {M : ℝ}
    (hρ : ∀ᶠ n in l, 0 < ρ n ∧ ρ n ≤ 1) (hl : Tendsto (fun n => lam n / ρ n) l (𝓝 0))
    (hzy : Tendsto (fun n => ‖z n - y n‖ / ρ n) l (𝓝 0)) {δ ε : ℝ} (hδ : 0 < δ) (hδτ : δ ≤ τ / 2)
    (hε : 0 < ε) (hH : ∀ᶠ n in l, |(∫ x in ball (y n) (δ * ρ n), u n x) - M| ≤ ε / 2 ∧
      ∀ z', ε < ∫ x in ball (y n) (δ * ρ n) \ ball z' (lam n / 2), u n x)
    {w : RealFourSpace} (hw : w ∈ K) : m w < M := by
  obtain ⟨-, hcw⟩ := atom_nonneg_and_massConcentratesAt hτ hu hs hfi hM hw
  obtain ⟨δ₀, hδ₀, hcc⟩ := hcw (ε / 4) (by positivity)
  set δ' := min δ₀ (1 / 2) with hδ'def
  have hδ' : 0 < δ' := by positivity
  obtain ⟨c, C, hc', hcC, hL⟩ := exists_eventually_norm_apply_bounds_of_tendsto hs.tendsto_linearPart hs.isInvertible_limitLinearPart
  have hall : ∀ᶠ n in l, m w < M := by
    filter_upwards [hcc δ' ⟨hδ', min_le_left _ _⟩, hH, hL, hρ, hu,
      eventually_mul_add_mul_norm_sub_lt_mul (hρ.mono fun n h => h.1) hl hzy (1 / 2 + C * ‖w‖) 1 hδ,
      eventually_norm_sub_lt_of_tendsto_norm_sub_div hs.tendsto_center hρ hzy (half_pos hτ)] with n h1 h2 h3 hρn hun hg1 hg3
    set x := affineRescale (z n) (lam n) (L n) w with hxdef
    have hlam := hs.scale_pos n
    have hxz : ‖x - z n‖ ≤ C * ‖w‖ * lam n := by
      rw [hxdef, affineRescale, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam.le]
      nlinarith [(h3 w).2]
    have hB : ball x (lam n / 2) ⊆ ball (y n) (δ * ρ n) := by
      intro q hq
      rw [mem_ball, dist_eq_norm] at hq ⊢
      have h4 := norm_add_le (q - x) (x - z n)
      have h5 := norm_add_le (q - z n) (z n - y n)
      rw [sub_add_sub_cancel] at h4 h5
      nlinarith
    have hcl : closedBall (y n) (δ * ρ n) ⊆ ball z₀ τ := by
      intro q hq
      rw [mem_closedBall, dist_eq_norm] at hq
      rw [mem_ball, dist_eq_norm]
      have : δ * ρ n ≤ τ / 2 := by nlinarith [hρn.1, hρn.2]
      have h4 := norm_add_le (q - y n) (y n - z₀)
      rw [sub_add_sub_cancel] at h4
      linarith
    have hiA := integrableOn_ball_of_closedBall_subset hun.1 hcl
    have hdiff := setIntegral_sdiff measurableSet_ball hiA hB
    have hmono : (∫ q in ball x (δ' * lam n), u n q) ≤ ∫ q in ball x (lam n / 2), u n q := by
      refine setIntegral_mono_set (hiA.mono_set hB) ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
        exact hun.2 q (hcl (ball_subset_closedBall (hB hq)))
      · refine (ball_subset_ball ?_).eventuallyLE
        have : δ' ≤ 1 / 2 := min_le_right _ _
        nlinarith
    have h6 := h2.2 x
    rw [hdiff] at h6
    have h7 := abs_le.1 h1
    have h8 := abs_le.1 h2.1
    linarith [h7.1, h7.2, h8.1, h8.2]
  obtain ⟨n, hn⟩ := hall.exists
  exact hn

end MassConcentrationIdentity

theorem chartLimitMassIdentity_holds : ChartLimitMassIdentity := by
  intro ι l _ u z lam L z₀ L₀ τ f K m hτ hu hs _ hfi hM
  refine ⟨fun w hw => MassConcentrationIdentity.atom_nonneg_and_massConcentratesAt hτ hu hs hfi hM hw, fun y ρ M hρ hl hzy =>
    ⟨fun hC hN => MassConcentrationIdentity.concentratedMass_eq_integral_add_sum_atoms hτ hu hs hfi hM hρ hl hzy hC hN,
     fun δ ε hδ hδτ hε hH w hw => MassConcentrationIdentity.atom_lt_concentratedMass hτ hu hs hfi hM hρ hl hzy hδ hδτ hε hH hw⟩⟩

instance instFactMassIdentity : Fact ChartLimitMassIdentity := ⟨chartLimitMassIdentity_holds⟩

end MonopoleEquations
