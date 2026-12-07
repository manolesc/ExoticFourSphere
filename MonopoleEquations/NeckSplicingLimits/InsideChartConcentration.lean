import MonopoleEquations.NeckSplicingLimits.NeckRegionConcentration
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeConcentration

lemma volume_real_ball_eq_pow_mul (x : RealFourSpace) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, Measure.addHaar_ball _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def]

section
variable {ι J : Type} [Fintype J] [DecidableEq J] {l : Ultrafilter ι} {par : J → Option J}
  {att base : J → RealFourSpace} {z : J → ι → RealFourSpace} {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace}
  {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace} {u : J → ι → RealFourSpace → ℝ} {u' : J → RealFourSpace → ℝ} {v₀ : J} {y : ι → RealFourSpace}
  {μ : ι → ℝ} {M : ι → RealFourSpace →L[ℝ] RealFourSpace} {M₀ : RealFourSpace →L[ℝ] RealFourSpace}
  (hT : AffineChartForest (l : Filter ι) par att base z lam L L₀)
  (hA : ForestDensityProfiles (l : Filter ι) par att base z lam L u u')
  (hS : ShrinkingAffineChart (l : Filter ι) y μ M (base v₀) M₀)
include hT hA hS

lemma exists_abs_le_near_of_not_mem_childAttachmentPoints (v : J) (ξ₀ : RealFourSpace) (hK : ξ₀ ∉ childAttachmentPoints par att v) :
    ∃ ε > 0, ∃ b : ℝ, ∀ᶠ n in (l : Filter ι), ∀ x ∈ closedBall ξ₀ ε,
      |lam v n ^ 4 * u v n (affineRescale (z v n) (lam v n) (L v n) x)| ≤ b := by
  have hfin : (childAttachmentPoints par att v).Finite := (Set.toFinite _).image att
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl ξ₀ hK
  have hKs : closedBall ξ₀ (ε / 2) ⊆ (childAttachmentPoints par att v)ᶜ :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hconv := hA.tendstoUniformlyOn_rescaledDensity v _ hKs (isCompact_closedBall _ _)
  have hun := Metric.tendstoUniformlyOn_iff.1 hconv 1 one_pos
  obtain ⟨ρ, hρ, hc⟩ := hA.exists_continuousOn_ball v
  set K' : ℝ := (‖L₀ v‖ + 1) * (‖ξ₀‖ + ε / 2) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have e1 : ∀ᶠ n in (l : Filter ι), ‖L v n‖ < ‖L₀ v‖ + 1 :=
    (hT.shrinkingAffineChart v).tendsto_linearPart.norm.eventually (gt_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in (l : Filter ι), dist (z v n) (base v) < ρ / 2 :=
    (Metric.tendsto_nhds.1 (hT.shrinkingAffineChart v).tendsto_center) (ρ / 2) (by positivity)
  have e3 : ∀ᶠ n in (l : Filter ι), lam v n < ρ / (2 * (K' + 1)) :=
    (hT.shrinkingAffineChart v).tendsto_scale_zero.eventually_lt_const (by positivity)
  have hcont : ∀ᶠ n in (l : Filter ι), ContinuousOn
      (fun x => lam v n ^ 4 * u v n (affineRescale (z v n) (lam v n) (L v n) x)) (closedBall ξ₀ (ε / 2)) := by
    filter_upwards [hc, e1, e2, e3] with n hcn h1 h2 h3
    refine continuousOn_const.mul (hcn.comp (by unfold affineRescale; fun_prop) fun x hx => ?_)
    rw [mem_closedBall] at hx
    rw [mem_ball, affineRescale, dist_eq_norm]
    have hx' : ‖x‖ ≤ ‖ξ₀‖ + ε / 2 := by
      have := norm_le_norm_add_norm_sub' x ξ₀
      rw [← dist_eq_norm] at this; linarith
    have hl := (hT.shrinkingAffineChart v).scale_pos n
    have b1 : ‖lam v n • L v n x‖ ≤ lam v n * K' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (((L v n).le_opNorm x).trans
        (mul_le_mul h1.le hx' (norm_nonneg _) (by positivity))) hl.le
    have b2 : lam v n * K' < ρ / 2 := by
      calc lam v n * K' ≤ lam v n * (K' + 1) := by nlinarith
        _ < ρ / (2 * (K' + 1)) * (K' + 1) := mul_lt_mul_of_pos_right h3 (by positivity)
        _ = ρ / 2 := by field_simp
    rw [dist_eq_norm] at h2
    calc ‖z v n + lam v n • L v n x - base v‖ = ‖(z v n - base v) + lam v n • L v n x‖ := by
          congr 1; abel
      _ ≤ ‖z v n - base v‖ + ‖lam v n • L v n x‖ := norm_add_le _ _
      _ < ρ := by linarith
  obtain ⟨n0, hn0c, hn0u⟩ := (hcont.and hun).exists
  obtain ⟨b0, hb0⟩ := (isCompact_closedBall ξ₀ (ε / 2)).exists_bound_of_continuousOn hn0c
  refine ⟨ε / 2, by positivity, b0 + 2, ?_⟩
  filter_upwards [hun] with n hn x hx
  have a1 := hn x hx
  have a2 := hn0u x hx
  have a3 := hb0 x hx
  rw [Real.dist_eq] at a1 a2
  rw [Real.norm_eq_abs] at a3
  have := abs_sub_abs_le_abs_sub (lam v n ^ 4 * u v n (affineRescale (z v n) (lam v n) (L v n) x)) (u' v x)
  have := abs_sub_abs_le_abs_sub (u' v x) (lam v n0 ^ 4 * u v n0 (affineRescale (z v n0) (lam v n0) (L v n0) x))
  rw [abs_sub_comm] at a1
  linarith

lemma concentratesNear_of_inside_chart (v : J) (hv : IsDescendant par v v₀)
    (ht : Tendsto (fun n => μ n / lam v n) l (𝓝 0)) (C : ℝ)
    (hC : ∀ᶠ n in (l : Filter ι), ‖y n - z v n‖ / lam v n ≤ C)
    (IH : ∀ c, par c = some v → Tendsto (fun n => μ n / parentScale par lam c n) l (𝓝 0) →
      Tendsto (fun n => ‖y n - z c n‖ / parentScale par lam c n) l (𝓝 0) → ConcentratesNear l (u v₀) y μ) :
    ConcentratesNear l (u v₀) y μ := by
  have hl := (hT.shrinkingAffineChart v).scale_pos
  obtain ⟨hLi, hevL⟩ := tendsto_ringInverse_of_isInvertible (l : Filter ι) (L v) (L₀ v) (hT.shrinkingAffineChart v).tendsto_linearPart (hT.shrinkingAffineChart v).isInvertible_limitLinearPart
  set ξ : ι → RealFourSpace := fun n => Ring.inverse (L v n) ((lam v n)⁻¹ • (y n - z v n)) with hξdef
  have eLi : ∀ᶠ n in (l : Filter ι), ‖Ring.inverse (L v n)‖ < ‖Ring.inverse (L₀ v)‖ + 1 :=
    hLi.norm.eventually (gt_mem_nhds (by linarith))
  have hnw : ∀ n, ‖(lam v n)⁻¹ • (y n - z v n)‖ = ‖y n - z v n‖ / lam v n := fun n => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hl n), inv_mul_eq_div]
  obtain ⟨ξ₀, hξ⟩ := exists_tendsto_of_eventually_norm_le l ξ ((‖Ring.inverse (L₀ v)‖ + 1) * C) (by
    filter_upwards [eLi, hC] with n h1 h2
    calc ‖ξ n‖ ≤ ‖Ring.inverse (L v n)‖ * ‖(lam v n)⁻¹ • (y n - z v n)‖ := (Ring.inverse (L v n)).le_opNorm _
      _ ≤ (‖Ring.inverse (L₀ v)‖ + 1) * ‖(lam v n)⁻¹ • (y n - z v n)‖ :=
          mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hnw]; exact h2) (by positivity))
  have key : ∀ᶠ n in (l : Filter ι), y n = affineRescale (z v n) (lam v n) (L v n) (ξ n) := by
    filter_upwards [hevL] with n hn
    simp only [hξdef, affineRescale, (hn _).1, smul_smul, mul_inv_cancel₀ (hl n).ne', one_smul]
    abel
  by_cases hk : ∃ c, par c = some v ∧ att c = ξ₀
  · obtain ⟨c, hc, hca⟩ := hk
    have hpl : ∀ n, parentScale par lam c n = lam v n := fun n => by simp [parentScale, hc]
    refine IH c hc (by simpa [hpl] using ht) ?_
    obtain ⟨-, -, -, yc, hyc, hzc⟩ := hT.compatible_of_parent c v hc
    have hT2 : Tendsto (fun n => ‖L v n (ξ n - yc n)‖) (l : Filter ι) (𝓝 0) := by
      have := (isBoundedBilinearMap_apply.continuous.tendsto (L₀ v, ξ₀ - att c)).comp
        ((hT.shrinkingAffineChart v).tendsto_linearPart.prodMk_nhds (hξ.sub hyc))
      rw [hca, sub_self, map_zero] at this
      simpa using this.norm
    refine hT2.congr' ?_
    filter_upwards [hzc, key] with n h1 h2
    rw [h1]
    conv_rhs => rw [h2]
    simp only [affineRescale, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hl n)]
    rw [hpl]
    field_simp [(hl n).ne']
  · push Not at hk
    have hK : ξ₀ ∉ childAttachmentPoints par att v := by
      rintro ⟨c, hc, hca⟩; exact hk c hc hca
    obtain ⟨ε, hε, b, hb⟩ := exists_abs_le_near_of_not_mem_childAttachmentPoints hT hA hS v ξ₀ hK
    obtain ⟨τ, hτ, hI⟩ := exists_integrableOn_closedBall_base hA v₀
    apply concentratesNear_of_integral_abs_le _ _ _ _ hS.scale_pos
    intro R hR η hη
    set K : ℝ := ‖Ring.inverse (L₀ v)‖ + 1 with hKdef
    have hK0 : 0 < K := by positivity
    set V : ℝ := volume.real (ball (0 : RealFourSpace) 1)
    have eμ := eventually_lt_mul_of_tendsto_div_zero (l : Filter ι) hl ht (k := ε / (4 * R * K)) (by positivity)
    have eξ := (Metric.tendsto_nhds.1 hξ) (ε / 2) (by positivity)
    have eS := eventually_closedBall_subset_closedBall (l : Filter ι) hS.tendsto_center hτ (s := fun n => R * μ n) (by
      have := (hS.tendsto_scale_zero.const_mul R).eventually_lt_const (show R * 0 < τ / 2 by simpa using hτ)
      exact this.mono fun n hn => hn.le)
    have hV : Tendsto (fun n => b * R ^ 4 * V * (μ n / lam v n) ^ 4) (l : Filter ι) (𝓝 0) := by
      simpa using (ht.pow 4).const_mul (b * R ^ 4 * V)
    have eV := hV.eventually_lt_const hη
    have hu := density_eq_of_isDescendant hA hv
    filter_upwards [hb, eμ, eξ, eS, eV, eLi, hevL, hI] with n hbn a1 a2 a3 a4 a5 a6 a7
    have hsub : ball (y n) (R * μ n) ⊆ closedBall (base v₀) τ := ball_subset_closedBall.trans a3
    refine ⟨a7.mono_set hsub, ?_⟩
    have hpt : ∀ x' ∈ ball (y n) (R * μ n), ‖|u v₀ n x'|‖ ≤ b / lam v n ^ 4 := by
      intro x' hx'
      rw [mem_ball, dist_eq_norm] at hx'
      set x := Ring.inverse (L v n) ((lam v n)⁻¹ • (x' - z v n)) with hxdef
      have hsplit : x = ξ n + Ring.inverse (L v n) ((lam v n)⁻¹ • (x' - y n)) := by
        rw [hxdef, hξdef]; simp only; rw [← map_add, ← smul_add]; congr 2; abel
      have c1 : ‖Ring.inverse (L v n) ((lam v n)⁻¹ • (x' - y n))‖ ≤ ε / 4 := by
        calc ‖Ring.inverse (L v n) ((lam v n)⁻¹ • (x' - y n))‖
            ≤ ‖Ring.inverse (L v n)‖ * ‖(lam v n)⁻¹ • (x' - y n)‖ := (Ring.inverse (L v n)).le_opNorm _
          _ ≤ K * ((lam v n)⁻¹ * (R * μ n)) := by
              rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hl n)]
              exact mul_le_mul a5.le (mul_le_mul_of_nonneg_left hx'.le (inv_nonneg.2 (hl n).le))
                (mul_nonneg (inv_nonneg.2 (hl n).le) (norm_nonneg _)) hK0.le
          _ ≤ K * ((lam v n)⁻¹ * (R * (ε / (4 * R * K) * lam v n))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left a1.le hR.le) (inv_nonneg.2 (hl n).le)) hK0.le
          _ = ε / 4 := by field_simp [(hl n).ne']
      have hxK : x ∈ closedBall ξ₀ ε := by
        rw [mem_closedBall, hsplit, dist_eq_norm]
        rw [dist_eq_norm] at a2
        calc ‖ξ n + Ring.inverse (L v n) ((lam v n)⁻¹ • (x' - y n)) - ξ₀‖
            = ‖(ξ n - ξ₀) + Ring.inverse (L v n) ((lam v n)⁻¹ • (x' - y n))‖ := by congr 1; abel
          _ ≤ ‖ξ n - ξ₀‖ + ‖Ring.inverse (L v n) ((lam v n)⁻¹ • (x' - y n))‖ := norm_add_le _ _
          _ ≤ ε := by linarith
      have hx'eq : affineRescale (z v n) (lam v n) (L v n) x = x' := by
        simp only [hxdef, affineRescale, (a6 _).1, smul_smul, mul_inv_cancel₀ (hl n).ne', one_smul]
        abel
      have := hbn x hxK
      rw [hx'eq, hu, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ lam v n ^ 4)] at this
      rw [Real.norm_eq_abs, abs_abs, le_div_iff₀ (pow_pos (hl n) 4)]
      linarith
    have hI2 := norm_setIntegral_le_of_norm_le_const
      (measure_ball_lt_top (μ := (volume : Measure RealFourSpace))) hpt
    rw [Real.norm_eq_abs, volume_real_ball_eq_pow_mul _ (mul_nonneg hR.le (hS.scale_pos n).le)] at hI2
    have heq : b / lam v n ^ 4 * ((R * μ n) ^ 4 * V) = b * R ^ 4 * V * (μ n / lam v n) ^ 4 := by
      field_simp [(hl n).ne']
    linarith [le_abs_self (∫ x in ball (y n) (R * μ n), |u v₀ n x|)]

end

end BubbleTreeConcentration
end MonopoleEquations
