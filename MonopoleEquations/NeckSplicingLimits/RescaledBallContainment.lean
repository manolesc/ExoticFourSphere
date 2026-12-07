import MonopoleEquations.NeckSplicingLimits.DescendantRescaleDistance
open scoped Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeDisjointness
variable {ι J : Type} {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
  {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace}

lemma eventually_ball_subset_ball_parent (hT : AffineChartForest l par att base z lam L L₀) {a b : J} (hab : par a = some b) (S : ℝ)
    (hS : 0 ≤ S) : ∃ S' ≥ 0, ∀ᶠ n in l, ball (z a n) (S * lam a n) ⊆ ball (z b n) (S' * lam b n) := by
  obtain ⟨-, -, hr, y, hy, hz⟩ := hT.compatible_of_parent a b hab
  have hy1 : ∀ᶠ n in l, ‖y n‖ ≤ ‖att a‖ + 1 := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hy).eventually (gt_mem_nhds one_pos)]
      with n hn
    have := norm_le_insert' (y n) (att a); linarith
  have hr1 : ∀ᶠ n in l, lam a n / lam b n < 1 := hr.eventually (gt_mem_nhds one_pos)
  refine ⟨(‖L₀ b‖ + 1) * (‖att a‖ + 1) + S, by positivity, ?_⟩
  filter_upwards [hy1, hr1, hz, eventually_norm_le_norm_add_one_of_tendsto (hT.shrinkingAffineChart b).tendsto_linearPart] with n h1 h2 h3 h4
  intro x hx
  have hb := (hT.shrinkingAffineChart b).scale_pos n
  have hlt : lam a n < lam b n := by rwa [div_lt_one hb] at h2
  rw [mem_ball] at hx ⊢
  have hd : dist (z a n) (z b n) ≤ lam b n * ((‖L₀ b‖ + 1) * (‖att a‖ + 1)) := by
    rw [h3, dist_affineRescale_center _ _ hb]
    gcongr
    calc ‖L b n (y n)‖ ≤ ‖L b n‖ * ‖y n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L₀ b‖ + 1) * (‖att a‖ + 1) := by gcongr
  have hSl : S * lam a n ≤ S * lam b n := by gcongr
  calc dist x (z b n) ≤ dist x (z a n) + dist (z a n) (z b n) := dist_triangle _ _ _
    _ < S * lam a n + lam b n * ((‖L₀ b‖ + 1) * (‖att a‖ + 1)) := by linarith
    _ ≤ ((‖L₀ b‖ + 1) * (‖att a‖ + 1) + S) * lam b n := by nlinarith

lemma exists_eventually_ball_subset_ball_of_isDescendant (hT : AffineChartForest l par att base z lam L L₀) {w c : J} (h : IsDescendant par w c) :
    ∀ S ≥ 0, ∃ R, ∀ᶠ n in l, ball (z w n) (S * lam w n) ⊆ ball (z c n) (R * lam c n) := by
  unfold IsDescendant at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun S _ => ⟨S, Eventually.of_forall fun _ => subset_rfl⟩
  | head hab hb ih =>
    intro S hS
    obtain ⟨S', hS', h1⟩ := eventually_ball_subset_ball_parent hT hab S hS
    obtain ⟨R, h2⟩ := ih S' hS'
    exact ⟨R, (h1.and h2).mono fun n hn => hn.1.trans hn.2⟩

lemma exists_eventually_image_affineRescale_subset_ball (hT : AffineChartForest l par att base z lam L L₀) (w : J) {K : Set RealFourSpace} (hK : IsCompact K) :
    ∃ S ≥ 0, ∀ᶠ n in l, affineRescale (z w n) (lam w n) (L w n) '' K ⊆ ball (z w n) (S * lam w n) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  refine ⟨(‖L₀ w‖ + 1) * max B 0 + 1, by positivity, ?_⟩
  filter_upwards [eventually_norm_le_norm_add_one_of_tendsto (hT.shrinkingAffineChart w).tendsto_linearPart] with n hn
  rintro _ ⟨k, hk, rfl⟩
  have hp := (hT.shrinkingAffineChart w).scale_pos n
  rw [mem_ball, dist_affineRescale_center _ _ hp]
  have : ‖L w n k‖ ≤ (‖L₀ w‖ + 1) * max B 0 :=
    calc ‖L w n k‖ ≤ ‖L w n‖ * ‖k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L₀ w‖ + 1) * max B 0 := by gcongr; exact (hB k hk).trans (le_max_left _ _)
  nlinarith

lemma eventually_ball_subset_ball_attachingPoint (hT : AffineChartForest l par att base z lam L L₀) {c u : J} (hc : par c = some u) (R δ : ℝ)
    (hδ : 0 < δ) : ∀ᶠ n in l, ball (z c n) (R * lam c n) ⊆
      ball (affineRescale (z u n) (lam u n) (L u n) (att c)) (δ * lam u n) := by
  obtain ⟨-, -, hr, y, hy, hz⟩ := hT.compatible_of_parent c u hc
  have hA : 0 < ‖L₀ u‖ + 1 := by positivity
  have h1 : ∀ᶠ n in l, R * (lam c n / lam u n) < δ / 2 := by
    have := hr.const_mul R; rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ n in l, ‖y n - att c‖ < δ / 2 / (‖L₀ u‖ + 1) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hy).eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2, hz, eventually_norm_le_norm_add_one_of_tendsto (hT.shrinkingAffineChart u).tendsto_linearPart] with n h1 h2 h3 h4
  intro x hx
  have hp := (hT.shrinkingAffineChart u).scale_pos n
  rw [mem_ball] at hx ⊢
  have e1 : R * lam c n = R * (lam c n / lam u n) * lam u n := by field_simp
  have hd : dist (z c n) (affineRescale (z u n) (lam u n) (L u n) (att c)) < lam u n * (δ / 2) := by
    rw [h3, dist_affineRescale_eq_mul_norm _ _ hp]
    gcongr
    calc ‖L u n (y n - att c)‖ ≤ ‖L u n‖ * ‖y n - att c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L₀ u‖ + 1) * ‖y n - att c‖ := by gcongr
      _ < (‖L₀ u‖ + 1) * (δ / 2 / (‖L₀ u‖ + 1)) := by gcongr
      _ = δ / 2 := by field_simp
  have h5 : R * (lam c n / lam u n) * lam u n ≤ δ / 2 * lam u n := by gcongr
  calc dist x _ ≤ dist x (z c n) + dist (z c n) (affineRescale (z u n) (lam u n) (L u n) (att c)) :=
        dist_triangle _ _ _
    _ < δ * lam u n := by linarith

lemma eventually_image_subset_ball_attachingPoint_of_isDescendant (hT : AffineChartForest l par att base z lam L L₀) {c u x : J} (hc : par c = some u)
    (hx : IsDescendant par x c) {K : Set RealFourSpace} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, affineRescale (z x n) (lam x n) (L x n) '' K ⊆
      ball (affineRescale (z u n) (lam u n) (L u n) (att c)) (δ * lam u n) := by
  obtain ⟨S, hS, h1⟩ := exists_eventually_image_affineRescale_subset_ball hT x hK
  obtain ⟨R, h2⟩ := exists_eventually_ball_subset_ball_of_isDescendant hT hx S hS
  filter_upwards [h1, h2, eventually_ball_subset_ball_attachingPoint hT hc R δ hδ] with n a b d
  exact a.trans (b.trans d)

end BubbleTreeDisjointness
end MonopoleEquations
