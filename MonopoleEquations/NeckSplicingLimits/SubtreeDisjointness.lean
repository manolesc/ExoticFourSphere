import MonopoleEquations.NeckSplicingLimits.RescaledBallContainment
open scoped Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeDisjointness
variable {ι J : Type} {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
  {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace}

lemma base_eq_of_isDescendant (hT : AffineChartForest l par att base z lam L L₀) {v w : J} (h : IsDescendant par v w) :
    base v = base w := by
  unfold IsDescendant at h
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hT.compatible_of_parent _ _ hbc).1

lemma eventually_disjoint_image_ball (hT : AffineChartForest l par att base z lam L L₀) (u : J) {K : Set RealFourSpace} (hK : IsCompact K) {a : RealFourSpace}
    (ha : a ∉ K) : ∃ δ > 0, ∀ᶠ n in l, Disjoint (affineRescale (z u n) (lam u n) (L u n) '' K)
      (ball (affineRescale (z u n) (lam u n) (L u n) a) (δ * lam u n)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl a ha
  obtain ⟨C, hC, hL⟩ := exists_eventually_norm_le_mul_norm_apply_of_isInvertible (hT.shrinkingAffineChart u).tendsto_linearPart (hT.shrinkingAffineChart u).isInvertible_limitLinearPart
  refine ⟨r / C, by positivity, ?_⟩
  filter_upwards [hL] with n hn
  rw [Set.disjoint_left]
  rintro _ ⟨k, hk, rfl⟩ hmem
  have hp := (hT.shrinkingAffineChart u).scale_pos n
  rw [mem_ball, dist_affineRescale_eq_mul_norm _ _ hp] at hmem
  have hkr : r ≤ ‖k - a‖ := by
    by_contra hlt
    exact hball (by rw [mem_ball, dist_eq_norm]; linarith) hk
  have h1 : ‖k - a‖ ≤ C * ‖L u n (k - a)‖ := hn _
  have h2 : r / C ≤ ‖L u n (k - a)‖ := by rw [div_le_iff₀ hC]; linarith
  nlinarith

lemma eventually_disjoint_balls (hT : AffineChartForest l par att base z lam L L₀) (u : J) {a a' : RealFourSpace} (ha : a ≠ a') :
    ∃ δ > 0, ∀ᶠ n in l, Disjoint (ball (affineRescale (z u n) (lam u n) (L u n) a) (δ * lam u n))
      (ball (affineRescale (z u n) (lam u n) (L u n) a') (δ * lam u n)) := by
  obtain ⟨C, hC, hL⟩ := exists_eventually_norm_le_mul_norm_apply_of_isInvertible (hT.shrinkingAffineChart u).tendsto_linearPart (hT.shrinkingAffineChart u).isInvertible_limitLinearPart
  have hr : 0 < ‖a - a'‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  refine ⟨‖a - a'‖ / (2 * C), by positivity, ?_⟩
  filter_upwards [hL] with n hn
  have hp := (hT.shrinkingAffineChart u).scale_pos n
  apply Metric.ball_disjoint_ball
  rw [dist_affineRescale_eq_mul_norm _ _ hp]
  have h1 : ‖a - a'‖ ≤ C * ‖L u n (a - a')‖ := hn _
  have h2 : ‖a - a'‖ / C ≤ ‖L u n (a - a')‖ := by rw [div_le_iff₀ hC]; linarith
  have e : ‖a - a'‖ / (2 * C) * lam u n + ‖a - a'‖ / (2 * C) * lam u n = lam u n * (‖a - a'‖ / C) := by
    field_simp; ring
  rw [e]; gcongr

lemma eventually_disjoint_image_of_isDescendant (hT : AffineChartForest l par att base z lam L L₀) {c u x : J} (hc : par c = some u)
    (hx : IsDescendant par x c) {K K' : Set RealFourSpace} (hK : IsCompact K) (hKc : att c ∉ K) (hK' : IsCompact K') :
    ∀ᶠ n in l, Disjoint (affineRescale (z u n) (lam u n) (L u n) '' K) (affineRescale (z x n) (lam x n) (L x n) '' K') := by
  obtain ⟨δ, hδ, h1⟩ := eventually_disjoint_image_ball hT u hK hKc
  filter_upwards [h1, eventually_image_subset_ball_attachingPoint_of_isDescendant hT hc hx hK' hδ] with n a b
  exact a.mono_right b

lemma eventually_disjoint_image_of_isDescendant_siblings (hT : AffineChartForest l par att base z lam L L₀) {u c c' v w : J} (hc : par c = some u)
    (hc' : par c' = some u) (hne : c ≠ c') (hv : IsDescendant par v c) (hw : IsDescendant par w c')
    {K K' : Set RealFourSpace} (hK : IsCompact K) (hK' : IsCompact K') :
    ∀ᶠ n in l, Disjoint (affineRescale (z v n) (lam v n) (L v n) '' K) (affineRescale (z w n) (lam w n) (L w n) '' K') := by
  obtain ⟨δ, hδ, h1⟩ := eventually_disjoint_balls hT u (hT.attachment_ne_of_siblings c c' u hne hc hc')
  filter_upwards [h1, eventually_image_subset_ball_attachingPoint_of_isDescendant hT hc hv hK hδ, eventually_image_subset_ball_attachingPoint_of_isDescendant hT hc' hw hK' hδ] with n a b d
  exact (a.mono_left b).mono_right d

end BubbleTreeDisjointness

open BubbleTreeDisjointness in
theorem vertexBodiesDisjoint_holds : VertexBodiesDisjoint := by
  intro ι J _ _ l par att base z lam L L₀ hT
  refine ⟨exists_root_isDescendant par hT.exists_depth_lt_of_parent, fun v w h => base_eq_of_isDescendant hT h, ?_⟩
  intro v w v₀ hne hv hw K K' hK hK' hKv hKw
  rcases isDescendant_or_isDescendant_or_exists_siblings par hv hw with h | h | ⟨u, c, c', hc, hc', hcc, h1, h2⟩
  · obtain ⟨c, hc, hvc⟩ := exists_child_isDescendant_of_isDescendant_of_ne par h hne
    exact (eventually_disjoint_image_of_isDescendant hT hc hvc hK' (fun hm => hKw hm ⟨c, hc, rfl⟩) hK).mono fun n hn => hn.symm
  · obtain ⟨c, hc, hwc⟩ := exists_child_isDescendant_of_isDescendant_of_ne par h (Ne.symm hne)
    exact eventually_disjoint_image_of_isDescendant hT hc hwc hK (fun hm => hKv hm ⟨c, hc, rfl⟩) hK'
  · exact eventually_disjoint_image_of_isDescendant_siblings hT hc hc' hcc h1 h2 hK hK'

instance instFactSubtreeDisjointness : Fact VertexBodiesDisjoint := ⟨vertexBodiesDisjoint_holds⟩

end MonopoleEquations
