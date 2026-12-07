import MonopoleEquations.ThinTubeGluing.TubeNormalizedIntegral
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

theorem norm_add_add_sq_le {W : Type} [NormedAddCommGroup W] (a b c : W) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h := norm_add₃_le (a := a) (b := b) (c := c)
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

theorem apply_eq_map_comp_of_tendsto {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (g : RealFourSpace → W) (hg : Continuous g) (w : ℕ → RealFourSpace → W)
    (hw : ∀ K, IsCompact K → Tendsto (fun n => integralJetNormSq K 0 (w n - g)) atTop (𝓝 0))
    (t : ℕ → RealFourSpace → RealFourSpace) (ht : ∀ n, Isometry (t n)) (htm : ∀ n, MeasurePreserving (t n) volume volume)
    (τ : RealFourSpace → RealFourSpace) (hτ : Continuous τ) (hlim : ∀ x, Tendsto (fun n => t n x) atTop (𝓝 (τ x)))
    (A : W →L[ℝ] W) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (hrel : ∀ K, IsCompact K → ∀ᶠ n in atTop, ContinuousOn (w n) K ∧ ∀ x ∈ K, w n x = A (w n (t n x))) :
    ∀ x, g x = A (g (τ x)) := by
  intro x₀
  set B := closedBall x₀ 1 with hB
  set K' := closedBall (τ x₀) 2 with hK'
  have cB : IsCompact B := isCompact_closedBall _ _
  have cK' : IsCompact K' := isCompact_closedBall _ _
  set F : RealFourSpace → ℝ := fun x => ‖g x - A (g (τ x))‖ ^ 2 with hF
  have hFc : Continuous F := ((hg.sub (A.continuous.comp (hg.comp hτ))).norm.pow 2)
  have hτL : ∀ x, dist (τ x) (τ x₀) ≤ dist x x₀ := by
    intro x
    have h := ((hlim x).dist (hlim x₀))
    exact le_of_tendsto' h fun n => ((ht n).dist_eq x x₀).le
  have hnear : ∀ᶠ n in atTop, dist (t n x₀) (τ x₀) < 1 :=
    (tendsto_iff_dist_tendsto_zero.1 (hlim x₀)).eventually (gt_mem_nhds one_pos)
  have hmaps : ∀ᶠ n in atTop, MapsTo (t n) B K' := by
    filter_upwards [hnear] with n hn x hx
    rw [mem_closedBall] at hx ⊢
    calc dist (t n x) (τ x₀) ≤ dist (t n x) (t n x₀) + dist (t n x₀) (τ x₀) := dist_triangle _ _ _
      _ = dist x x₀ + dist (t n x₀) (τ x₀) := by rw [(ht n).dist_eq]
      _ ≤ 2 := by linarith
  obtain ⟨G, hG⟩ := cK'.exists_bound_of_continuousOn hg.continuousOn
  have h3 : Tendsto (fun n => ∫ x in B, ‖g (t n x) - g (τ x)‖ ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict B) (l := atTop)
      (F := fun n x => ‖g (t n x) - g (τ x)‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (2 * G) ^ 2)
      (Eventually.of_forall fun n =>
        (((hg.comp (ht n).continuous).sub (hg.comp hτ)).norm.pow 2).aestronglyMeasurable) ?_
      ((continuous_const.continuousOn).integrableOn_compact cB) ?_
    · simpa using this
    · filter_upwards [hmaps] with n hn
      refine ae_restrict_of_forall_mem cB.measurableSet fun x hx => ?_
      have h1 : ‖g (t n x)‖ ≤ G := hG _ (hn hx)
      have h2 : ‖g (τ x)‖ ≤ G := hG _ (by
        rw [mem_closedBall]; have := hτL x; rw [mem_closedBall] at hx; linarith)
      have h4 : ‖g (t n x) - g (τ x)‖ ≤ 2 * G := (norm_sub_le _ _).trans (by linarith)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) h4 2
    · refine ae_of_all _ fun x => ?_
      have h1 := (hg.tendsto (τ x)).comp (hlim x)
      have h2 : Tendsto (fun n => g (t n x) - g (τ x)) atTop (𝓝 0) := by
        simpa using h1.sub_const (g (τ x))
      simpa using (h2.norm.pow 2)
  have hmain : ∀ᶠ n in atTop, (∫ x in B, F x) ≤
      3 * integralJetNormSq B 0 (w n - g) + 3 * integralJetNormSq K' 0 (w n - g) + 3 * ∫ x in B, ‖g (t n x) - g (τ x)‖ ^ 2 := by
    filter_upwards [hrel (B ∪ K') (cB.union cK'), hmaps] with n ⟨hwc, hwr⟩ hn
    have hwB : ContinuousOn (w n) B := hwc.mono subset_union_left
    have hwK : ContinuousOn (w n) K' := hwc.mono subset_union_right
    have i1 : IntegrableOn (fun x => ‖g x - w n x‖ ^ 2) B :=
      ((hg.continuousOn.sub hwB).norm.pow 2).integrableOn_compact cB
    have i2 : IntegrableOn (fun x => ‖w n (t n x) - g (t n x)‖ ^ 2) B :=
      (((hwK.comp (ht n).continuous.continuousOn hn).sub
        (hg.comp (ht n).continuous).continuousOn).norm.pow 2).integrableOn_compact cB
    have i3 : IntegrableOn (fun x => ‖g (t n x) - g (τ x)‖ ^ 2) B :=
      ((((hg.comp (ht n).continuous).sub (hg.comp hτ)).norm.pow 2).continuousOn).integrableOn_compact cB
    have hpt : ∀ x ∈ B, F x ≤ 3 * ‖g x - w n x‖ ^ 2 + 3 * ‖w n (t n x) - g (t n x)‖ ^ 2 +
        3 * ‖g (t n x) - g (τ x)‖ ^ 2 := by
      intro x hx
      have he : g x - A (g (τ x)) = (g x - w n x) + A (w n (t n x) - g (t n x)) +
          A (g (t n x) - g (τ x)) := by
        rw [map_sub, map_sub, ← hwr x (subset_union_left hx)]
        abel
      have := norm_add_add_sq_le (g x - w n x) (A (w n (t n x) - g (t n x))) (A (g (t n x) - g (τ x)))
      rw [hA, hA, ← he] at this
      exact this
    have e1 : integralJetNormSq B 0 (w n - g) = ∫ x in B, ‖g x - w n x‖ ^ 2 := by
      rw [integralJetNormSq_zero]; congr 1; ext x; rw [Pi.sub_apply, norm_sub_rev]
    have e2 : (∫ x in B, ‖w n (t n x) - g (t n x)‖ ^ 2) ≤ integralJetNormSq K' 0 (w n - g) := by
      rw [integralJetNormSq_zero]
      exact setIntegral_comp_le_of_mapsTo (t n) (ht n) (htm n) cB.measurableSet cK' (fun y => ‖(w n - g) y‖ ^ 2)
        ((hwK.sub hg.continuousOn).norm.pow 2) (fun _ _ => by positivity) hn
    have i12 : IntegrableOn (fun x => 3 * ‖g x - w n x‖ ^ 2 +
        3 * ‖w n (t n x) - g (t n x)‖ ^ 2) B := by exact (i1.const_mul 3).add (i2.const_mul 3)
    have i123 : IntegrableOn (fun x => 3 * ‖g x - w n x‖ ^ 2 + 3 * ‖w n (t n x) - g (t n x)‖ ^ 2 +
        3 * ‖g (t n x) - g (τ x)‖ ^ 2) B := by exact i12.add (i3.const_mul 3)
    calc (∫ x in B, F x) ≤ ∫ x in B, (3 * ‖g x - w n x‖ ^ 2 + 3 * ‖w n (t n x) - g (t n x)‖ ^ 2 +
          3 * ‖g (t n x) - g (τ x)‖ ^ 2) :=
          setIntegral_mono_on (hFc.continuousOn.integrableOn_compact cB)
            i123 cB.measurableSet hpt
      _ = 3 * (∫ x in B, ‖g x - w n x‖ ^ 2) + 3 * (∫ x in B, ‖w n (t n x) - g (t n x)‖ ^ 2) +
          3 * ∫ x in B, ‖g (t n x) - g (τ x)‖ ^ 2 := by
          rw [integral_add i12 (i3.const_mul 3), integral_add (i1.const_mul 3) (i2.const_mul 3),
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ _ := by rw [e1]; linarith
  have hlimR : Tendsto (fun n => 3 * integralJetNormSq B 0 (w n - g) + 3 * integralJetNormSq K' 0 (w n - g) +
      3 * ∫ x in B, ‖g (t n x) - g (τ x)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((hw B cB).const_mul 3).add ((hw K' cK').const_mul 3)).add (h3.const_mul 3)
  have hle : (∫ x in B, F x) ≤ 0 := ge_of_tendsto hlimR hmain
  have hFi : IntegrableOn F B := hFc.continuousOn.integrableOn_compact cB
  have hz : (∫ x in B, F x) = 0 :=
    le_antisymm hle (setIntegral_nonneg cB.measurableSet fun x _ => by positivity)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => by positivity) hFi).1 hz
  have hae' : F =ᵐ[volume.restrict (ball x₀ 1)] 0 :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae
  have h0 := Measure.eqOn_open_of_ae_eq hae' isOpen_ball hFc.continuousOn continuousOn_const
    (mem_ball_self one_pos)
  simp only [hF, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    norm_eq_zero] at h0
  exact sub_eq_zero.1 h0

end PeriodicTubeKernelCompactness
end MonopoleEquations
