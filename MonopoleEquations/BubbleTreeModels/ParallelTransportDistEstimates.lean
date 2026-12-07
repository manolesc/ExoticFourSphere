import MonopoleEquations.BubbleTreeModels.WeightDensityContinuity
import MonopoleEquations.BubbleTreeModels.SampleFunctionalBounds
import MonopoleEquations.BubbleTreeModels.LocalDistControlConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl

theorem exists_norm_sub_le_mul_of_contDiffOn_of_isCompact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ K, ∀ u' ∈ K, ‖f u - f u'‖ ≤ L * ‖u - u'‖ := by
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L f K := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx => ?_
    obtain ⟨L, t, ht, hL⟩ := ((hf x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  exact ⟨L, L.2, fun u hu u' hu' => by simpa [dist_eq_norm] using hL.dist_le_mul u hu u' hu'⟩

theorem exists_norm_le_of_isCompact_of_continuousOn {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] {f : E → F} {K : Set E}
    (hK : IsCompact K) (hf : ContinuousOn f K) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ K, ‖f u‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun u hu => (hM u hu).trans (le_max_left _ _)⟩

theorem norm_sum_smul_le_four_mul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : RealFourSpace) (w : CotangentTensor W) :
    ‖∑ m, v m • w m‖ ≤ 4 * (‖v‖ * ‖w‖) := by
  calc ‖∑ m, v m • w m‖ ≤ ∑ m, ‖v m • w m‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin 4, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun m _ => by
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v m) (PiLp.norm_apply_le w m) (norm_nonneg _)
          (norm_nonneg _)
    _ = 4 * (‖v‖ * ‖w‖) := by simp

theorem norm_sum_smul_sub_sum_smul_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v v' : RealFourSpace) (a a' : CotangentTensor W) :
    ‖∑ m, v m • a m - ∑ m, v' m • a' m‖ ≤ 4 * (‖v‖ * ‖a - a'‖) + 4 * (‖v - v'‖ * ‖a'‖) := by
  have e : ∑ m, v m • a m - ∑ m, v' m • a' m = ∑ m, v m • (a - a') m + ∑ m, (v - v') m • a' m := by
    simp only [PiLp.sub_apply, smul_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_sum_smul_le_four_mul _ _) (norm_sum_smul_le_four_mul _ _))

variable {r s : ℕ}

theorem norm_le_one_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : ‖g‖ ≤ 1 := by
  have h1 : ‖(1 : GaugeAmbientAlgebra r s)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
  have h2 := CStarRing.norm_star_mul_self (x := g)
  rw [hg.1] at h2
  nlinarith [norm_nonneg g]

theorem norm_mul_sub_mul_le_add_of_norm_le_one {a b a' b' : GaugeAmbientAlgebra r s} (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha')

theorem norm_segmentParallelTransport_sub_le_of_forall_segment [Fact SegmentParallelTransportProperties] {A A' : GaugePotential r s} {p q p' q' : RealFourSpace} (hA : ContinuousOn A (segment ℝ p q))
    (hA' : ContinuousOn A' (segment ℝ p' q')) {δ M : ℝ}
    (hδ : ∀ σ ∈ Icc (0 : ℝ) 1, ‖A (p + σ • (q - p)) - A' (p' + σ • (q' - p'))‖ ≤ δ)
    (hM : ∀ σ ∈ Icc (0 : ℝ) 1, ‖A' (p' + σ • (q' - p'))‖ ≤ M) :
    ‖segmentParallelTransport A p q - segmentParallelTransport A' p' q'‖ ≤ 8 * (‖q - p‖ * δ + ‖(q - p) - (q' - p')‖ * M) ∧
      segmentParallelTransport A p q ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h := ((Fact.out : SegmentParallelTransportProperties) r s).1 A A' p q p' q' (4 * (‖q - p‖ * δ) + 4 * (‖(q - p) - (q' - p')‖ * M))
    hA hA' fun σ hσ => (norm_sum_smul_sub_sum_smul_le _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hδ σ hσ) (norm_nonneg _)) (by norm_num))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM σ hσ) (norm_nonneg _)) (by norm_num)))
  exact ⟨h.1.trans (le_of_eq (by ring)), h.2⟩

theorem segmentParallelTransport_mem_unitary [Fact SegmentParallelTransportProperties] {A : GaugePotential r s} {p q : RealFourSpace} (hA : ContinuousOn A (segment ℝ p q)) :
    segmentParallelTransport A p q ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : SegmentParallelTransportProperties) r s).1 A A p q p q 0 hA hA fun σ _ => by simp).2

theorem abs_integral_mul_sub_integral_mul_le {W : Type} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {μ : Measure W} [IsFiniteMeasureOnCompacts μ] {φ : W → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {O : Set W} (hO : IsOpen O) (hsO : tsupport φ ⊆ O) {G G' : W → ℝ} (hG : ContinuousOn G O)
    (hG' : ContinuousOn G' O) {δ : ℝ} (hδ : ∀ w ∈ tsupport φ, |G w - G' w| ≤ δ) :
    |(∫ w, φ w * G w ∂μ) - ∫ w, φ w * G' w ∂μ| ≤ (∫ w, |φ w| ∂μ) * δ := by
  have i1 : ∀ {H : W → ℝ}, ContinuousOn H O → Integrable (fun w => φ w * H w) μ := fun {H} hH =>
    ((hφ.continuousOn.mul hH).continuous_of_tsupport_subset hO
      ((tsupport_mul_subset_left).trans hsO)).integrable_of_hasCompactSupport hc.mul_right
  have ia : Integrable (fun w => |φ w|) μ := hφ.abs.integrable_of_hasCompactSupport hc.abs
  rw [← integral_sub (i1 hG) (i1 hG'), ← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono ((i1 hG).sub (i1 hG')).abs (ia.mul_const _)
    fun w => ?_)
  simp only
  rw [← mul_sub, abs_mul]
  by_cases hw : w ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_left (hδ w hw) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hw]; simp

end MonopoleEquations.CoordinateDistControl
