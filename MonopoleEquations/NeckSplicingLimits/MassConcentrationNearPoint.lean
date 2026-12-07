import MonopoleEquations.NeckSplicingLimits.AffineRescaleSetIntegral
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeMeasureConvergence

lemma exists_set_mass_near_of_massConcentratesAt {ι : Type} {l : Filter ι} (zv : ι → RealFourSpace) (lv : ι → ℝ) (Lv : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (hLv : Tendsto Lv l (𝓝 L₀)) (hinv : L₀.IsInvertible) (hpos : ∀ n, 0 < lv n)
    (zc yc : ι → RealFourSpace) (a : RealFourSpace) (hy : Tendsto yc l (𝓝 a))
    (hz : ∀ᶠ n in l, zc n = affineRescale (zv n) (lv n) (Lv n) (yc n))
    (U : ι → RealFourSpace → ℝ) (T T' : ℝ)
    (hC1 : MassConcentratesAt l U zc lv (|L₀.det| * T)) (hC2 : MassConcentratesAt l (fun n x => |U n x|) zc lv (|L₀.det| * T')) :
    ∀ η > 0, ∀ r > 0, ∃ s > 0, ∀ᶠ n in l, ∃ S : Set RealFourSpace, MeasurableSet S ∧ ball a s ⊆ S ∧ S ⊆ ball a r ∧
      |(∫ y in S, lv n ^ 4 * U n (affineRescale (zv n) (lv n) (Lv n) y)) - T| ≤ η ∧
      (∫ y in S, |lv n ^ 4 * U n (affineRescale (zv n) (lv n) (Lv n) y)|) ≤ 2 / |L₀.det| * (|L₀.det| * T' + 1) := by
  intro η hη r hr
  set D := |L₀.det| with hDdef
  have hD : 0 < D := abs_pos.2 (det_ne_zero_of_isInvertible hinv)
  obtain ⟨k, hk, K, hK, hbl⟩ := exists_eventually_norm_apply_bounds hLv hinv
  have hdet : Tendsto (fun n => |(Lv n).det|) l (𝓝 D) :=
    ((ContinuousLinearMap.continuous_det.tendsto L₀).comp hLv).abs
  set η₁ := η * D / 4 with hη₁
  set η₂ := η * D / (4 * (|T| + 1)) with hη₂
  have hη₁0 : 0 < η₁ := by positivity
  have hη₂0 : 0 < η₂ := by positivity
  obtain ⟨δ₀, hδ₀, hC1'⟩ := hC1 η₁ hη₁0
  obtain ⟨δ₁, hδ₁, hC2'⟩ := hC2 1 one_pos
  set δ := min (min δ₀ δ₁) (k * r / 4) with hδdef
  have hδ : 0 < δ := by positivity
  have hδk : δ ≤ k * r / 4 := min_le_right _ _
  set s := δ / (2 * K) with hsdef
  have hs : 0 < s := by positivity
  refine ⟨s, hs, ?_⟩
  have ev1 := hC1' δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩
  have ev2 := hC2' δ ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩
  have ev3 : ∀ᶠ n in l, dist (yc n) a < min s (r / 2) := Metric.tendsto_nhds.1 hy _ (by positivity)
  have ev4 : ∀ᶠ n in l, dist |(Lv n).det| D < min (D / 2) η₂ := Metric.tendsto_nhds.1 hdet _ (by positivity)
  filter_upwards [ev1, ev2, ev3, ev4, hbl, hz] with n h1 h2 h3 h4 h5 h6
  have hp := hpos n
  rw [Real.dist_eq] at h4
  have h4a := (abs_lt.1 (h4.trans_le (min_le_left _ _)))
  have h4b := h4.le.trans (min_le_right _ _)
  set d := |(Lv n).det| with hddef
  have hd : D / 2 ≤ d := by linarith [h4a.1]
  have hd0 : 0 < d := by linarith
  have hdn : (Lv n).det ≠ 0 := fun h => by rw [hddef, h, abs_zero] at hd0; exact lt_irrefl _ hd0
  set A := affineRescale (zv n) (lv n) (Lv n) with hA
  refine ⟨A ⁻¹' ball (zc n) (δ * lv n), (continuous_affineRescale _ _ _).measurable measurableSet_ball, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_preimage, mem_ball, h6, hA, dist_affineRescale _ hp]
    rw [mem_ball, dist_eq_norm] at hy
    have h3' := (h3.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h3'
    have e1 : ‖y - yc n‖ < 2 * s := by
      have := norm_sub_le (y - a) (yc n - a)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have e2 : ‖Lv n (y - yc n)‖ < δ := by
      have := (h5 (y - yc n)).2
      have : K * ‖y - yc n‖ < K * (2 * s) := mul_lt_mul_of_pos_left e1 hK
      rw [hsdef, show K * (2 * (δ / (2 * K))) = δ by field_simp] at this
      linarith
    rw [mul_comm δ]
    exact mul_lt_mul_of_pos_left e2 hp
  · intro y hy
    rw [mem_preimage, mem_ball, h6, hA, dist_affineRescale _ hp] at hy
    have e2 : ‖Lv n (y - yc n)‖ < δ := by
      rw [mul_comm δ] at hy
      exact lt_of_mul_lt_mul_left hy hp.le
    have e3 : ‖y - yc n‖ < r / 4 := by
      have := (h5 (y - yc n)).1
      have : k * ‖y - yc n‖ < k * (r / 4) := by linarith
      exact lt_of_mul_lt_mul_left this hk.le
    have h3' := (h3.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h3'
    rw [mem_ball, dist_eq_norm]
    have := norm_add_le (y - yc n) (yc n - a)
    rw [sub_add_sub_cancel] at this
    linarith
  · rw [hA, setIntegral_preimage_affineRescale _ _ _ _ hp hdn _ measurableSet_ball, ← hddef]
    set I := ∫ x in ball (zc n) (δ * lv n), U n x with hI
    have q1 : d⁻¹ * I - T = d⁻¹ * ((I - D * T) + (D - d) * T) := by field_simp; ring
    have q2 : |(I - D * T) + (D - d) * T| ≤ η₁ + η₂ * |T| := by
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right h4b (abs_nonneg _)
    have q3 : η₂ * |T| ≤ η * D / 4 := by
      rw [hη₂, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ η * D := by positivity
      nlinarith [abs_nonneg T]
    have q4 : d⁻¹ ≤ 2 / D := by
      rw [inv_le_comm₀ hd0 (by positivity), inv_div]; linarith
    rw [q1, abs_mul, abs_of_pos (inv_pos.2 hd0)]
    calc d⁻¹ * |(I - D * T) + (D - d) * T| ≤ 2 / D * (η * D / 2) := by
          apply mul_le_mul q4 (by linarith) (abs_nonneg _) (by positivity)
      _ = η := by field_simp
  · have heq : (fun y => |lv n ^ 4 * U n (A y)|) = fun y => lv n ^ 4 * |U n (A y)| := by
      funext y; rw [abs_mul, abs_of_pos (by positivity : 0 < lv n ^ 4)]
    rw [heq, hA, setIntegral_preimage_affineRescale (fun x => |U n x|) _ _ _ hp hdn _ measurableSet_ball, ← hddef]
    have hI0 : 0 ≤ ∫ x in ball (zc n) (δ * lv n), |U n x| :=
      setIntegral_nonneg measurableSet_ball fun x _ => abs_nonneg _
    have hI1 := (abs_le.1 h2).2
    have q4 : d⁻¹ ≤ 2 / D := by
      rw [inv_le_comm₀ hd0 (by positivity), inv_div]; linarith
    exact mul_le_mul q4 (by linarith) hI0 (by positivity)

end BubbleTreeMeasureConvergence
end MonopoleEquations
