import MonopoleEquations.NeckSplicingLimits.ConcentrationIntegralLimit
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeMeasureConvergence

lemma exists_eventually_norm_apply_bounds {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hL : Tendsto L l (𝓝 L₀)) (hi : L₀.IsInvertible) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n in l, ∀ y, c * ‖y‖ ≤ ‖L n y‖ ∧ ‖L n y‖ ≤ C * ‖y‖ := by
  obtain ⟨e, rfl⟩ := hi
  set k := ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 with hk
  have hk0 : 0 < k := by positivity
  have h1 : ∀ y, ‖y‖ ≤ k * ‖e y‖ := by
    intro y
    calc ‖y‖ = ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace) (e y)‖ := by simp
      _ ≤ ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖e y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ k * ‖e y‖ := by gcongr; linarith
  have hc : 0 < 1 / (2 * k) := by positivity
  refine ⟨1 / (2 * k), hc, ‖(e : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 / (2 * k), by positivity, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 hL) _ hc] with n hn y
  rw [dist_eq_norm] at hn
  have h2 : ‖L n y - e y‖ ≤ 1 / (2 * k) * ‖y‖ := by
    calc ‖L n y - e y‖ = ‖(L n - (e : RealFourSpace →L[ℝ] RealFourSpace)) y‖ := by simp
      _ ≤ ‖L n - (e : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr
  have h3 : ‖e y‖ ≤ ‖(e : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖y‖ := (e : RealFourSpace →L[ℝ] RealFourSpace).le_opNorm y
  have h4 : 2 * (1 / (2 * k) * ‖y‖) ≤ ‖e y‖ := by
    have : 2 * (1 / (2 * k) * ‖y‖) = ‖y‖ / k := by field_simp
    rw [this, div_le_iff₀ hk0, mul_comm]; exact h1 y
  have h5 := norm_sub_norm_le (L n y) (e y)
  have h6 := norm_sub_norm_le (e y) (L n y)
  rw [norm_sub_rev] at h6
  constructor
  · linarith
  · rw [add_mul]; linarith

lemma det_ne_zero_of_isInvertible {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hi : L₀.IsInvertible) : L₀.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := hi
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

lemma continuous_affineRescale (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) : Continuous (affineRescale z lam L) := by
  unfold affineRescale; fun_prop

lemma dist_affineRescale (z : RealFourSpace) {lam : ℝ} (hl : 0 < lam) (L : RealFourSpace →L[ℝ] RealFourSpace) (y y' : RealFourSpace) :
    dist (affineRescale z lam L y) (affineRescale z lam L y') = lam * ‖L (y - y')‖ := by
  rw [dist_eq_norm, affineRescale, affineRescale, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hl]

lemma setIntegral_preimage_affineRescale (f : RealFourSpace → ℝ) (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (hlam : 0 < lam) (hL : L.det ≠ 0)
    (Bs : Set RealFourSpace) (hB : MeasurableSet Bs) :
    ∫ y in affineRescale z lam L ⁻¹' Bs, lam ^ 4 * f (affineRescale z lam L y) = |L.det|⁻¹ * ∫ x in Bs, f x := by
  rw [← integral_indicator ((continuous_affineRescale z lam L).measurable hB), ← integral_indicator hB]
  have : (affineRescale z lam L ⁻¹' Bs).indicator (fun y => lam ^ 4 * f (affineRescale z lam L y)) =
      fun y => lam ^ 4 * Bs.indicator f (affineRescale z lam L y) := by
    funext y
    by_cases hy : affineRescale z lam L y ∈ Bs
    · rw [indicator_of_mem (show y ∈ affineRescale z lam L ⁻¹' Bs from hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (show y ∉ affineRescale z lam L ⁻¹' Bs from hy), indicator_of_notMem hy, mul_zero]
  rw [this, integral_const_mul, integral_comp_affineRescale _ z lam L hlam hL]
  have : 0 < |L.det| := abs_pos.2 hL
  field_simp

lemma eventually_integrableOn_rescaled_closedBall {ι : Type} {l : Filter ι} (zv : ι → RealFourSpace) (lv : ι → ℝ) (Lv : ι → RealFourSpace →L[ℝ] RealFourSpace) (b : RealFourSpace)
    (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (hS : ShrinkingAffineChart l zv lv Lv b L₀) (U : ι → RealFourSpace → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hc : ∀ᶠ n in l, ContinuousOn (U n) (ball b ρ)) (R : ℝ) :
    ∀ᶠ n in l, IntegrableOn (fun y => lv n ^ 4 * U n (affineRescale (zv n) (lv n) (Lv n) y)) (closedBall 0 R) := by
  have e1 : ∀ᶠ n in l, ‖Lv n‖ < ‖L₀‖ + 1 := (tendsto_order.1 hS.tendsto_linearPart.norm).2 _ (lt_add_one _)
  have e2 : ∀ᶠ n in l, dist (zv n) b < ρ / 2 := Metric.tendsto_nhds.1 hS.tendsto_center _ (half_pos hρ)
  have e3 : ∀ᶠ n in l, lv n * ((‖L₀‖ + 1) * (|R| + 1)) < ρ / 2 := by
    have := hS.tendsto_scale_zero.mul_const ((‖L₀‖ + 1) * (|R| + 1))
    rw [zero_mul] at this
    exact (tendsto_order.1 this).2 _ (half_pos hρ)
  filter_upwards [hc, e1, e2, e3] with n hcn h1 h2 h3
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine continuousOn_const.mul (hcn.comp (continuous_affineRescale _ _ _).continuousOn ?_)
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  rw [mem_ball, dist_eq_norm, affineRescale, show zv n + lv n • Lv n y - b = (zv n - b) + lv n • Lv n y by abel]
  rw [dist_eq_norm] at h2
  have hp := hS.scale_pos n
  have h4 : ‖Lv n y‖ ≤ (‖L₀‖ + 1) * (|R| + 1) :=
    ((Lv n).le_opNorm y).trans (mul_le_mul h1.le (hy.trans ((le_abs_self R).trans (by linarith)))
      (norm_nonneg _) (by positivity))
  have h5 : ‖lv n • Lv n y‖ ≤ lv n * ((‖L₀‖ + 1) * (|R| + 1)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left h4 hp.le
  linarith [norm_add_le (zv n - b) (lv n • Lv n y)]

end BubbleTreeMeasureConvergence
end MonopoleEquations
