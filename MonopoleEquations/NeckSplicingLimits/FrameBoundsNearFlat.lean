import MonopoleEquations.NeckSplicingLimits.QuaternionLeftRightMultiplication
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFamily

theorem eventually_norm_iteratedFDeriv_sub_le {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U K : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ j ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε := by
  have H : ∀ x ∈ K, ∃ ρ > 0, ∀ ε > 0, ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x ρ) ∧
      ∀ j ≤ k, ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε :=
    fun x hx => h.tendsto_iteratedFDeriv x (hKU hx) k
  choose! ρ hρ hc using H
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x hx))
  have hall : ∀ᶠ n in l, ∀ x ∈ t, ∀ j ≤ k, ∀ y ∈ ball x (ρ x),
      ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε :=
    (Filter.eventually_all_finset t).2 fun x hx => (hc x (htK x hx) ε hε).mono fun n hn => hn.2
  filter_upwards [hall] with n hn j hj y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact hn x hx j hj y hyx

theorem norm_inverse_le_two_of_norm_sub_one_le {T : RealFourSpace →L[ℝ] RealFourSpace} (hT : ‖T - 1‖ ≤ 1 / 2) : ‖T.inverse‖ ≤ 2 := by
  by_cases hi : T.IsInvertible
  · obtain ⟨E, rfl⟩ := hi
    rw [ContinuousLinearMap.inverse_equiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    have h1 : ‖((E : RealFourSpace →L[ℝ] RealFourSpace) - 1) (E.symm w)‖ ≤ 1 / 2 * ‖E.symm w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have h2 : ((E : RealFourSpace →L[ℝ] RealFourSpace) - 1) (E.symm w) = w - E.symm w := by simp
    rw [h2] at h1
    have h3 : ‖E.symm w‖ - ‖w‖ ≤ ‖w - E.symm w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    show ‖E.symm w‖ ≤ 2 * ‖w‖
    linarith
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible hi]; simp

theorem norm_iteratedFDeriv_flat_le_one (j : ℕ) (y : RealFourSpace) : ‖iteratedFDeriv ℝ j Frame.flat y‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · have : iteratedFDeriv ℝ j Frame.flat = 0 :=
      iteratedFDeriv_const_of_ne (𝕜 := ℝ) hj.ne' (ContinuousLinearMap.id ℝ RealFourSpace)
    rw [this]; simp

theorem eventually_frameBoundedOn_of_tendstoSmoothLocally_flat {ι : Type} {l : Filter ι} {e : ι → Frame} (h : TendstoSmoothLocally l univ e Frame.flat) (R : ℝ) :
    ∀ᶠ n in l, FrameBoundedOn (e n) (ball 0 R) 2 2 := by
  filter_upwards [eventually_norm_iteratedFDeriv_sub_le h (isCompact_closedBall (0 : RealFourSpace) R) (subset_univ _) 2 (1 / 2) (by norm_num)]
    with n hn
  intro y hy
  have hy' : y ∈ closedBall (0 : RealFourSpace) R := ball_subset_closedBall hy
  refine ⟨?_, fun j hj => ?_⟩
  · have h0 := hn 0 (by norm_num) y hy'
    have hsub : iteratedFDeriv ℝ 0 (e n) y - iteratedFDeriv ℝ 0 Frame.flat y =
        iteratedFDeriv ℝ 0 (fun z => e n z - Frame.flat z) y := by ext m; simp
    rw [hsub, norm_iteratedFDeriv_zero] at h0
    exact norm_inverse_le_two_of_norm_sub_one_le h0
  · have h1 := hn j hj y hy'
    have h2 := norm_iteratedFDeriv_flat_le_one j y
    have h3 := norm_le_insert' (iteratedFDeriv ℝ j (e n) y) (iteratedFDeriv ℝ j Frame.flat y)
    linarith

end BlowUpFamily
end MonopoleEquations
