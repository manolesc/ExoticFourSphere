import MonopoleEquations.NeckSplicingLimits.NeckTransitionPullback
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionShellBounds

theorem exists_norm_bounds_of_tendsto_isInvertible {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {M : RealFourSpace →L[ℝ] RealFourSpace}
    (hL : Tendsto L l (𝓝 M)) (hM : M.IsInvertible) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ ∀ᶠ n in l, ∀ v, a * ‖v‖ ≤ ‖L n v‖ ∧ ‖L n v‖ ≤ b * ‖v‖ := by
  obtain ⟨e, he⟩ := hM
  set K := ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 with hKd
  have hK : 1 ≤ K := by linarith [norm_nonneg (e.symm : RealFourSpace →L[ℝ] RealFourSpace)]
  have hK0 : 0 < K := by linarith
  have hq : 1 / (2 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨1 / (2 * K), ‖M‖ + 1, by positivity, hq, by linarith [norm_nonneg M], ?_⟩
  filter_upwards [hL.eventually (Metric.ball_mem_nhds M (show (0:ℝ) < 1 / (2 * K) by positivity))]
    with n hn v
  have hn' : ‖L n - M‖ < 1 / (2 * K) := by rwa [dist_eq_norm] at hn
  have h1 : ‖L n v - M v‖ ≤ 1 / (2 * K) * ‖v‖ := by
    rw [← sub_apply]
    exact ((L n - M).le_opNorm v).trans (by gcongr)
  have h2 : ‖v‖ ≤ K * ‖M v‖ := by
    calc ‖v‖ = ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace) (M v)‖ := by rw [← he]; simp
      _ ≤ ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖M v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖M v‖ := by gcongr; linarith
  have h3 := norm_sub_norm_le (L n v) (M v)
  have h4 := norm_sub_norm_le (M v) (L n v)
  rw [norm_sub_rev (M v)] at h4
  have hMv := M.le_opNorm v
  have hv0 := norm_nonneg v
  constructor
  · have h5 : ‖v‖ / K ≤ ‖M v‖ := by rw [div_le_iff₀ hK0]; linarith
    have e1 : 1 / (2 * K) * ‖v‖ = ‖v‖ / K - 1 / (2 * K) * ‖v‖ := by field_simp; ring
    linarith
  · have h6 : 1 / (2 * K) * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left hv0 hq
    nlinarith

theorem exists_ball_norm_sub_bounds_of_fderiv_isInvertible {χ : RealFourSpace → RealFourSpace} {O : Set RealFourSpace} {x₀ : RealFourSpace} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hχ : ContDiffOn ℝ ∞ χ O) (hinv : (fderiv ℝ χ x₀).IsInvertible) :
    ∃ τ > 0, ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ball x₀ τ ⊆ O ∧
      ∀ x ∈ ball x₀ τ, ‖fderiv ℝ χ x‖ ≤ C ∧ ∀ y ∈ ball x₀ τ,
        c * ‖x - y‖ ≤ ‖χ x - χ y‖ ∧ ‖χ x - χ y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨e, he⟩ := hinv
  set f' := fderiv ℝ χ x₀ with hf'
  set K := ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 with hKd
  have hK : 1 ≤ K := by linarith [norm_nonneg (e.symm : RealFourSpace →L[ℝ] RealFourSpace)]
  have hK0 : 0 < K := by linarith
  have hq : 1 / (2 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hstrict : HasStrictFDerivAt χ f' x₀ :=
    (hχ.contDiffAt (hO.mem_nhds hx₀)).hasStrictFDerivAt (by simp)
  have hlo := hstrict.isLittleO.def (show (0:ℝ) < 1 / (2 * K) by positivity)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 hlo
  have hcont : ContinuousAt (fderiv ℝ χ) x₀ :=
    (hχ.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hx₀)
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
  obtain ⟨ε₃, hε₃, h₃⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, 1 / (2 * K), ‖f'‖ + 1, by positivity, by linarith,
    by linarith [norm_nonneg f'], fun x hx => h₃ (ball_subset_ball (by simp) hx), ?_⟩
  intro x hx
  have hx1 : dist x x₀ < ε₁ := lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _)
  have hx2 : dist x x₀ < ε₂ :=
    lt_of_lt_of_le (mem_ball.1 hx) ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨?_, fun y hy => ?_⟩
  · have := h₂ hx2
    rw [dist_eq_norm] at this
    have h5 := norm_sub_norm_le (fderiv ℝ χ x) f'
    linarith
  have hy1 : dist y x₀ < ε₁ := lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _)
  have hp : dist (x, y) (x₀, x₀) < ε₁ := by
    rw [Prod.dist_eq]; exact max_lt hx1 hy1
  have herr := h₁ hp
  simp only at herr
  set v := x - y
  have h2 : ‖v‖ ≤ K * ‖f' v‖ := by
    calc ‖v‖ = ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace) (f' v)‖ := by rw [← he]; simp
      _ ≤ ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖f' v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖f' v‖ := by gcongr; linarith
  have h3 := norm_sub_norm_le (χ x - χ y) (f' v)
  have h4 := norm_sub_norm_le (f' v) (χ x - χ y)
  rw [norm_sub_rev (f' v)] at h4
  have hfv := f'.le_opNorm v
  have hv0 := norm_nonneg v
  constructor
  · have h5 : ‖v‖ / K ≤ ‖f' v‖ := by rw [div_le_iff₀ hK0]; linarith
    have e1 : 1 / (2 * K) * ‖v‖ = ‖v‖ / K - 1 / (2 * K) * ‖v‖ := by field_simp; ring
    linarith
  · have h6 : 1 / (2 * K) * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left hv0 hq
    nlinarith

end NeckTransitionShellBounds
end MonopoleEquations
