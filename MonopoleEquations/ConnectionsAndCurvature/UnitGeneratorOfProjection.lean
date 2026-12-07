import MonopoleEquations.ConnectionsAndCurvature.MomentMapNonvanishingHypotheses
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace LineBundleSignTrivialization

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def IsUnitGeneratorOfProjection (p : W →L[ℝ] W) (u : W) : Prop := ‖u‖ = 1 ∧ ∀ w, p w = ⟪u, w⟫ • u

theorem IsUnitGeneratorOfProjection.apply_self_eq {p : W →L[ℝ] W} {u : W} (h : IsUnitGeneratorOfProjection p u) : p u = u := by
  rw [h.2, real_inner_self_eq_norm_sq, h.1]; simp

theorem IsUnitGeneratorOfProjection.apply_apply {p : W →L[ℝ] W} {u : W} (h : IsUnitGeneratorOfProjection p u) (w : W) : p (p w) = p w := by
  rw [h.2 w, map_smul, h.apply_self_eq]

theorem IsUnitGeneratorOfProjection.eq_inner_smul_of_apply_eq {p : W →L[ℝ] W} {u v : W} (h : IsUnitGeneratorOfProjection p u) (hv : p v = v) :
    v = ⟪u, v⟫ • u := hv.symm.trans (h.2 v)

theorem IsUnitGeneratorOfProjection.inner_sq_eq_one_of_apply_eq {p : W →L[ℝ] W} {u v : W} (h : IsUnitGeneratorOfProjection p u) (hv1 : ‖v‖ = 1) (hv : p v = v) :
    ⟪u, v⟫ ^ 2 = 1 := by
  have e := congrArg norm (h.eq_inner_smul_of_apply_eq hv)
  rw [norm_smul, h.1, hv1, mul_one, Real.norm_eq_abs] at e
  rw [← sq_abs, ← e]; norm_num

theorem IsUnitGeneratorOfProjection.of_norm_eq_one_of_apply_eq {p : W →L[ℝ] W} {u v : W} (h : IsUnitGeneratorOfProjection p u) (hv1 : ‖v‖ = 1) (hv : p v = v) :
    IsUnitGeneratorOfProjection p v := by
  refine ⟨hv1, fun w => ?_⟩
  obtain ⟨c, rfl, hc⟩ : ∃ c : ℝ, v = c • u ∧ c ^ 2 = 1 := ⟨_, h.eq_inner_smul_of_apply_eq hv, h.inner_sq_eq_one_of_apply_eq hv1 hv⟩
  rw [h.2 w, real_inner_smul_left, smul_smul]
  congr 1
  linear_combination (-⟪u, w⟫) * hc

theorem IsUnitGeneratorOfProjection.inv_norm_smul_apply {p : W →L[ℝ] W} {v b : W} (h : IsUnitGeneratorOfProjection p v) (hb : p b ≠ 0) :
    IsUnitGeneratorOfProjection p (‖p b‖⁻¹ • p b) := by
  have hn : ‖p b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  refine h.of_norm_eq_one_of_apply_eq ?_ ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [map_smul, h.apply_apply]
end

theorem eq_one_or_eq_neg_one_of_sq_eq_one {t : ℝ} (ht : t ^ 2 = 1) : t = 1 ∨ t = -1 := by
  have : (t - 1) * (t + 1) = 0 := by linear_combination ht
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

theorem eventually_eq_of_sq_eq_one {α : Type} [TopologicalSpace α] {f : α → ℝ} {y : α} (hf : ContinuousAt f y)
    (h1 : ∀ᶠ z in 𝓝 y, f z ^ 2 = 1) : ∀ᶠ z in 𝓝 y, f z = f y := by
  have hy : f y ^ 2 = 1 := h1.self_of_nhds
  have hc : ∀ᶠ z in 𝓝 y, dist (f z) (f y) < 1 := hf (Metric.ball_mem_nhds (f y) one_pos)
  filter_upwards [h1, hc] with z hz hzc
  rw [Real.dist_eq] at hzc
  rcases eq_one_or_eq_neg_one_of_sq_eq_one hz with h | h <;> rcases eq_one_or_eq_neg_one_of_sq_eq_one hy with h' | h' <;> rw [h, h'] at hzc ⊢ <;> norm_num at hzc

theorem contDiffAt_of_sq_eq_one {f : RealFourSpace → ℝ} {y : RealFourSpace} (hf : ContinuousAt f y)
    (h1 : ∀ᶠ z in 𝓝 y, f z ^ 2 = 1) : ContDiffAt ℝ ∞ f y :=
  (contDiffAt_const (c := f y)).congr_of_eventuallyEq (eventually_eq_of_sq_eq_one hf h1)

theorem mem_unitary_of_sq_eq_one {t : ℝ} (ht : t ^ 2 = 1) : t ∈ unitary ℝ := by
  rw [Unitary.mem_iff, star_trivial, ← sq]; exact ⟨ht, ht⟩

end LineBundleSignTrivialization
end MonopoleEquations
