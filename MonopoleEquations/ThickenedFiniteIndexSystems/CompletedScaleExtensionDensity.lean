import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedScaleExtension
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace CompletedScaleEstimates
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem inner_continuousExtension_toCompletedLevel_eq (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {k : ℕ} {X : S →ₗ[ℝ] S'}
    {Y : S' →ₗ[ℝ] S} (hXY : ∀ u v, σ'.innerForm 0 (X u) v = σ.innerForm 0 u (Y v)) (hb : σ.IsBoundedLinear σ' k 0 X)
    (x : σ.CompletedLevel k) (v : S') : ⟪σ.continuousExtension σ' k 0 X x, σ'.toCompletedLevel 0 v⟫ = ⟪σ.inclusion k 0 x, σ.toCompletedLevel 0 (Y v)⟫ := by
  refine (denseRange_toCompletedLevel hS σ k).induction_on x ?_ ?_
  · exact isClosed_eq ((σ.continuousExtension σ' k 0 X).continuous.inner continuous_const)
      ((σ.inclusion k 0).continuous.inner continuous_const)
  · intro u
    rw [continuousExtension_toCompletedLevel hS σ σ' hb, inclusion_toCompletedLevel hS σ (Nat.zero_le k), inner_toCompletedLevel hS, inner_toCompletedLevel hS, hXY]

theorem eq_of_forall_inner_toCompletedLevel_eq (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (x y : σ.CompletedLevel 0)
    (h : ∀ v, ⟪x, σ.toCompletedLevel 0 v⟫ = ⟪y, σ.toCompletedLevel 0 v⟫) : x = y := by
  have h0 : ∀ z : σ.CompletedLevel 0, ⟪x - y, z⟫ = 0 := by
    intro z
    refine (denseRange_toCompletedLevel hS σ 0).induction_on z ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    · intro v
      rw [inner_sub_left, h v, sub_self]
  have := h0 (x - y)
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this

theorem exists_norm_le_continuousExtension_add_inclusion (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' (k + 1) k P) (hest : ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u)) :
    ∃ C, 0 ≤ C ∧ ∀ x : σ.CompletedLevel (k + 1),
      ‖x‖ ≤ C * (‖σ.continuousExtension σ' (k + 1) k P x‖ + ‖σ.inclusion (k + 1) k x‖) := by
  obtain ⟨C, hC⟩ := hest
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  refine (denseRange_toCompletedLevel hS σ (k + 1)).induction_on x ?_ ?_
  · exact isClosed_le continuous_norm (continuous_const.mul
      ((σ.continuousExtension σ' (k + 1) k P).continuous.norm.add (σ.inclusion (k + 1) k).continuous.norm))
  · intro u
    rw [continuousExtension_toCompletedLevel hS σ σ' hb, inclusion_toCompletedLevel hS σ (Nat.le_succ k), norm_toCompletedLevel hS, norm_toCompletedLevel hS, norm_toCompletedLevel hS]
    exact (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (levelNorm_nonneg _ _ _) (levelNorm_nonneg _ _ _)))

theorem tendsto_apply_of_norm_le_of_dense {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℕ → E →L[ℝ] F) (T0 : E →L[ℝ] F) (C : ℝ)
    (hC : ∀ n, ‖T n‖ ≤ C) (D : Set E) (hD : Dense D)
    (h : ∀ y ∈ D, Tendsto (fun n => T n y) atTop (𝓝 (T0 y))) (x : E) :
    Tendsto (fun n => T n x) atTop (𝓝 (T0 x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set M := C + ‖T0‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨y, hxy, hyD⟩ := Metric.dense_iff.1 hD x (ε / (2 * M)) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hxy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h y hyD) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e1 : dist (T n y) (T0 y) < ε / 2 := hN n hn
  have e2 : dist (T n x) (T n y) ≤ C * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have e3 : dist (T0 y) (T0 x) ≤ ‖T0‖ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← norm_neg (x - y), neg_sub]
    exact T0.le_opNorm _
  have e4 : (C + ‖T0‖) * dist x y ≤ ε / 2 := by
    have : (C + ‖T0‖) * dist x y ≤ M * (ε / (2 * M)) :=
      mul_le_mul (by linarith) hxy.le dist_nonneg hM0.le
    calc (C + ‖T0‖) * dist x y ≤ M * (ε / (2 * M)) := this
      _ = ε / 2 := by field_simp
  calc dist (T n x) (T0 x) ≤ dist (T n x) (T n y) + dist (T n y) (T0 y) + dist (T0 y) (T0 x) :=
        dist_triangle4 _ _ _ _
    _ < ε := by nlinarith

end CompletedScaleEstimates
end MonopoleEquations
