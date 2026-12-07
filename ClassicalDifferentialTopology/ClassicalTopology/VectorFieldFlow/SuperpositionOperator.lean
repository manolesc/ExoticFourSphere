import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open scoped Topology ContDiff
open Set Filter Function Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

universe u

namespace SuperpositionOperator

variable {α : Type*} [TopologicalSpace α] [CompactSpace α]
  {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

variable (α E E') in
def pointwiseApplyCLM : C(α, E →L[ℝ] E') →L[ℝ] C(α, E) →L[ℝ] C(α, E') :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(α, E →L[ℝ] E')) (h : C(α, E)) =>
        (⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩ : C(α, E')))
      (fun A₁ A₂ h => by ext; simp) (fun c A h => by ext; simp)
      (fun A h₁ h₂ => by ext; simp) (fun c A h => by ext; simp))
    1 fun A h => by
      rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
      intro t
      exact (A t).le_of_opNorm_le (A.norm_coe_le_norm t) _ |>.trans
        (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) (norm_nonneg _))

@[simp] lemma pointwiseApplyCLM_apply (A : C(α, E →L[ℝ] E')) (h : C(α, E)) (t : α) :
    pointwiseApplyCLM α E E' A h t = A t (h t) := rfl

lemma _root_.IsCompact.exists_forall_dist_lt_of_continuous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {g : X → Y} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ K, ∀ z, dist z x < δ → dist (g z) (g x) < ε := by
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (ι := K)
    (c := fun y => g ⁻¹' ball (g y) (ε / 2)) hK (fun y => isOpen_ball.preimage hg)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by simpa using half_pos hε⟩)
  refine ⟨δ, hδ, fun x hx z hz => ?_⟩
  obtain ⟨y, hy⟩ := hcover x hx
  have hzy : dist (g z) (g y) < ε / 2 := hy (mem_ball.2 hz)
  have hxy : dist (g x) (g y) < ε / 2 := hy (mem_ball_self hδ)
  calc dist (g z) (g x) ≤ dist (g z) (g y) + dist (g x) (g y) := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hzy hxy
    _ = ε := add_halves ε

theorem hasFDerivAt_comp (F : C(E, E')) (hF : ContDiff ℝ 1 F) (γ : C(α, E)) :
    HasFDerivAt F.comp
      (pointwiseApplyCLM α E E' ((⟨fderiv ℝ F, hF.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] E')).comp γ)) γ := by
  set D : C(E, E →L[ℝ] E') := ⟨fderiv ℝ F, hF.continuous_fderiv one_ne_zero⟩ with hD
  have hdiff : ∀ x, HasFDerivAt F (D x) x := fun x =>
    (hF.differentiable one_ne_zero x).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ :=
    (isCompact_range γ.continuous).exists_forall_dist_lt_of_continuous D.continuous hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(α, E)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  have hmv : ‖F (γ t + h t) - F (γ t) - D (γ t) (γ t + h t - γ t)‖ ≤ ε * ‖γ t + h t - γ t‖ :=
    (convex_ball (γ t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x _ => (hdiff x).hasFDerivWithinAt)
      (fun x hx => by
        rw [← dist_eq_norm]; exact (hδε (γ t) (mem_range_self t) x (mem_ball.1 hx)).le)
      (mem_ball_self hδ)
      (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (h.norm_coe_le_norm t).trans_lt hh)
  rw [add_sub_cancel_left] at hmv
  calc ‖(F.comp (γ + h) - F.comp γ - pointwiseApplyCLM α E E' (D.comp γ) h) t‖
      = ‖F (γ t + h t) - F (γ t) - D (γ t) (h t)‖ := rfl
    _ ≤ ε * ‖h t‖ := hmv
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hε.le

omit [CompactSpace α] [NormedSpace ℝ E] [NormedSpace ℝ E'] in
theorem continuous_comp (F : C(E, E')) : Continuous (F.comp : C(α, E) → C(α, E')) :=
  F.continuous_postcomp

theorem contDiff_comp_natCast (k : ℕ) :
    ∀ {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
      [NormedSpace ℝ E'] (F : C(E, E')),
      ContDiff ℝ k F → ContDiff ℝ k (F.comp : C(α, E) → C(α, E')) := by
  induction k with
  | zero =>
    intro E E' _ _ _ _ F _
    simpa using continuous_comp (α := α) F
  | succ k ih =>
    intro E E' _ _ _ _ F hF
    rw [Nat.cast_succ] at hF ⊢
    have hF1 : ContDiff ℝ 1 F := hF.one_of_succ
    have hD : ContDiff ℝ k (fderiv ℝ F) := (contDiff_succ_iff_fderiv.1 hF).2.2
    set Dc : C(E, E →L[ℝ] E') := ⟨fderiv ℝ F, hF1.continuous_fderiv one_ne_zero⟩ with hDc
    have hDcomp : ContDiff ℝ k (Dc.comp : C(α, E) → C(α, E →L[ℝ] E')) := ih Dc hD
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨⇑(pointwiseApplyCLM α E E') ∘ Dc.comp,
      (pointwiseApplyCLM α E E').contDiff.comp hDcomp, fun γ => hasFDerivAt_comp F hF1 γ⟩

theorem contDiff_comp (F : C(E, E')) {n : ℕ∞} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (F.comp : C(α, E) → C(α, E')) := by
  induction n using ENat.recTopCoe with
  | top => exact contDiff_infty.2 fun k => contDiff_comp_natCast k F (contDiff_infty.1 hF k)
  | coe k => exact_mod_cast contDiff_comp_natCast k F (by exact_mod_cast hF)

end SuperpositionOperator

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
