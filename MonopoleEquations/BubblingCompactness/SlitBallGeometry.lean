import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SlitBallExtension

theorem isClosed_negRay (q : RealFourSpace) : IsClosed (negRay q) := by
  have key : negRay q = {y : RealFourSpace | y = -((-(⟪y, q⟫) / ‖q‖ ^ 2) • q)} ∩ {y | ⟪y, q⟫ ≤ 0} := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases hq : q = 0
      · subst hq; simp
      · have hq2 : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hq)
        have e : ⟪-(s • q), q⟫ = -(s * ‖q‖ ^ 2) := by
          rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        refine ⟨?_, ?_⟩
        · show -(s • q) = -((-(⟪-(s • q), q⟫) / ‖q‖ ^ 2) • q)
          rw [e, neg_neg, mul_div_assoc, div_self hq2, mul_one]
        · show ⟪-(s • q), q⟫ ≤ 0
          rw [e]; have := sq_nonneg ‖q‖; nlinarith
    · rintro ⟨h1, h2⟩
      exact ⟨_, div_nonneg (neg_nonneg.2 h2) (sq_nonneg _), h1⟩
  rw [key]
  exact (isClosed_eq continuous_id (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)

theorem exists_not_mem_span_pair (a b : RealFourSpace) : ∃ w : RealFourSpace, w ∉ Submodule.span ℝ (Set.range ![a, b]) := by
  by_contra hcon
  push Not at hcon
  have htop : Submodule.span ℝ (Set.range ![a, b]) = ⊤ := Submodule.eq_top_iff'.2 hcon
  have h1 := finrank_range_le_card (R := ℝ) ![a, b]
  rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin] at h1
  simp at h1

theorem exists_dist_lt_not_mem_submodule (P : Submodule ℝ RealFourSpace) (w : RealFourSpace) (hw : w ∉ P) (y : RealFourSpace) {ε : ℝ}
    (hε : 0 < ε) : ∃ y', dist y' y < ε ∧ y' ∉ P := by
  by_cases hy : y ∈ P
  · set t : ℝ := ε / (2 * (‖w‖ + 1)) with ht
    have htp : 0 < t := by positivity
    refine ⟨y + t • w, ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le, ht,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le (norm_nonneg w)]
    · intro h
      apply hw
      have h2 : t • w ∈ P := by simpa using P.sub_mem h hy
      have h3 := P.smul_mem t⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ htp.ne', one_smul] at h3
  · exact ⟨y, by simpa using hε, hy⟩

theorem dense_compl_negRay (q : RealFourSpace) : Dense (negRay q)ᶜ := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw⟩ := exists_not_mem_span_pair q q
  obtain ⟨y, hy, hyP⟩ := exists_dist_lt_not_mem_submodule _ w hw x hε
  refine ⟨y, fun hs => hyP ?_, by rw [dist_comm]; exact hy⟩
  obtain ⟨s, -, rfl⟩ := hs
  rw [← neg_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem subset_closure_diff_negRay {O : Set RealFourSpace} (hO : IsOpen O) (q : RealFourSpace) : O ⊆ closure (O \ negRay q) := by
  rw [sdiff_eq]; exact (dense_compl_negRay q).open_subset_closure_inter hO

theorem zero_mem_negRay (q : RealFourSpace) : (0 : RealFourSpace) ∈ negRay q := ⟨0, le_rfl, by simp⟩

theorem starConvex_ball_diff_negRay (p : RealFourSpace) (ρ : ℝ) (hp : ‖p‖ < ρ) (hp0 : p ≠ 0) :
    StarConvex ℝ p (ball 0 ρ \ negRay p) := by
  intro y hy a b ha hb hab
  refine ⟨(convex_ball (0 : RealFourSpace) ρ) (mem_ball_zero_iff.2 hp) hy.1 ha hb hab, ?_⟩
  rintro ⟨s, hs, hse⟩
  rcases hb.eq_or_lt with rfl | hbpos
  · rw [add_zero] at hab; subst hab
    rw [one_smul, zero_smul, add_zero] at hse
    have h1 : (1 + s) • p = 0 := by
      rw [add_smul, one_smul]; exact (congrArg (· + s • p) hse).trans (neg_add_cancel _)
    rcases smul_eq_zero.1 h1 with h | h
    · linarith
    · exact hp0 h
  · apply hy.2
    have h1 : b • y = -((s + a) • p) := by
      rw [eq_sub_of_add_eq' hse, add_smul]; abel
    refine ⟨b⁻¹ * (s + a), mul_nonneg (inv_nonneg.2 hbpos.le) (by linarith), ?_⟩
    rw [← smul_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul]

theorem ball_diff_negRay_union_neg (p : RealFourSpace) (ρ : ℝ) (hp0 : p ≠ 0) :
    (ball 0 ρ \ negRay p) ∪ (ball 0 ρ \ negRay (-p)) = ball (0 : RealFourSpace) ρ \ {0} := by
  ext x
  simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, fun h => h2 (h ▸ zero_mem_negRay p)⟩
    · exact ⟨h1, fun h => h2 (h ▸ zero_mem_negRay (-p))⟩
  · rintro ⟨h1, h2⟩
    by_contra hc
    push Not at hc
    obtain ⟨s, hs, rfl⟩ := hc.1 h1
    obtain ⟨s', hs', he⟩ := hc.2 h1
    rw [smul_neg, neg_neg] at he
    have h3 : (s + s') • p = 0 := by rw [add_smul, ← he, add_neg_cancel]
    rcases smul_eq_zero.1 h3 with h | h
    · have : s = 0 := by linarith
      subst this; exact h2 (by simp)
    · exact hp0 h

theorem ball_diff_negRay_inter_neg (p : RealFourSpace) (ρ : ℝ) :
    (ball 0 ρ \ negRay p) ∩ (ball 0 ρ \ negRay (-p)) = (ball (0 : RealFourSpace) ρ \ negRay (-p)) \ negRay p := by
  ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto

theorem isOpen_ball_diff_negRay (p : RealFourSpace) (ρ : ℝ) : IsOpen (ball (0 : RealFourSpace) ρ \ negRay p) :=
  isOpen_ball.sdiff (isClosed_negRay p)

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU : U' ⊆ U) (ho : IsOpen U') :
    e.IsSmoothOn U' := ⟨ho, h.contDiffOn.mono hU, fun x hx => h.isInvertible x (hU hx)⟩

theorem uniformlyBoundedFrames_of_subset_closedBall {e : Frame} {R ρ : ℝ} (he : e.IsSmoothOn (ball 0 R)) (hρ : ρ < R) {V : Set RealFourSpace}
    (hV : V ⊆ closedBall 0 ρ) (hVo : IsOpen V) :
    UniformlyBoundedFrames (⊤ : Filter Unit) (fun _ => V) (fun _ => e) := by
  intro k
  have hcb : closedBall (0 : RealFourSpace) ρ ⊆ ball 0 R := closedBall_subset_ball hρ
  have hc : ∀ j : ℕ, ContinuousOn (iteratedFDeriv ℝ j e) (ball 0 R) := fun j =>
    (he.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) isOpen_ball.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen j isOpen_ball hy).symm)
  have hco : ContinuousOn e.coframe (ball 0 R) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    exact ((he.isInvertible x hx).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (he.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hx))
  have hs : ContinuousOn (fun y => ‖e.coframe y‖ + ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e y‖)
      (closedBall 0 ρ) :=
    ((hco.mono hcb).norm).add (continuousOn_finsetSum _ fun j _ => ((hc j).mono hcb).norm)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : RealFourSpace) ρ).exists_bound_of_continuousOn hs
  refine ⟨M, eventually_top.2 fun _ => ⟨isSmoothOn_mono he (hV.trans hcb) hVo, fun x hx => ?_⟩⟩
  have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM x (hV hx))
  have hsn : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨by linarith, fun j hj => ?_⟩
  have h2 : ‖iteratedFDeriv ℝ j e x‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i e x‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i e x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  have := norm_nonneg (e.coframe x)
  linarith

end SlitBallExtension
end MonopoleEquations
