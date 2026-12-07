import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NearIdentityInverse
open MonopoleEquations.BubbleGluing

def invOnBall (Ph : RealFourSpace → RealFourSpace) (y : RealFourSpace) : RealFourSpace :=
  open Classical in if h : ∃ x : RealFourSpace, ‖x‖ < 3 / 2 ∧ Ph x = y then h.choose else y

theorem withTop_top_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

section
variable {Ph : RealFourSpace → RealFourSpace} {ε : ℝ} {k : ℕ}

theorem norm_sub_id_le (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2) :
    ‖Ph x - x‖ ≤ ε := by
  have := (hC x hx).2 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero] at this

theorem norm_fderiv_sub_id_le (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2) :
    ‖fderiv ℝ (fun x => Ph x - x) x‖ ≤ ε := by
  have := (hC x hx).2 1 (by omega)
  rwa [norm_iteratedFDeriv_one] at this

theorem contDiffAt_sub_id (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2) :
    ContDiffAt ℝ ∞ (fun x => Ph x - x) x := (hC x hx).1.self_of_nhds

theorem norm_sub_id_sub_le_mul_norm_sub (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) {x x' : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2)
    (hx' : x' ∈ ball (0 : RealFourSpace) 2) : ‖(Ph x - x) - (Ph x' - x')‖ ≤ ε * ‖x - x'‖ :=
  (convex_ball (0 : RealFourSpace) 2).norm_image_sub_le_of_norm_fderiv_le (f := fun x => Ph x - x)
    (fun z hz => (contDiffAt_sub_id hC hz).differentiableAt withTop_top_ne_zero) (fun z hz => norm_fderiv_sub_id_le hC hz) hx' hx

theorem inj (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) (hε : ε ≤ 1 / 4) {x x' : RealFourSpace}
    (hx : x ∈ ball (0 : RealFourSpace) 2) (hx' : x' ∈ ball (0 : RealFourSpace) 2) (h : Ph x = Ph x') : x = x' := by
  have h1 := norm_sub_id_sub_le_mul_norm_sub hC hx hx'
  have e : (Ph x - x) - (Ph x' - x') = -(x - x') := by rw [h]; abel
  rw [e, norm_neg] at h1
  have h2 : ‖x - x'‖ ≤ 0 := by nlinarith [norm_nonneg (x - x')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

theorem exists_preimage_norm_le (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) (hε : ε ≤ 1 / 4) {y : RealFourSpace}
    (hy : y ∈ ball (0 : RealFourSpace) 1) : ∃ x : RealFourSpace, ‖x‖ ≤ 5 / 4 ∧ Ph x = y := by
  set T : RealFourSpace → RealFourSpace := fun x => y - (Ph x - x) with hT
  have hs : closedBall (0 : RealFourSpace) (5 / 4) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hmaps : MapsTo T (closedBall 0 (5 / 4)) (closedBall 0 (5 / 4)) := by
    intro x hx
    have h1 := norm_sub_id_le hC (hs hx)
    rw [mem_ball_zero_iff] at hy
    rw [mem_closedBall_zero_iff]
    calc ‖T x‖ ≤ ‖y‖ + ‖Ph x - x‖ := norm_sub_le _ _
      _ ≤ 5 / 4 := by linarith
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm]
    have h1 := norm_sub_id_sub_le_mul_norm_sub hC (hs a.2) (hs b.2)
    have e : T a - T b = -((Ph a - a) - (Ph b - b)) := by simp only [hT]; abel
    rw [e, norm_neg]
    push_cast
    nlinarith [norm_nonneg ((a : RealFourSpace) - b)]
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hcon
    (mem_closedBall_self (by norm_num) : (0 : RealFourSpace) ∈ closedBall 0 (5 / 4)) (edist_ne_top _ _)
  refine ⟨x, mem_closedBall_zero_iff.1 hx, ?_⟩
  have h3 : T x = x := hfix
  simp only [hT] at h3
  calc Ph x = y - (y - (Ph x - x) - x) := by abel
    _ = y := by rw [h3, sub_self, sub_zero]

theorem norm_invOnBall_lt_and_apply_eq (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) (hε : ε ≤ 1 / 4) {y : RealFourSpace}
    (hy : y ∈ ball (0 : RealFourSpace) 1) : ‖invOnBall Ph y‖ < 3 / 2 ∧ Ph (invOnBall Ph y) = y := by
  obtain ⟨x, hx, hxy⟩ := exists_preimage_norm_le hC hε hy
  have h : ∃ x : RealFourSpace, ‖x‖ < 3 / 2 ∧ Ph x = y := ⟨x, by linarith, hxy⟩
  simp only [invOnBall, dif_pos h]
  exact h.choose_spec

theorem invOnBall_apply_left (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) (hε : ε ≤ 1 / 4) {x : RealFourSpace}
    (hx : ‖x‖ < 3 / 2) : invOnBall Ph (Ph x) = x := by
  have h : ∃ x' : RealFourSpace, ‖x'‖ < 3 / 2 ∧ Ph x' = Ph x := ⟨x, hx, rfl⟩
  simp only [invOnBall, dif_pos h]
  exact inj hC hε (mem_ball_zero_iff.2 (by linarith [h.choose_spec.1])) (mem_ball_zero_iff.2 (by linarith))
    h.choose_spec.2

theorem invOnBall_zero (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) (hε : ε ≤ 1 / 4) (h0 : Ph 0 = 0) :
    invOnBall Ph 0 = 0 := by
  have := invOnBall_apply_left hC hε (x := 0) (by simp)
  rwa [h0] at this

theorem norm_invOnBall_sub_le (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) (hε : ε ≤ 1 / 4) {y : RealFourSpace}
    (hy : y ∈ ball (0 : RealFourSpace) 1) : ‖invOnBall Ph y - y‖ ≤ ε := by
  obtain ⟨h1, h2⟩ := norm_invOnBall_lt_and_apply_eq hC hε hy
  have := norm_sub_id_le hC (mem_ball_zero_iff.2 (by linarith) : invOnBall Ph y ∈ ball (0 : RealFourSpace) 2)
  rw [h2] at this
  rwa [norm_sub_rev]

theorem contDiffAt_invOnBall_and_fderiv_eq (hC : IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε) (hε : ε ≤ 1 / 4) {y : RealFourSpace}
    (hy : y ∈ ball (0 : RealFourSpace) 1) : ContDiffAt ℝ ∞ (invOnBall Ph) y ∧
    fderiv ℝ (invOnBall Ph) y = ((1 : RealFourSpace →L[ℝ] RealFourSpace) + fderiv ℝ (fun x => Ph x - x) (invOnBall Ph y)).inverse := by
  obtain ⟨h1, h2⟩ := norm_invOnBall_lt_and_apply_eq hC hε hy
  set x0 := invOnBall Ph y with hx0d
  have hx0 : x0 ∈ ball (0 : RealFourSpace) 2 := mem_ball_zero_iff.2 (by linarith)
  set A := fderiv ℝ (fun x => Ph x - x) x0 with hAd
  have hA : ‖-A‖ < 1 := by rw [norm_neg]; linarith [norm_fderiv_sub_id_le hC hx0]
  set e : RealFourSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace (Units.oneSub (-A) hA) with hed
  have he : (e : RealFourSpace →L[ℝ] RealFourSpace) = 1 + A := by
    ext1 v
    simp [hed, ContinuousLinearEquiv.unitsEquiv_apply, Units.val_oneSub]
  have hcf := contDiffAt_sub_id hC hx0
  have hev : Ph =ᶠ[𝓝 x0] fun x => x + (Ph x - x) := Filter.Eventually.of_forall fun x => by simp
  have hcd : ContDiffAt ℝ ∞ Ph x0 := (contDiffAt_id.add hcf).congr_of_eventuallyEq hev
  have h3 : HasFDerivAt (fun x => x + (Ph x - x)) ((1 : RealFourSpace →L[ℝ] RealFourSpace) + A) x0 :=
    (hasFDerivAt_id x0).add (hcf.differentiableAt withTop_top_ne_zero).hasFDerivAt
  have hder : HasFDerivAt Ph (e : RealFourSpace →L[ℝ] RealFourSpace) x0 := by rw [he]; exact h3.congr_of_eventuallyEq hev
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hloc := hcd.to_localInverse hder hn
  have hs := hcd.hasStrictFDerivAt' hder hn
  have hleft : ∀ᶠ x in 𝓝 x0, invOnBall Ph (Ph x) = x := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1 : x0 ∈ ball (0 : RealFourSpace) (3 / 2))] with x hx
    exact invOnBall_apply_left hC hε (mem_ball_zero_iff.1 hx)
  have huniq := hs.localInverse_unique hleft
  have hd := hs.to_localInverse
  rw [h2] at huniq hloc hd
  refine ⟨hloc.congr_of_eventuallyEq huniq, ?_⟩
  rw [(hd.hasFDerivAt.congr_of_eventuallyEq huniq).fderiv, ← he, ContinuousLinearMap.inverse_equiv]

end
end MonopoleEquations.NearIdentityInverse
