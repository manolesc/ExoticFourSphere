import MonopoleEquations.BubblingCompactness.InverseFrameBarrier
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InverseFrameBarrier

theorem contDiffOn_barrier (e : Frame) {U : Set RealFourSpace} (hU : ∀ y ∈ U, 0 < inverseFrameSqNorm e y) (K1 δ η : ℝ) :
    ContDiffOn ℝ ∞ (barrier e K1 δ η) U :=
  (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_inverseFrameSqNorm_rpow e hU _))).add
    (contDiffOn_const.mul (contDiffOn_inverseFrameSqNorm_rpow e hU _))

theorem le_mul_barrier_of_subsolution (hL : FrameSumSecondDerivRules) {e : Frame} {u : RealFourSpace → ℝ} {ρ0 ρ K1 K' δ η M0 : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρρ0 : ρ < ρ0) (hT : (e 0).IsInvertible) (hη : 0 < η) (hK' : 0 < K')
    (heU : e.IsSmoothOn (ball 0 ρ0 \ {0})) (hu : ContDiffOn ℝ ∞ u (ball 0 ρ0 \ {0}))
    (hbar : ∀ y ∈ ball (0 : RealFourSpace) ρ0 \ {0}, K1 * inverseFrameSqNorm e y ^ (δ / 2) ≤ 1 ∧
      frameSumSecondDeriv e (barrier e K1 δ η) y < -(K' * inverseFrameSqNorm e y ^ (δ / 2 - 1)) * barrier e K1 δ η y)
    (hsub : ∀ y ∈ ball (0 : RealFourSpace) ρ0 \ {0}, 0 ≤ u y ∧ u y ≤ K' * inverseFrameSqNorm e y ^ (δ / 2 - 1) ∧
      -(K' * inverseFrameSqNorm e y ^ (δ / 2 - 1) * u y) ≤ frameSumSecondDeriv e u y)
    (hM0 : 0 ≤ M0) (hM : ∀ y ∈ sphere (0 : RealFourSpace) ρ, u y ≤ M0) :
    ∀ y ∈ closedBall (0 : RealFourSpace) ρ \ {0}, u y ≤ M0 * barrier e K1 δ η y := by
  intro y1 hy1
  by_contra hlt
  push_neg at hlt
  set V : Set RealFourSpace := ball 0 ρ0 \ {0} with hVdef
  have hVo : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hVq : ∀ y ∈ V, 0 < inverseFrameSqNorm e y := fun y hy => inverseFrameSqNorm_pos hT (by simpa using hy.2)
  have hψ1 : ∀ y ∈ V, 1 + η * inverseFrameSqNorm e y ^ (-1 + δ / 4) ≤ barrier e K1 δ η y := by
    intro y hy; have := (hbar y hy).1; unfold barrier; linarith
  have hq1 : ∀ y ∈ V, 0 < η * inverseFrameSqNorm e y ^ (-1 + δ / 4) := fun y hy =>
    mul_pos hη (Real.rpow_pos_of_pos (hVq y hy) _)
  have hψpos : ∀ y ∈ V, 0 < barrier e K1 δ η y := fun y hy => by
    linarith [hψ1 y hy, hq1 y hy]
  have hcb : closedBall (0 : RealFourSpace) ρ ⊆ ball 0 ρ0 := closedBall_subset_ball hρρ0
  have hy1V : y1 ∈ V := ⟨hcb hy1.1, hy1.2⟩
  set g : RealFourSpace → ℝ := fun y => u y / barrier e K1 δ η y with hgdef
  set m := g y1 with hmdef
  have hm : M0 < m := by
    rw [hmdef, hgdef]; dsimp only
    rw [lt_div_iff₀ (hψpos y1 hy1V)]; linarith
  obtain ⟨r0, hr0, hr0m⟩ : ∃ r0 > 0, ∀ y ∈ ball (0 : RealFourSpace) r0, (K' / η) * inverseFrameSqNorm e y ^ (δ / 4) < m := by
    have ht := (tendsto_inverseFrameSqNorm_rpow_zero e (p := δ / 4) (by positivity)).const_mul (K' / η)
    rw [mul_zero] at ht
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < m by linarith))
    obtain ⟨ε, hε, hεm⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨ε, hε, fun y hy => hεm (by simpa using hy)⟩
  have hgsmall : ∀ y ∈ V, y ∈ ball (0 : RealFourSpace) r0 → g y < m := by
    intro y hy hyr
    have hq := hVq y hy
    refine lt_of_le_of_lt ?_ (hr0m y hyr)
    rw [hgdef]; dsimp only
    rw [div_le_iff₀ (hψpos y hy)]
    have hsplit : inverseFrameSqNorm e y ^ (δ / 2 - 1) = inverseFrameSqNorm e y ^ (δ / 4) * inverseFrameSqNorm e y ^ (-1 + δ / 4) := by
      rw [← Real.rpow_add hq]; ring_nf
    have h1 : u y ≤ K' / η * inverseFrameSqNorm e y ^ (δ / 4) * (η * inverseFrameSqNorm e y ^ (-1 + δ / 4)) := by
      have := (hsub y hy).2.1
      rw [hsplit] at this
      calc u y ≤ K' * (inverseFrameSqNorm e y ^ (δ / 4) * inverseFrameSqNorm e y ^ (-1 + δ / 4)) := this
        _ = K' / η * inverseFrameSqNorm e y ^ (δ / 4) * (η * inverseFrameSqNorm e y ^ (-1 + δ / 4)) := by field_simp
    have h2 : η * inverseFrameSqNorm e y ^ (-1 + δ / 4) ≤ barrier e K1 δ η y := by linarith [hψ1 y hy]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hy1far : y1 ∉ ball (0 : RealFourSpace) r0 := fun h => lt_irrefl _ (hgsmall y1 hy1V h)
  set r := r0 / 2 with hrdef
  set A : Set RealFourSpace := closedBall 0 ρ \ ball 0 r with hAdef
  have hAV : A ⊆ V := by
    intro y hy
    refine ⟨hcb hy.1, ?_⟩
    intro h0
    rw [mem_singleton_iff] at h0
    apply hy.2
    rw [h0]; exact mem_ball_self (by positivity)
  have hAc : IsCompact A := (isCompact_closedBall 0 ρ).diff isOpen_ball
  have hy1A : y1 ∈ A := ⟨hy1.1, fun h => hy1far (ball_subset_ball (by linarith) h)⟩
  have hgc : ContinuousOn g A :=
    (hu.continuousOn.mono hAV).div ((contDiffOn_barrier e hVq K1 δ η).continuousOn.mono hAV)
      (fun y hy => (hψpos y (hAV hy)).ne')
  obtain ⟨y0, hy0A, hmax⟩ := hAc.exists_isMaxOn ⟨y1, hy1A⟩ hgc
  have hm0 : m ≤ g y0 := hmax hy1A
  have hy0V := hAV hy0A
  have hy0far : y0 ∉ ball (0 : RealFourSpace) r0 := fun h => absurd (hgsmall y0 hy0V h) (not_lt.mpr hm0)
  have hy0in : y0 ∈ ball (0 : RealFourSpace) ρ := by
    by_contra hc
    have hs : y0 ∈ sphere (0 : RealFourSpace) ρ := by
      have h1 := hy0A.1
      rw [mem_closedBall] at h1
      rw [mem_ball, not_lt] at hc
      rw [mem_sphere]; linarith
    have hu0 := (hsub y0 hy0V).1
    have : g y0 ≤ M0 := by
      rw [hgdef]; dsimp only
      exact (div_le_self hu0 (by linarith [hψ1 y0 hy0V, hq1 y0 hy0V])).trans (hM y0 hs)
    linarith
  have hle : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, g y ≤ g y0 := by
    intro y hy
    have hyV : y ∈ V := ⟨ball_subset_ball hρρ0.le hy.1, hy.2⟩
    by_cases hyr : y ∈ ball (0 : RealFourSpace) r0
    · exact (hgsmall y hyV hyr).le.trans hm0
    · refine hmax ⟨ball_subset_closedBall hy.1, fun h => hyr (ball_subset_ball (by linarith) h)⟩
  set ms := g y0 with hmsdef
  have hms : 0 < ms := by linarith
  have hu0 : u y0 = ms * barrier e K1 δ η y0 := by
    rw [hmsdef, hgdef]; dsimp only; rw [div_mul_cancel₀ _ (hψpos y0 hy0V).ne']
  set F : RealFourSpace → ℝ := fun y => u y + (-ms) * barrier e K1 δ η y with hFdef
  have hN : IsOpen (ball (0 : RealFourSpace) ρ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hy0N : y0 ∈ ball (0 : RealFourSpace) ρ \ {0} := ⟨hy0in, hy0V.2⟩
  have hloc : IsLocalMax F y0 := by
    filter_upwards [hN.mem_nhds hy0N] with y hy
    have hyV : y ∈ V := ⟨ball_subset_ball hρρ0.le hy.1, hy.2⟩
    have h1 := hle y hy
    rw [hgdef] at h1; dsimp only at h1
    rw [div_le_iff₀ (hψpos y hyV)] at h1
    rw [hFdef]; dsimp only
    rw [hu0]
    linarith
  have hψc := contDiffOn_barrier e hVq K1 δ η
  have hF : ContDiffOn ℝ ∞ F V := hu.add (contDiffOn_const.mul hψc)
  have hLmax := ((hL e V heU).1 F hF y0 hy0V hloc).1
  have e1 := frameSumSecondDeriv_add hL heU hu (contDiffOn_const (c := -ms) |>.mul hψc) hy0V
  have e2 := frameSumSecondDeriv_const_mul hL heU hψc (-ms) hy0V
  rw [hFdef, e1, e2] at hLmax
  have hb := (hbar y0 hy0V).2
  have hs := (hsub y0 hy0V).2.2
  have h3 := mul_lt_mul_of_neg_left hb (neg_neg_of_pos hms)
  have key : (-ms) * (-(K' * inverseFrameSqNorm e y0 ^ (δ / 2 - 1)) * barrier e K1 δ η y0) =
      K' * inverseFrameSqNorm e y0 ^ (δ / 2 - 1) * u y0 := by rw [hu0]; ring
  linarith

end InverseFrameBarrier
end MonopoleEquations
