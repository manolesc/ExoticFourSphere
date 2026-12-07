import MonopoleEquations.BubblingCompactness.QuadraticCutoffDerivatives
open scoped ContDiff RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace QuadraticCutoffEstimate

theorem le_div_add_div_sqrt_of_mul_sq_le (a c s W : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hs : 0 ≤ s) (_hW : 0 ≤ W)
    (h : c * W ^ 2 ≤ a * W + s ^ 2) : W ≤ a / c + s / √c := by
  have hq : 0 < √c := Real.sqrt_pos.2 hc
  have hqq : √c * √c = c := Real.mul_self_sqrt hc.le
  set q := √c
  by_contra hlt
  push Not at hlt
  set T := a / c + s / q
  have hT0 : 0 ≤ T := by positivity
  have hcT : c * T = a + q * s := by
    simp only [T]; rw [← hqq]; field_simp
  have h1 : q * s < c * W - a := by nlinarith
  have h2 : T * (c * W - a) < W * (c * W - a) := by
    apply mul_lt_mul_of_pos_right hlt; nlinarith [mul_nonneg hq.le hs]
  have h3 : T * (q * s) ≤ T * (c * W - a) := mul_le_mul_of_nonneg_left h1.le hT0
  have h4 : s ^ 2 ≤ T * (q * s) := by
    have : T * (q * s) = (a / c) * (q * s) + s ^ 2 := by
      simp only [T]; field_simp
    rw [this]; have : 0 ≤ a / c * (q * s) := by positivity
    linarith
  nlinarith

theorem mul_mul_le_of_nonpos_at_max (K c B r E g LG P S : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hr : 0 < r)
    (hE : 0 < E) (hE1 : E ≤ r ^ 2 / 4) (hg : 0 ≤ g) (hLG : c * g ^ 2 - B ≤ LG)
    (hP : |P| ≤ 12 * K ^ 2) (hS : S ≤ 4 * (r ^ 2 * K ^ 2))
    (hL : E * E * LG + 2 * g * E * P - 6 * g * S ≤ 0) :
    E * E * g ≤ 30 * K ^ 2 * r ^ 2 / c + (r ^ 4 * √B / 16) / √c := by
  have hK : 0 ≤ K ^ 2 := sq_nonneg K
  have hEP : -(E * P) ≤ 3 * r ^ 2 * K ^ 2 := by
    have := neg_abs_le P
    have h1 : E * (-P) ≤ E * (12 * K ^ 2) := mul_le_mul_of_nonneg_left (by linarith [neg_le_abs P]) hE.le
    have h2 : E * (12 * K ^ 2) ≤ r ^ 2 / 4 * (12 * K ^ 2) := mul_le_mul_of_nonneg_right hE1 (by positivity)
    nlinarith
  have h1 : E * E * (c * g ^ 2 - B) ≤ 30 * K ^ 2 * r ^ 2 * g := by
    have := mul_le_mul_of_nonneg_left hLG (mul_nonneg hE.le hE.le)
    have h2 : g * (-(E * P)) ≤ g * (3 * r ^ 2 * K ^ 2) := mul_le_mul_of_nonneg_left hEP hg
    have h3 : g * S ≤ g * (4 * (r ^ 2 * K ^ 2)) := mul_le_mul_of_nonneg_left hS hg
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hE.le hE.le)
  have hE4 : E * E * (E * E) ≤ r ^ 8 / 256 := by
    have : E * E ≤ r ^ 2 / 4 * (r ^ 2 / 4) := mul_le_mul hE1 hE1 hE.le (by positivity)
    have := mul_le_mul this this (by positivity) (by positivity)
    nlinarith
  have hsB : √B ^ 2 = B := Real.sq_sqrt hB
  apply le_div_add_div_sqrt_of_mul_sq_le (30 * K ^ 2 * r ^ 2) c (r ^ 4 * √B / 16) (E * E * g) hc (by positivity) (by positivity)
    (by positivity)
  have : (r ^ 4 * √B / 16) ^ 2 = r ^ 8 / 256 * B := by rw [div_pow, mul_pow, hsB]; ring
  rw [this]
  have := mul_le_mul_of_nonneg_right hE4 hB
  nlinarith

end QuadraticCutoffEstimate

theorem quadraticSubsolutionInteriorBound [Fact FrameSumSecondDerivRules] : QuadraticSubsolutionInteriorBound := by
  intro K c hc
  refine ⟨480 * K ^ 2 / c + 1 / √c + 1, by positivity, ?_⟩
  intro e G x r B hr hr1 hB he hFB hG hLG
  obtain ⟨hmax, hprod, -, -⟩ := (Fact.out : FrameSumSecondDerivRules) e (ball x r) he
  have hηd : ContDiff ℝ ∞ (QuadraticCutoffEstimate.quadraticCutoff x r) := QuadraticCutoffEstimate.contDiff_quadraticCutoff x r
  have hη : ∀ i, e.directionalDeriv i (QuadraticCutoffEstimate.quadraticCutoff x r) = QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i := QuadraticCutoffEstimate.directionalDeriv_quadraticCutoff e x r
  have hsub : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hηη : ContDiff ℝ ∞ (fun y => QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y) :=
    hηd.mul hηd
  have hwsm : ContDiffOn ℝ ∞ (fun y => (QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y) * G y)
      (ball x r) := hηη.contDiffOn.mul hG
  obtain ⟨y0, hy0, hmax0⟩ := (isCompact_closedBall x (r / 2)).exists_isMaxOn
    (nonempty_closedBall.2 (by linarith)) (hwsm.continuousOn.mono hsub)
  have hx : x ∈ closedBall x (r / 2) := mem_closedBall_self (by linarith)
  have hwx0 : QuadraticCutoffEstimate.quadraticCutoff x r x * QuadraticCutoffEstimate.quadraticCutoff x r x * G x ≤
      QuadraticCutoffEstimate.quadraticCutoff x r y0 * QuadraticCutoffEstimate.quadraticCutoff x r y0 * G y0 := hmax0 hx
  have hηx : QuadraticCutoffEstimate.quadraticCutoff x r x = r ^ 2 / 4 := by simp [QuadraticCutoffEstimate.quadraticCutoff]; ring
  rw [hηx] at hwx0
  have key : QuadraticCutoffEstimate.quadraticCutoff x r y0 * QuadraticCutoffEstimate.quadraticCutoff x r y0 * G y0 ≤
      30 * K ^ 2 * r ^ 2 / c + (r ^ 4 * √B / 16) / √c := by
    have hy0n : ‖y0 - x‖ ≤ r / 2 := by rw [mem_closedBall, dist_eq_norm] at hy0; exact hy0
    have hy0r : y0 ∈ ball x r := hsub hy0
    have hg0 : 0 ≤ G y0 := (hLG y0 hy0r).1
    have hEnn : 0 ≤ QuadraticCutoffEstimate.quadraticCutoff x r y0 := by
      simp only [QuadraticCutoffEstimate.quadraticCutoff]
      nlinarith [norm_nonneg (y0 - x)]
    have hE1 : QuadraticCutoffEstimate.quadraticCutoff x r y0 ≤ r ^ 2 / 4 := by
      simp only [QuadraticCutoffEstimate.quadraticCutoff]
      nlinarith [norm_nonneg (y0 - x)]
    have hRHS : 0 ≤ 30 * K ^ 2 * r ^ 2 / c + (r ^ 4 * √B / 16) / √c := by positivity
    by_cases hE0 : QuadraticCutoffEstimate.quadraticCutoff x r y0 = 0
    · rw [hE0]; simpa using hRHS
    have hEpos : 0 < QuadraticCutoffEstimate.quadraticCutoff x r y0 := lt_of_le_of_ne hEnn (Ne.symm hE0)
    have hyb : y0 ∈ ball x (r / 2) := by
      rw [mem_ball, dist_eq_norm]
      have : ‖y0 - x‖ ^ 2 < (r / 2) ^ 2 := by simp only [QuadraticCutoffEstimate.quadraticCutoff] at hEpos; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) this
    have hloc : IsLocalMax (fun y => QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y * G y) y0 :=
      hmax0.isLocalMax (Filter.mem_of_superset (isOpen_ball.mem_nhds hyb) ball_subset_closedBall)
    obtain ⟨hL0, hd0⟩ := hmax _ hwsm y0 hy0r hloc
    have hLw := (hprod _ _ hηη.contDiffOn hG y0 hy0r).1
    have hLηη := (hprod _ _ hηd.contDiffOn hηd.contDiffOn y0 hy0r).1
    beta_reduce at hLw hLηη
    simp only [hη] at hLηη
    have hGd : DifferentiableAt ℝ G y0 :=
      (hG.differentiableOn (by simp) y0 hy0r).differentiableAt (isOpen_ball.mem_nhds hy0r)
    have hηdd : DifferentiableAt ℝ (QuadraticCutoffEstimate.quadraticCutoff x r) y0 := hηd.differentiable (by simp) y0
    have hdηη : ∀ i, e.directionalDeriv i (fun y => QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y) y0 =
        QuadraticCutoffEstimate.quadraticCutoff x r y0 * QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 +
          QuadraticCutoffEstimate.quadraticCutoff x r y0 * QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 := fun i => by
      rw [QuadraticCutoffEstimate.directionalDeriv_mul_of_differentiableAt e i _ _ y0 hηdd hηdd, hη]
    have hdw : ∀ i, e.directionalDeriv i (fun y => QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y * G y) y0 =
        (QuadraticCutoffEstimate.quadraticCutoff x r y0 * QuadraticCutoffEstimate.quadraticCutoff x r y0) * e.directionalDeriv i G y0 +
          G y0 * e.directionalDeriv i (fun y => QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y) y0 := fun i =>
      QuadraticCutoffEstimate.directionalDeriv_mul_of_differentiableAt e i (fun y => QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y) G y0
        (hηη.differentiable (by simp) y0) hGd
    have hdi : ∀ i, QuadraticCutoffEstimate.quadraticCutoff x r y0 * e.directionalDeriv i G y0 =
        -2 * G y0 * QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 := by
      intro i
      have h := hd0 i
      rw [hdw i, hdηη i] at h
      have h2 : QuadraticCutoffEstimate.quadraticCutoff x r y0 * (QuadraticCutoffEstimate.quadraticCutoff x r y0 * e.directionalDeriv i G y0 +
          2 * G y0 * QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hE0
      · linear_combination h3
    have hsum : ∑ i, e.directionalDeriv i (fun y => QuadraticCutoffEstimate.quadraticCutoff x r y * QuadraticCutoffEstimate.quadraticCutoff x r y) y0 *
        e.directionalDeriv i G y0 = -4 * G y0 * ∑ i, QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdηη i]
      linear_combination (2 * QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0) * hdi i
    have hLη' : frameSumSecondDeriv e (QuadraticCutoffEstimate.quadraticCutoff x r) y0 = ∑ i, e.directionalDeriv i (QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i) y0 := by
      unfold frameSumSecondDeriv; simp only [hη]
    have hFB0 := hFB y0 hy0r
    have hK0 : ‖e y0‖ ≤ K := by
      have := hFB0.2 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
    have hK1 : ‖fderiv ℝ e y0‖ ≤ K := by
      have := hFB0.2 1 le_rfl; rwa [norm_iteratedFDeriv_one] at this
    have hed : DifferentiableAt ℝ e y0 :=
      (he.contDiffOn.differentiableOn (by simp) y0 hy0r).differentiableAt (isOpen_ball.mem_nhds hy0r)
    have hP : |frameSumSecondDeriv e (QuadraticCutoffEstimate.quadraticCutoff x r) y0| ≤ 12 * K ^ 2 := by
      rw [hLη']
      calc |∑ i, e.directionalDeriv i (QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i) y0|
          ≤ ∑ i, |e.directionalDeriv i (QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i) y0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 4, 3 * K ^ 2 := Finset.sum_le_sum fun i _ =>
            QuadraticCutoffEstimate.abs_directionalDeriv_frameDerivQuadraticCutoff_le e x r K i y0 hr1 hy0n hed hK0 hK1
        _ = 12 * K ^ 2 := by simp; ring
    have hS : ∑ i, QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 ^ 2 ≤ 4 * (r ^ 2 * K ^ 2) := by
      calc ∑ i, QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 ^ 2 ≤ ∑ _i : Fin 4, r ^ 2 * K ^ 2 :=
            Finset.sum_le_sum fun i _ => QuadraticCutoffEstimate.sq_frameDerivQuadraticCutoff_le e x r K i y0 hy0n hK0
        _ = 4 * (r ^ 2 * K ^ 2) := by simp
    apply QuadraticCutoffEstimate.mul_mul_le_of_nonpos_at_max K c B r _ (G y0) (frameSumSecondDeriv e G y0) _ _ hc hB hr hEpos hE1 hg0
      (hLG y0 hy0r).2 hP hS
    have hsq : ∑ i, QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 * QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 =
        ∑ i, QuadraticCutoffEstimate.frameDerivQuadraticCutoff e x i y0 ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hLw, hLηη, hsum, hsq] at hL0
    linear_combination hL0
  have hgx : G x ≤ 480 * K ^ 2 / c * (1 / r ^ 2) + 1 / √c * √B := by
    have hq : 0 < √c := Real.sqrt_pos.2 hc
    have hr4 : 0 < r ^ 4 := by positivity
    have e1 : 480 * K ^ 2 / c * (1 / r ^ 2) * r ^ 4 = 16 * (30 * K ^ 2 * r ^ 2 / c) := by
      field_simp; ring
    have e2 : 1 / √c * √B * r ^ 4 = 16 * ((r ^ 4 * √B / 16) / √c) := by
      field_simp
    rw [← mul_le_mul_iff_of_pos_right hr4, add_mul, e1, e2]
    nlinarith
  have h1 : 0 ≤ 1 / r ^ 2 := by positivity
  have h2 : 0 ≤ √B := Real.sqrt_nonneg B
  have h3 : 0 ≤ 480 * K ^ 2 / c := by positivity
  have h4 : 0 ≤ 1 / √c := by positivity
  nlinarith

instance instFactQuadraticSubsolutionInteriorBound [Fact FrameSumSecondDerivRules] : Fact QuadraticSubsolutionInteriorBound := ⟨quadraticSubsolutionInteriorBound⟩

end MonopoleEquations
