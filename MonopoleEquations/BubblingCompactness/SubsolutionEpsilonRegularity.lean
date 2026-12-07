import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace MeanValueMaxPoint

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V)
    (hVU : V ⊆ U) : e.IsSmoothOn V :=
  ⟨hV, h.contDiffOn.mono hVU, fun y hy => h.isInvertible y (hVU hy)⟩

theorem frameBoundedOn_mono {e : Frame} {S T : Set RealFourSpace} {k : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hT : T ⊆ S) : FrameBoundedOn e T k K :=
  fun y hy => h y (hT hy)

theorem sqrt_sixteen_mul (c : ℝ) : √(16 * c) = 4 * √c := by
  rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem le_two_mul_of_meanValue_ineq {C c I A a' ρ : ℝ} (_hC : 0 < C) (hc : 0 ≤ c) (_hI : 0 ≤ I) (_hA : 0 ≤ A)
    (_ha : 0 ≤ a') (_hρ : 0 < ρ) (ht : 256 * C * a' * √c * ρ ^ 2 ≤ 1) (h16 : 16 * C * ρ ≤ 1 / 4)
    (hmv : c ≤ C * (I / ρ ^ 4 + (A + a' * (16 * c * √(16 * c))) * ρ ^ 2 + ρ * (16 * c))) :
    c ≤ 2 * (C * I / ρ ^ 4 + C * A * ρ ^ 2) := by
  rw [sqrt_sixteen_mul] at hmv
  have e1 : C * (I / ρ ^ 4 + (A + a' * (16 * c * (4 * √c))) * ρ ^ 2 + ρ * (16 * c)) =
      C * I / ρ ^ 4 + C * A * ρ ^ 2 + c * (256 * C * a' * √c * ρ ^ 2) / 4 + c * (16 * C * ρ) := by
    ring
  have h1 : c * (256 * C * a' * √c * ρ ^ 2) ≤ c * 1 := mul_le_mul_of_nonneg_left ht hc
  have h2 : c * (16 * C * ρ) ≤ c * (1 / 4) := mul_le_mul_of_nonneg_left h16 hc
  rw [e1] at hmv
  linarith

theorem mul_div_pow_four_le_quarter {C c I a' : ℝ} (hC : 0 < C) (hc : 0 < c) (_hI : 0 ≤ I) (ha : 0 < a')
    (hε : I ≤ 1 / (4 * 256 ^ 2 * C ^ 3 * a' ^ 2)) :
    C * I / (1 / √(256 * C * a' * √c)) ^ 4 ≤ c / 4 := by
  have hs : 0 < 256 * C * a' * √c := by positivity
  have e1 : (1 / √(256 * C * a' * √c)) ^ 4 = 1 / (256 * C * a' * √c) ^ 2 := by
    rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs.le]
  rw [e1, div_div_eq_mul_div, div_one]
  have e2 : (256 * C * a' * √c) ^ 2 = 256 ^ 2 * C ^ 2 * a' ^ 2 * c := by
    rw [mul_pow, Real.sq_sqrt hc.le]; ring
  rw [e2]
  have hp : 0 < 4 * 256 ^ 2 * C ^ 3 * a' ^ 2 := by positivity
  rw [le_div_iff₀ hp] at hε
  nlinarith

theorem exists_max_pow_four_dist_mul_on_closedBall (u : RealFourSpace → ℝ) (x : RealFourSpace) {r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (closedBall x (r / 2))) : ∃ y0 ∈ closedBall x (r / 2),
    ∀ y ∈ closedBall x (r / 2), (r / 2 - dist y x) ^ 4 * u y ≤ (r / 2 - dist y0 x) ^ 4 * u y0 := by
  have hc : ContinuousOn (fun y => (r / 2 - dist y x) ^ 4 * u y) (closedBall x (r / 2)) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow 4).continuousOn.mul hu
  obtain ⟨y0, hy0, hmax⟩ := (isCompact_closedBall x (r / 2)).exists_isMaxOn
    (nonempty_closedBall.2 (by linarith)) hc
  exact ⟨y0, hy0, fun y hy => hmax hy⟩

theorem le_bound_of_max_point_bounds {r d ρ0 C A I c ux : ℝ} (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r / 4)
    (hρ0 : 0 < ρ0) (hρ1 : ρ0 ≤ 1) (hC : 0 < C) (hA : 0 ≤ A) (hI : 0 ≤ I) (_hc : 0 ≤ c)
    (h1 : (r / 2) ^ 4 * ux ≤ 16 * d ^ 4 * c)
    (h2 : c ≤ 4 * C * A * d ^ 2 + 2 * C * I / (ρ0 ^ 4 * d ^ 4)) :
    ux ≤ (C + 512 * C / ρ0 ^ 4) * (A * r ^ 2 + I / r ^ 4) := by
  have hd4 : 0 < d ^ 4 := by positivity
  have h3 : 16 * d ^ 4 * c ≤ 64 * C * A * d ^ 6 + 32 * C * I / ρ0 ^ 4 := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * d ^ 4)
    have e : 16 * d ^ 4 * (4 * C * A * d ^ 2 + 2 * C * I / (ρ0 ^ 4 * d ^ 4)) =
        64 * C * A * d ^ 6 + 32 * C * I / ρ0 ^ 4 := by
      field_simp; ring
    linarith
  have hd6 : d ^ 6 ≤ (r / 4) ^ 6 := pow_le_pow_left₀ hd.le hdr 6
  have h4 : 64 * C * A * d ^ 6 ≤ 64 * C * A * (r / 4) ^ 6 :=
    mul_le_mul_of_nonneg_left hd6 (by positivity)
  have h5 : (r / 2) ^ 4 * ux ≤ (r / 2) ^ 4 * (C * A * r ^ 2 / 4 + 512 * C * I / (ρ0 ^ 4 * r ^ 4)) := by
    have e : (r / 2) ^ 4 * (C * A * r ^ 2 / 4 + 512 * C * I / (ρ0 ^ 4 * r ^ 4)) =
        64 * C * A * (r / 4) ^ 6 + 32 * C * I / ρ0 ^ 4 := by
      field_simp; ring
    linarith
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  have hρ4 : ρ0 ^ 4 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have h7 : C * A * r ^ 2 / 4 ≤ C * (A * r ^ 2) := by
    have : 0 ≤ C * (A * r ^ 2) := by positivity
    linarith
  have e8 : 512 * C * I / (ρ0 ^ 4 * r ^ 4) = 512 * C / ρ0 ^ 4 * (I / r ^ 4) := by
    field_simp
  have h9 : 0 ≤ 512 * C / ρ0 ^ 4 * (A * r ^ 2) := by positivity
  have h10 : 0 ≤ C * (I / r ^ 4) := by positivity
  have e11 : (C + 512 * C / ρ0 ^ 4) * (A * r ^ 2 + I / r ^ 4) = C * (A * r ^ 2) + C * (I / r ^ 4) +
      512 * C / ρ0 ^ 4 * (A * r ^ 2) + 512 * C / ρ0 ^ 4 * (I / r ^ 4) := by ring
  rw [e11]; linarith

end MeanValueMaxPoint

open MeanValueMaxPoint in
theorem subsolutionEpsilonRegularity_of_meanValueInequality [Fact MeanValueInequality] : SubsolutionEpsilonRegularity := by
  intro K a
  obtain ⟨C, hC, hMV⟩ := (Fact.out : MeanValueInequality) K
  set a' : ℝ := |a| + 1 with ha'
  have ha'0 : 0 < a' := by positivity
  set ρ0 : ℝ := min 1 (1 / (64 * C)) with hρ0
  have hρ0p : 0 < ρ0 := lt_min one_pos (by positivity)
  have hρ01 : ρ0 ≤ 1 := min_le_left _ _
  have hρ0C : 16 * C * ρ0 ≤ 1 / 4 := by
    have h1 : ρ0 ≤ 1 / (64 * C) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * C)
    have e : 16 * C * (1 / (64 * C)) = 1 / 4 := by field_simp; norm_num
    rw [e] at h2
    linarith
  refine ⟨1 / (4 * 256 ^ 2 * C ^ 3 * a' ^ 2), C + 512 * C / ρ0 ^ 4, by positivity, by positivity, ?_⟩
  intro e u x r A hr hr1 hA he hK hu hint hL hε
  set I := ∫ y in ball x r, u y with hIdef
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball (fun y hy => (hL y hy).1)
  have hRHS : 0 ≤ (C + 512 * C / ρ0 ^ 4) * (A * r ^ 2 + I / r ^ 4) := by positivity
  have hcb : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  obtain ⟨y0, hy0, hmax⟩ := exists_max_pow_four_dist_mul_on_closedBall u x hr (hu.continuousOn.mono hcb)
  set c := u y0 with hcdef
  set s := r / 2 - dist y0 x with hsdef
  have hs0 : 0 ≤ s := by rw [mem_closedBall] at hy0; linarith
  have hsr : s ≤ r / 2 := by linarith [dist_nonneg (x := y0) (y := x)]
  have hc0 : 0 ≤ c := (hL y0 (hcb hy0)).1
  have hx := hmax x (mem_closedBall_self (by linarith))
  rw [dist_self, sub_zero] at hx
  have hr4 : 0 < (r / 2) ^ 4 := by positivity
  by_cases hpos : 0 < s ∧ 0 < c
  swap
  · have h0 : s ^ 4 * c = 0 := by
      rcases not_and_or.1 hpos with h | h
      · rw [show s = 0 by linarith]; ring
      · rw [show c = 0 by linarith]; ring
    rw [h0] at hx
    have : u x ≤ 0 := le_of_mul_le_mul_left (by linarith) hr4
    linarith
  obtain ⟨hs, hc⟩ := hpos
  set d := s / 2 with hddef
  have hd : 0 < d := by positivity
  have hdr : d ≤ r / 4 := by linarith
  have hball : ball y0 d ⊆ ball x r := by
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y y0 x]
  have hs4 : s ^ 4 = 16 * d ^ 4 := by rw [hddef]; ring
  have hloc : ∀ y ∈ ball y0 d, u y ≤ 16 * c := by
    intro y hy
    have hyy : dist y y0 < d := hy
    have hyx : dist y x ≤ dist y y0 + dist y0 x := dist_triangle _ _ _
    have hmem : y ∈ closedBall x (r / 2) := by rw [mem_closedBall]; linarith
    have h1 := hmax y hmem
    have hu0 := (hL y (hball hy)).1
    have hdy : d ≤ r / 2 - dist y x := by linarith
    have h2 : d ^ 4 * u y ≤ (r / 2 - dist y x) ^ 4 * u y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hdy 4) hu0
    have h3 : d ^ 4 * u y ≤ d ^ 4 * (16 * c) := by rw [hs4] at h1; linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  set ρ1 := 1 / √(256 * C * a' * √c) with hρ1def
  have hρ1 : 0 < ρ1 := by positivity
  have hρ1sq : 256 * C * a' * √c * ρ1 ^ 2 = 1 := by
    have hq : 0 < 256 * C * a' * √c := by positivity
    rw [hρ1def, div_pow, one_pow, Real.sq_sqrt hq.le]
    field_simp
  set ρ := min ρ1 (min d ρ0) with hρdef
  have hρ : 0 < ρ := lt_min hρ1 (lt_min hd hρ0p)
  have hρd : ρ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hρρ0 : ρ ≤ ρ0 := (min_le_right _ _).trans (min_le_right _ _)
  have hρρ1 : ρ ≤ ρ1 := min_le_left _ _
  have ht : 256 * C * a' * √c * ρ ^ 2 ≤ 1 := by
    rw [← hρ1sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρρ1 2) (by positivity)
  have h16 : 16 * C * ρ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hρρ0 (by positivity)).trans hρ0C
  have hsub : ball y0 ρ ⊆ ball x r := (ball_subset_ball hρd).trans hball
  have hmv := hMV e u y0 ρ (16 * c) (A + a' * (16 * c * √(16 * c))) hρ (hρρ0.trans hρ01)
    (by positivity) (isSmoothOn_mono he isOpen_ball hsub) (frameBoundedOn_mono hK hsub) (hu.mono hsub)
    (by
      intro y hy
      have hu0 := (hL y (hsub hy)).1
      have huy := hloc y (ball_subset_ball hρd hy)
      refine ⟨hu0, huy, ?_⟩
      have hl := (hL y (hsub hy)).2
      have hX : 0 ≤ u y * √(u y) := by positivity
      have hXY : u y * √(u y) ≤ 16 * c * √(16 * c) :=
        mul_le_mul huy (Real.sqrt_le_sqrt huy) (Real.sqrt_nonneg _) (by positivity)
      have haa : a ≤ a' := by linarith [le_abs_self a]
      have : a * (u y * √(u y)) ≤ a' * (16 * c * √(16 * c)) :=
        calc a * (u y * √(u y)) ≤ a' * (u y * √(u y)) := mul_le_mul_of_nonneg_right haa hX
          _ ≤ a' * (16 * c * √(16 * c)) := mul_le_mul_of_nonneg_left hXY ha'0.le
      linarith)
  have hint2 : (∫ y in ball y0 ρ, u y) ≤ I :=
    setIntegral_mono_set hint
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => (hL y hy).1))
      (Eventually.of_forall hsub)
  have hmv' : c ≤ C * (I / ρ ^ 4 + (A + a' * (16 * c * √(16 * c))) * ρ ^ 2 + ρ * (16 * c)) := by
    calc c ≤ _ := hmv
      _ ≤ _ := by gcongr
  have hcore := le_two_mul_of_meanValue_ineq hC hc.le hI0 hA ha'0.le hρ ht h16 hmv'
  have h2 : c ≤ 4 * C * A * d ^ 2 + 2 * C * I / (ρ0 ^ 4 * d ^ 4) := by
    have hlast : 0 ≤ 2 * C * I / (ρ0 ^ 4 * d ^ 4) := by positivity
    have hAd : C * A * ρ ^ 2 ≤ C * A * d ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρd 2) (by positivity)
    by_cases hcase : ρ1 ≤ min d ρ0
    · have hρe : ρ = ρ1 := min_eq_left hcase
      have hc1 := mul_div_pow_four_le_quarter hC hc hI0 ha'0 hε
      rw [← hρ1def, ← hρe] at hc1
      have hCA : 0 ≤ C * A * d ^ 2 := by positivity
      linarith
    · have hρe : ρ = min d ρ0 := min_eq_right (not_le.1 hcase).le
      have hlow : ρ0 * d ≤ ρ := by
        rw [hρe]
        refine le_min ?_ ?_
        · exact mul_le_of_le_one_left hd.le hρ01
        · exact mul_le_of_le_one_right hρ0p.le (by linarith)
      have hI4 : C * I / ρ ^ 4 ≤ C * I / (ρ0 ^ 4 * d ^ 4) := by
        rw [← mul_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hlow 4)
      have e : 2 * C * I / (ρ0 ^ 4 * d ^ 4) = 2 * (C * I / (ρ0 ^ 4 * d ^ 4)) := by ring
      have hCA : 0 ≤ C * A * d ^ 2 := by positivity
      linarith
  have h1 : (r / 2) ^ 4 * u x ≤ 16 * d ^ 4 * c := by rw [← hs4]; exact hx
  exact le_bound_of_max_point_bounds hr hd hdr hρ0p hρ01 hC hA hI0 hc.le h1 h2

instance instFactSubsolutionEpsilonRegularity [Fact MeanValueInequality] : Fact SubsolutionEpsilonRegularity := ⟨subsolutionEpsilonRegularity_of_meanValueInequality⟩

end MonopoleEquations
