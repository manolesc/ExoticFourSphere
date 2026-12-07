import MonopoleEquations.ThinTubeGluing.ExpNegNormSqIntegralBound
import MonopoleEquations.ThinTubeGluing.CotangentTensorFrameExpansion
open scoped Topology RealInnerProductSpace ContDiff ENNReal NNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem exists_ball_norm_sq_le_mul_norm_sq_of_injective (U O : Set RealFourSpace) (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ U) (hne : O.Nonempty)
    (b : RealFourSpace → W →L[ℝ] W') (hb : ContinuousOn b U) (hinj : ∀ x ∈ O, Function.Injective (b x)) :
    ∃ z r c, 0 < r ∧ 0 ≤ c ∧ ball z r ⊆ O ∧ ∀ y ∈ ball z r, ∀ v, ‖v‖ ^ 2 ≤ c * ‖b y v‖ ^ 2 := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨Kn, hKn, hA⟩ := LinearMap.exists_antilipschitzWith (b z).toLinearMap
    (LinearMap.ker_eq_bot.2 (hinj z hz))
  have hbd : ∀ v, ‖v‖ ≤ Kn * ‖b z v‖ := fun v => ZeroHomClass.bound_of_antilipschitz (b z).toLinearMap hA v
  have hK0 : (0:ℝ) < Kn := hKn
  have hcont : ContinuousAt b z := hb.continuousAt (hU.mem_nhds (hOU hz))
  obtain ⟨r1, hr1, hr1b⟩ := Metric.continuousAt_iff.1 hcont (1 / (2 * Kn)) (by positivity)
  obtain ⟨r2, hr2, hr2O⟩ := Metric.isOpen_iff.1 hO z hz
  refine ⟨z, min r1 r2, 4 * (Kn:ℝ) ^ 2, lt_min hr1 hr2, by positivity, fun y hy => hr2O ?_, ?_⟩
  · exact Metric.ball_subset_ball (min_le_right _ _) hy
  intro y hy v
  have hy1 : dist y z < r1 := lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_left _ _)
  have hd : ‖b y - b z‖ < 1 / (2 * Kn) := by rw [← dist_eq_norm]; exact hr1b hy1
  have h1 : ‖b z v‖ ≤ ‖b y v‖ + ‖(b y - b z) v‖ := by
    have : b z v = b y v - (b y - b z) v := by simp
    rw [this]; exact norm_sub_le _ _
  have h2 : ‖(b y - b z) v‖ ≤ 1 / (2 * Kn) * ‖v‖ :=
    ((b y - b z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
  have h3 : ‖v‖ ≤ 2 * Kn * ‖b y v‖ := by
    have := hbd v
    have e1 : (Kn:ℝ) * (1 / (2 * Kn) * ‖v‖) = ‖v‖ / 2 := by field_simp
    nlinarith [norm_nonneg (b y v), norm_nonneg v]
  have := pow_le_pow_left₀ (norm_nonneg v) h3 2
  nlinarith

theorem exists_norm_sq_le_add_segment_integral_covariantDeriv (K' U : Set RealFourSpace) (hK' : IsCompact K') (hU : IsOpen U) (hK'U : K' ⊆ U)
    (hconv : Convex ℝ K') (e : Frame) (he : e.IsSmoothOn U) (Γ : Connection W) (hΓs : ContDiffOn ℝ ∞ Γ U)
    (hΓ : ∀ x ∈ U, ∀ i v, ⟪Γ x i v, v⟫ = 0) :
    ∃ L, 0 ≤ L ∧ ∀ ξ : RealFourSpace → W, ContDiffOn ℝ ∞ ξ U → ∀ x ∈ K', ∀ y ∈ K',
      Real.exp (-L) * ‖ξ x‖ ^ 2 ≤ ‖ξ y‖ ^ 2 + L * ∫ t in (0:ℝ)..1, ‖covariantDeriv e Γ ξ (y + t • (x - y))‖ ^ 2 := by
  obtain ⟨M0, hM0⟩ := hK'.exists_bound_of_continuousOn ((contDiffOn_coframe he).continuousOn.mono hK'U)
  set M := max M0 0
  set D := Metric.diam K'
  have hM : 0 ≤ M := le_max_right _ _
  have hD : 0 ≤ D := Metric.diam_nonneg
  refine ⟨4 * M * D, by positivity, fun ξ hξ x hx y hy => ?_⟩
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, y + t • (x - y) ∈ K' := fun t ht => hconv.add_smul_sub_mem hy hx ht
  refine exp_neg_mul_norm_sq_le_add_integral U hU ξ (hξ.of_le (by simp)) (fun z => ‖covariantDeriv e Γ ξ z‖ ^ 2)
    ((contDiffOn_covariantDeriv he hΓs hξ).continuousOn.norm.pow 2) (4 * M * D) (by positivity) x y
    (fun t ht => hK'U (hseg t ht)) (fun t ht => by positivity) (fun t ht => ?_)
  set z := y + t • (x - y)
  have hz : z ∈ K' := hseg t ht
  have hb := abs_inner_fderiv_le he (hK'U hz) Γ (hΓ z (hK'U hz)) ξ (x - y)
  have hco : ‖e.coframe z‖ ≤ M := (hM0 z hz).trans (le_max_left _ _)
  have hxy : ‖x - y‖ ≤ D := by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hK'.isBounded hx hy
  have hp : ‖e.coframe z‖ * ‖x - y‖ ≤ M * D := mul_le_mul hco hxy (norm_nonneg _) hM
  have hab : 2 * (‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖) ≤ ‖covariantDeriv e Γ ξ z‖ ^ 2 + ‖ξ z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖covariantDeriv e Γ ξ z‖ - ‖ξ z‖)]
  have hcx : 0 ≤ ‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖ := by positivity
  calc 2 * ⟪ξ z, fderiv ℝ ξ z (x - y)⟫ ≤ 2 * |⟪ξ z, fderiv ℝ ξ z (x - y)⟫| := by
        have := le_abs_self ⟪ξ z, fderiv ℝ ξ z (x - y)⟫; linarith
    _ ≤ 2 * (4 * (‖e.coframe z‖ * ‖x - y‖ * ‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖)) := by linarith
    _ = 4 * (‖e.coframe z‖ * ‖x - y‖) * (2 * (‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖)) := by ring
    _ ≤ 4 * (M * D) * (‖covariantDeriv e Γ ξ z‖ ^ 2 + ‖ξ z‖ ^ 2) := by
        apply mul_le_mul (by linarith) hab (by positivity) (by positivity)
    _ = _ := by ring

end MonopoleEquations.CovariantJetNormEstimates
