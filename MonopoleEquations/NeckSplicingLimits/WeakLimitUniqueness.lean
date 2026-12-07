import MonopoleEquations.NeckSplicingLimits.AffineChartForest
import Mathlib
open scoped Topology ContDiff
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShrinkingTentFunction

def tent (k : ℕ) (w x : RealFourSpace) : ℝ := max 0 (1 - ((k : ℝ) + 1) * ‖x - w‖)

lemma continuous_tent (k : ℕ) (w : RealFourSpace) : Continuous (tent k w) := by
  unfold tent; fun_prop

lemma tent_eq_zero_of_one_le_mul_norm_sub (k : ℕ) (w x : RealFourSpace) (hx : 1 ≤ ((k : ℝ) + 1) * ‖x - w‖) : tent k w x = 0 := by
  unfold tent; exact max_eq_left (by linarith)

lemma tent_eq_zero_of_not_mem_closedBall (k : ℕ) (w x : RealFourSpace) (hx : x ∉ closedBall w 1) : tent k w x = 0 := by
  apply tent_eq_zero_of_one_le_mul_norm_sub
  have h1 : 1 < ‖x - w‖ := by simpa [dist_eq_norm] using hx
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma hasCompactSupport_tent (k : ℕ) (w : RealFourSpace) : HasCompactSupport (tent k w) :=
  HasCompactSupport.intro (isCompact_closedBall w 1) (fun x hx => tent_eq_zero_of_not_mem_closedBall k w x hx)

lemma tent_self (k : ℕ) (w : RealFourSpace) : tent k w w = 1 := by simp [tent]

lemma tent_nonneg (k : ℕ) (w x : RealFourSpace) : 0 ≤ tent k w x := le_max_left _ _

lemma tent_le_one (k : ℕ) (w x : RealFourSpace) : tent k w x ≤ 1 := by
  unfold tent
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : 0 ≤ ((k : ℝ) + 1) * ‖x - w‖ := by positivity
  exact max_le zero_le_one (by linarith)

lemma eventually_tent_eq_zero_of_ne (w x : RealFourSpace) (hx : x ≠ w) : ∀ᶠ k : ℕ in atTop, tent k w x = 0 := by
  have hp : 0 < ‖x - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖x - w‖)
  filter_upwards [eventually_ge_atTop N] with k hk
  apply tent_eq_zero_of_one_le_mul_norm_sub
  have h1 : 1 < (N : ℝ) * ‖x - w‖ := (div_lt_iff₀ hp).1 hN
  have h2 : (N : ℝ) ≤ k := Nat.cast_le.2 hk
  nlinarith

lemma tendsto_tent (w v : RealFourSpace) :
    Tendsto (fun k => tent k w v) atTop (𝓝 (if v = w then 1 else 0)) := by
  by_cases h : v = w
  · subst h; simp [tent_self]
  · rw [if_neg h]
    exact tendsto_const_nhds.congr' ((eventually_tent_eq_zero_of_ne w v h).mono fun k hk => hk.symm)

lemma tendsto_integral_tent_mul_zero {g : RealFourSpace → ℝ} (hg : Continuous g) (w : RealFourSpace) :
    Tendsto (fun k => ∫ y, tent k w y * g y) atTop (𝓝 0) := by
  have hb : Integrable ((closedBall w 1).indicator fun y => |g y|) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (hg.abs.continuousOn.integrableOn_compact (isCompact_closedBall w 1))
  have := tendsto_integral_of_dominated_convergence
    (F := fun (k : ℕ) y => tent k w y * g y) (f := fun _ => (0 : ℝ)) (μ := volume) _
    (fun k => ((continuous_tent k w).mul hg).aestronglyMeasurable) hb
    (fun k => Eventually.of_forall fun y => by
      by_cases hy : y ∈ closedBall w 1
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nonneg k w y)]
        exact mul_le_of_le_one_left (abs_nonneg _) (tent_le_one k w y)
      · rw [indicator_of_notMem hy, tent_eq_zero_of_not_mem_closedBall k w y hy]; simp)
    (by
      have h0 : ∀ᵐ y : RealFourSpace, y ≠ w := by
        simp [ae_iff, measure_singleton]
      filter_upwards [h0] with y hy
      exact tendsto_const_nhds.congr' ((eventually_tent_eq_zero_of_ne w y hy).mono fun k hk => by simp [hk]))
  simpa using this

lemma tendsto_sum_mul_tent (K : Finset RealFourSpace) (m : RealFourSpace → ℝ) (w : RealFourSpace) :
    Tendsto (fun k => ∑ v ∈ K, m v * tent k w v) atTop (𝓝 (if w ∈ K then m w else 0)) := by
  have h := tendsto_finsetSum K (fun v _ => (tendsto_tent w v).const_mul (m v))
  simpa [Finset.sum_ite_eq'] using h

end ShrinkingTentFunction
open ShrinkingTentFunction

theorem weakLimitUnique : WeakLimitUnique := by
  intro ι l _ u f f' K K' m m' hf hf' hm hm' h h'
  have key : ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ y, φ y * f y) + ∑ w ∈ K, m w * φ w = (∫ y, φ y * f' y) + ∑ w ∈ K', m' w * φ w :=
    fun φ c s => tendsto_nhds_unique (h φ c s) (h' φ c s)
  have M : ∀ w, (if w ∈ K then m w else 0) = (if w ∈ K' then m' w else 0) := by
    intro w
    have t1 := (tendsto_integral_tent_mul_zero hf w).add (tendsto_sum_mul_tent K m w)
    have t2 := (tendsto_integral_tent_mul_zero hf' w).add (tendsto_sum_mul_tent K' m' w)
    have e : (fun k => (∫ y, tent k w y * f y) + ∑ v ∈ K, m v * tent k w v) =
        fun k => (∫ y, tent k w y * f' y) + ∑ v ∈ K', m' v * tent k w v :=
      funext fun k => key _ (continuous_tent k w) (hasCompactSupport_tent k w)
    rw [e] at t1
    simpa using tendsto_nhds_unique t1 t2
  have hKK : K = K' := by
    ext w
    constructor
    · intro hw
      by_contra hw'
      have := M w
      rw [if_pos hw, if_neg hw'] at this
      exact hm w hw this
    · intro hw'
      by_contra hw
      have := M w
      rw [if_neg hw, if_pos hw'] at this
      exact hm' w hw' this.symm
  have hmm : ∀ w ∈ K, m w = m' w := by
    intro w hw
    have := M w
    rwa [if_pos hw, if_pos (hKK ▸ hw)] at this
  refine ⟨?_, hKK, hmm⟩
  have hint : ∀ φ : RealFourSpace → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • f x = ∫ x, φ x • f' x := by
    intro φ c s
    have k := key φ c.continuous s
    have hs : ∑ w ∈ K', m' w * φ w = ∑ w ∈ K, m w * φ w := by
      subst hKK
      exact Finset.sum_congr rfl fun w hw => by rw [hmm w hw]
    rw [hs] at k
    simpa [smul_eq_mul] using add_right_cancel k
  have hae := ae_eq_of_integral_contDiff_smul_eq (μ := (volume : Measure RealFourSpace))
    hf.locallyIntegrable hf'.locallyIntegrable hint
  exact (Continuous.ae_eq_iff_eq volume hf hf').1 hae

instance instFactWeakLimitUnique : Fact WeakLimitUnique := ⟨weakLimitUnique⟩

end MonopoleEquations
