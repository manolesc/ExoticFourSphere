import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters

theorem continuous_smoothStepDown (a b : ℝ) : Continuous (smoothStepDown a b) :=
  Real.smoothTransition.continuous.comp (by fun_prop)

theorem continuous_unitBallBump : Continuous unitBallBump := (continuous_smoothStepDown 1 4).comp (by fun_prop)

theorem unitBallBump_nonneg (w : RealFourSpace) : 0 ≤ unitBallBump w := Real.smoothTransition.nonneg _

theorem unitBallBump_le_one (w : RealFourSpace) : unitBallBump w ≤ 1 := Real.smoothTransition.le_one _

theorem norm_lt_two_of_unitBallBump_ne_zero {w : RealFourSpace} (h : unitBallBump w ≠ 0) : ‖w‖ < 2 := by
  by_contra hw
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  have : 4 ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

theorem unitBallBump_eq_zero_of_two_le_norm {w : RealFourSpace} (h : 2 ≤ ‖w‖) : unitBallBump w = 0 := by
  by_contra h'; linarith [norm_lt_two_of_unitBallBump_ne_zero h']

theorem unitBallBump_zero : unitBallBump 0 = 1 := by
  unfold unitBallBump smoothStepDown
  exact Real.smoothTransition.one_of_one_le (by norm_num)

theorem unitBallBump_pos_of_norm_lt_two {w : RealFourSpace} (h : ‖w‖ < 2) : 0 < unitBallBump w := by
  unfold unitBallBump smoothStepDown
  refine Real.smoothTransition.pos_of_pos (div_pos ?_ (by norm_num))
  nlinarith [norm_nonneg w]

theorem unitBallBump_smul_le_of_le (w : RealFourSpace) {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') : unitBallBump (t' • w) ≤ unitBallBump (t • w) := by
  unfold unitBallBump smoothStepDown
  refine Real.smoothTransition.monotone ?_
  have : ‖t • w‖ ≤ ‖t' • w‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans h)]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

theorem tendsto_unitBallBump_inv_smul_atTop (w : RealFourSpace) : Tendsto (fun s : ℝ => unitBallBump (s⁻¹ • w)) atTop (𝓝 1) := by
  have : Tendsto (fun s : ℝ => s⁻¹ • w) atTop (𝓝 (0 : RealFourSpace)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
  have h2 := (continuous_unitBallBump.tendsto 0).comp this
  rw [unitBallBump_zero] at h2
  exact h2

theorem eventually_unitBallBump_smul_eq_zero {w : RealFourSpace} (hw : w ≠ 0) : ∀ᶠ t : ℝ in atTop, unitBallBump (t • w) = 0 := by
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
  filter_upwards [eventually_ge_atTop (2 / ‖w‖)] with t ht
  refine unitBallBump_eq_zero_of_two_le_norm ?_
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  rw [norm_smul, Real.norm_of_nonneg ht0]
  have := (div_le_iff₀ hp).1 ht
  linarith

theorem tendsto_integral_unitBallBump_inv_smul_mul {f : RealFourSpace → ℝ} (hf : Integrable f) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) :
    Tendsto (fun s : ℝ => ∫ u, unitBallBump (s⁻¹ • L (u - y)) * f u) atTop (𝓝 (∫ u, f u)) := by
  have : Tendsto (fun s : ℝ => ∫ u, unitBallBump (s⁻¹ • L (u - y)) * f u) atTop (𝓝 (∫ u, 1 * f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun s =>
        ((continuous_unitBallBump.comp (by fun_prop)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun u => ?_
      rw [norm_mul, Real.norm_of_nonneg (unitBallBump_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (unitBallBump_le_one _)
    · exact Eventually.of_forall fun u => (tendsto_unitBallBump_inv_smul_atTop _).mul_const _
  simpa using this

theorem tendsto_integral_unitBallBump_smul_mul_zero {f : RealFourSpace → ℝ} (hf : ∀ u, 0 ≤ f u) {L : RealFourSpace →L[ℝ] RealFourSpace} {κ : ℝ} (hκ : 0 < κ)
    (hL : ∀ v, κ * ‖v‖ ≤ ‖L v‖) (x0 : RealFourSpace) :
    Tendsto (fun t : ℝ => ∫ u, unitBallBump (t • L (u - x0)) * f u) atTop (𝓝 0) := by
  by_cases hex : ∃ t1 : ℝ, 0 ≤ t1 ∧ Integrable (fun u => unitBallBump (t1 • L (u - x0)) * f u)
  · obtain ⟨t1, ht1, hi⟩ := hex
    set h : RealFourSpace → ℝ := fun u => unitBallBump (t1 • L (u - x0)) * f u with hh
    have h0 : ∀ u, 0 ≤ h u := fun u => mul_nonneg (unitBallBump_nonneg _) (hf u)
    have key : Tendsto (fun t : ℝ => ∫ u, (ball x0 (2 / (κ * t))).indicator h u) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => ∫ u, (ball x0 (2 / (κ * t))).indicator h u) atTop
          (𝓝 (∫ _ : RealFourSpace, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence h ?_ ?_ hi ?_
        · exact Eventually.of_forall fun t => hi.aestronglyMeasurable.indicator measurableSet_ball
        · refine Eventually.of_forall fun t => Eventually.of_forall fun u => ?_
          rw [Real.norm_of_nonneg (indicator_nonneg (fun u _ => h0 u) u)]
          exact indicator_le_self' (fun u _ => h0 u) u
        · filter_upwards [compl_mem_ae_iff.2 (measure_singleton x0)] with u hu
          have hu' : 0 < dist u x0 := dist_pos.2 hu
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (2 / (κ * dist u x0))] with t ht
          have htp : 0 < t := lt_trans (by positivity) ht
          rw [indicator_of_notMem]
          rw [mem_ball, not_lt, div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at ht
          nlinarith
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key ?_ ?_
    · exact Eventually.of_forall fun t => integral_nonneg fun u => mul_nonneg (unitBallBump_nonneg _) (hf u)
    · filter_upwards [eventually_ge_atTop (max t1 1)] with t ht
      have htp : 0 < t := lt_of_lt_of_le one_pos (le_of_max_le_right ht)
      refine integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (unitBallBump_nonneg _) (hf u))
        (hi.indicator measurableSet_ball) (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ ball x0 (2 / (κ * t))
      · rw [indicator_of_mem hu]
        exact mul_le_mul_of_nonneg_right (unitBallBump_smul_le_of_le _ ht1 (le_of_max_le_left ht)) (hf u)
      · rw [indicator_of_notMem hu]
        rw [mem_ball, not_lt, div_le_iff₀ (by positivity), dist_eq_norm] at hu
        have : 2 ≤ ‖t • L (u - x0)‖ := by
          rw [norm_smul, Real.norm_of_nonneg htp.le]
          nlinarith [hL (u - x0)]
        show unitBallBump (t • L (u - x0)) * f u ≤ 0
        rw [unitBallBump_eq_zero_of_two_le_norm this, zero_mul]
  · push Not at hex
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [integral_undef (hex t ht)]

theorem tendsto_sum_mul_unitBallBump_smul {ι : Type} [Fintype ι] (m : ι → ℝ) (a : ι → RealFourSpace) {L : RealFourSpace →L[ℝ] RealFourSpace} {κ : ℝ}
    (hκ : 0 < κ) (hL : ∀ v, κ * ‖v‖ ≤ ‖L v‖) (x0 : RealFourSpace) :
    Tendsto (fun t : ℝ => ∑ c, m c * unitBallBump (t • L (a c - x0))) atTop
      (𝓝 (∑ c, if a c = x0 then m c else 0)) := by
  refine tendsto_finsetSum _ fun c _ => ?_
  by_cases h : a c = x0
  · simp only [h, if_true, sub_self, map_zero, smul_zero, unitBallBump_zero, mul_one]
    exact tendsto_const_nhds
  · rw [if_neg h]
    have hv : L (a c - x0) ≠ 0 := fun h0 => by
      have := hL (a c - x0)
      rw [h0, norm_zero] at this
      exact h (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
        (nonpos_of_mul_nonpos_right this hκ) (norm_nonneg _))))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_unitBallBump_smul_eq_zero hv] with t ht
    rw [ht, mul_zero]

theorem tendsto_sum_mul_unitBallBump_smul_inv_atTop {ι : Type} [Fintype ι] (m : ι → ℝ) (a : ι → RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) :
    Tendsto (fun s : ℝ => ∑ c, m c * unitBallBump (s⁻¹ • L (a c - y))) atTop (𝓝 (∑ c, m c)) := by
  refine tendsto_finsetSum _ fun c _ => ?_
  simpa using (tendsto_unitBallBump_inv_smul_atTop (L (a c - y))).const_mul (m c)

section
variable {n : ℕ} {par : Fin n → Option (Fin n)}
open Relation

abbrev IsDescendant (par : Fin n → Option (Fin n)) (w v : Fin n) : Prop :=
  ReflTransGen (fun a b => par a = some b) w v

theorem le_of_isDescendant (h : ∀ v u, par v = some u → u < v) {w v : Fin n} (hb : IsDescendant par w v) : v ≤ w := by
  induction hb with
  | refl => exact le_rfl
  | tail _ hc ih => exact (h _ _ hc).le.trans ih

theorem eq_or_exists_parent_of_isDescendant {w v : Fin n} (hb : IsDescendant par w v) : w = v ∨ ∃ m, par m = some v ∧ IsDescendant par w m := by
  rcases hb.cases_tail with h | ⟨m, h1, h2⟩
  · exact .inl h.symm
  · exact .inr ⟨m, h2, h1⟩

theorem isDescendant_or_isDescendant_of_common {w a b : Fin n} (ha : IsDescendant par w a) (hb : IsDescendant par w b) : IsDescendant par a b ∨ IsDescendant par b a :=
  ReflTransGen.total_of_right_unique
    (fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)) ha hb

theorem eq_of_isDescendant_of_parent_eq (h : ∀ v u, par v = some u → u < v) {w a b v : Fin n} (ha : IsDescendant par w a)
    (hb : IsDescendant par w b) (pa : par a = some v) (pb : par b = some v) : a = b := by
  have key : ∀ a b, par a = some v → par b = some v → IsDescendant par a b → a = b := by
    intro a b pa pb hab
    rcases hab.cases_head with e | ⟨c, hc, hcb⟩
    · exact e
    · have : c = v := Option.some.inj (hc.symm.trans pa)
      subst this
      exact absurd (le_of_isDescendant h hcb) (not_le.2 (h _ _ pb))
  rcases isDescendant_or_isDescendant_of_common ha hb with h1 | h1
  · exact key _ _ pa pb h1
  · exact (key _ _ pb pa h1).symm

open Classical in
def subtreeMass (par : Fin n → Option (Fin n)) (μ : Fin n → ℝ) (c : Fin n) : ℝ :=
  ∑ w, if IsDescendant par w c then μ w else 0

theorem subtreeMass_eq_add_sum_children (h : ∀ v u, par v = some u → u < v) (μ : Fin n → ℝ) (c : Fin n) :
    subtreeMass par μ c = μ c + ∑ k, (if par k = some c then subtreeMass par μ k else 0) := by
  classical
  have e1 : ∑ k, (if par k = some c then subtreeMass par μ k else 0) =
      ∑ w, ∑ k, if par k = some c ∧ IsDescendant par w k then μ w else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : par k = some c
    · simp only [hk, true_and, if_true, subtreeMass]
    · simp [hk]
  have e2 : μ c = ∑ w, if w = c then μ w else 0 := by simp
  rw [e1, e2, ← Finset.sum_add_distrib, subtreeMass]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hex : ∃ k, par k = some c ∧ IsDescendant par w k
  · obtain ⟨k, hk, hw⟩ := hex
    have hne : w ≠ c := by
      rintro rfl
      exact absurd (le_of_isDescendant h hw) (not_le.2 (h _ _ hk))
    rw [if_pos (hw.tail hk), Finset.sum_eq_single k, if_neg hne, if_pos ⟨hk, hw⟩, zero_add]
    · intro b _ hb
      exact if_neg fun hh => hb (eq_of_isDescendant_of_parent_eq h hh.2 hw hh.1 hk)
    · simp
  · rw [Finset.sum_eq_zero fun k _ => if_neg fun hh => hex ⟨k, hh⟩, add_zero]
    by_cases e : w = c
    · subst e; simp [ReflTransGen.refl]
    · rw [if_neg e, if_neg]
      intro hb
      rcases eq_or_exists_parent_of_isDescendant hb with e' | ⟨m, hm, hwm⟩
      · exact e e'
      · exact hex ⟨m, hm, hwm⟩

theorem exists_isDescendant_le_of_le_or_branching (h : ∀ v u, par v = some u → u < v) {μ : Fin n → ℝ} {ε : ℝ}
    (hs : ∀ v, ε ≤ μ v ∨ ∃ c c', c ≠ c' ∧ par c = some v ∧ par c' = some v) (v : Fin n) :
    ∃ w, IsDescendant par w v ∧ ε ≤ μ w := by
  induction v using WellFoundedGT.induction with
  | ind v ih =>
    rcases hs v with h1 | ⟨c, _, _, hc, _⟩
    · exact ⟨v, .refl, h1⟩
    · obtain ⟨w, hw, hε⟩ := ih c (h _ _ hc)
      exact ⟨w, hw.tail hc, hε⟩

theorem le_subtreeMass_of_le_or_branching (h : ∀ v u, par v = some u → u < v) {μ : Fin n → ℝ} (hμ : ∀ v, 0 ≤ μ v) {ε : ℝ}
    (hs : ∀ v, ε ≤ μ v ∨ ∃ c c', c ≠ c' ∧ par c = some v ∧ par c' = some v) (v : Fin n) :
    ε ≤ subtreeMass par μ v := by
  classical
  obtain ⟨w, hw, hε⟩ := exists_isDescendant_le_of_le_or_branching h hs v
  refine hε.trans ?_
  have := Finset.single_le_sum (f := fun x => if IsDescendant par x v then μ x else 0)
    (fun x _ => by split_ifs; exacts [hμ x, le_rfl]) (Finset.mem_univ w)
  simp only [hw, if_true] at this
  unfold subtreeMass
  convert this
end

end ChartTreeParameters
end MonopoleEquations
