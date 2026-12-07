import MonopoleEquations.CuspNeckDensities.LatticeBumpSum
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.LatticeLogPoleBumps
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

variable {ψ : ℝ → ℝ} {R : ℝ}

lemma isSmoothNear_logPoleBump_of_ne_zero (hψ : IsSmoothConvexRamp ψ) (R : ℝ) {z : ℂ} (hz : z ≠ 0) : IsSmoothNear (logPoleBump ψ R) z :=
  (eventually_ne_nhds hz).mono fun _ hy => contDiffAt_logPoleBump hψ R hy

lemma traceSecondDeriv_logPoleBump_nonneg_and_pos (hL : TraceSecondDerivRules) (hψ : IsSmoothConvexRamp ψ) (R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    0 ≤ traceSecondDeriv (logPoleBump ψ R) z ∧ (‖z‖ < R → 0 < traceSecondDeriv (logPoleBump ψ R) z) := by
  have hlog := hL.traceSecondDeriv_log_norm (h := id) (z := z) analyticAt_id hz
  set F : ℝ → ℝ := fun t => ψ (Real.log R - t) with hFdef
  have hF : IsSmoothNear F (Real.log ‖id z‖) :=
    Filter.Eventually.of_forall fun _ => (hψ.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffAt
  have hc := hL.traceSecondDeriv_comp hlog.1 hF
  have e : logPoleBump ψ R = fun y => F (Real.log ‖id y‖) := rfl
  have dF : deriv F = fun t => -deriv ψ (Real.log R - t) := funext fun t => deriv_comp_const_sub ψ (Real.log R) t
  have ddF : ∀ t, deriv (deriv F) t = deriv (deriv ψ) (Real.log R - t) := by
    intro t
    rw [dF, show (fun t => -deriv ψ (Real.log R - t)) = -(fun t => deriv ψ (Real.log R - t)) from rfl,
      deriv.neg, deriv_comp_const_sub (deriv ψ) (Real.log R) t, neg_neg]
  have hne : ‖deriv id z / id z‖ ^ 2 > 0 := by
    have : deriv id z / id z ≠ 0 := by simp [hz]
    positivity
  rw [e, hc.1, hlog.2.1, hlog.2.2, ddF, mul_zero, zero_add]
  simp only [id]
  constructor
  · exact mul_nonneg (hψ.deriv_deriv_nonneg_and_pos_of_pos _).1 hne.le
  · intro hzR
    refine mul_pos ((hψ.deriv_deriv_nonneg_and_pos_of_pos _).2 ?_) hne
    have := Real.log_lt_log (norm_pos_iff.mpr hz) hzR
    linarith

lemma traceSecondDeriv_logPoleBump_eq_zero_of_lt_norm (hL : TraceSecondDerivRules) (hψ : IsSmoothConvexRamp ψ) (hR : 0 < R) {w : ℂ} (hw : R < ‖w‖) :
    traceSecondDeriv (logPoleBump ψ R) w = 0 := by
  have h : logPoleBump ψ R =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(continuous_norm.continuousAt (x := w)).eventually (lt_mem_nhds hw)] with y hy
    exact logPoleBump_eq_zero_of_le_norm hψ hR hy.le
  rw [(hL.traceSecondDeriv_congr_of_eventuallyEq h).1, hL.traceSecondDeriv_const]

lemma isSmoothNear_logPoleBump_add_const (hψ : IsSmoothConvexRamp ψ) (R : ℝ) (c : ℂ) {z : ℂ} (hz : z + c ≠ 0) :
    IsSmoothNear (fun y => logPoleBump ψ R (y + c)) z := by
  have hc : Continuous fun y : ℂ => y + c := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne hz] with y hy
  exact ContDiffAt.comp (g := logPoleBump ψ R) y (contDiffAt_logPoleBump hψ R hy) (contDiff_id.add contDiff_const).contDiffAt

lemma traceSecondDeriv_logPoleBump_add_const (hL : TraceSecondDerivRules) (hψ : IsSmoothConvexRamp ψ) (R : ℝ) (c : ℂ) {z : ℂ} (hz : z + c ≠ 0) :
    traceSecondDeriv (fun y => logPoleBump ψ R (y + c)) z = traceSecondDeriv (logPoleBump ψ R) (z + c) := by
  have ha : AnalyticAt ℂ (fun y : ℂ => y + c) z := analyticAt_id.add analyticAt_const
  have h := (hL.traceSecondDeriv_comp_analyticAt (u := logPoleBump ψ R) ha (isSmoothNear_logPoleBump_of_ne_zero hψ R hz)).1
  rw [h]
  have : deriv (fun y : ℂ => y + c) z = 1 := by simp
  rw [this, norm_one, one_pow, one_mul]

lemma logPoleBump_sub_sub_eq_add_neg_sub (ψ : ℝ → ℝ) (R : ℝ) (p L : ℂ) :
    (fun y => logPoleBump ψ R (y - p - L)) = fun y => logPoleBump ψ R (y + (-p - L)) := by
  funext y; congr 1; ring
lemma logPoleBump_add_sub_eq_add_sub (ψ : ℝ → ℝ) (R : ℝ) (p L : ℂ) :
    (fun y => logPoleBump ψ R (y + p - L)) = fun y => logPoleBump ψ R (y + (p - L)) := by
  funext y; congr 1; ring

lemma isSmoothNear_and_traceSecondDeriv_logPoleBump_pair (hL : TraceSecondDerivRules) (hψ : IsSmoothConvexRamp ψ) (R : ℝ) {p L z : ℂ} (h1 : z - p - L ≠ 0) (h2 : z + p - L ≠ 0) :
    IsSmoothNear (fun y => logPoleBump ψ R (y - p - L) + logPoleBump ψ R (y + p - L)) z ∧
    traceSecondDeriv (fun y => logPoleBump ψ R (y - p - L) + logPoleBump ψ R (y + p - L)) z =
      traceSecondDeriv (logPoleBump ψ R) (z - p - L) + traceSecondDeriv (logPoleBump ψ R) (z + p - L) := by
  have h1' : z + (-p - L) ≠ 0 := by rw [show z + (-p - L) = z - p - L by ring]; exact h1
  have h2' : z + (p - L) ≠ 0 := by rw [show z + (p - L) = z + p - L by ring]; exact h2
  have s1 : IsSmoothNear (fun y => logPoleBump ψ R (y - p - L)) z := by rw [logPoleBump_sub_sub_eq_add_neg_sub]; exact isSmoothNear_logPoleBump_add_const hψ R _ h1'
  have s2 : IsSmoothNear (fun y => logPoleBump ψ R (y + p - L)) z := by rw [logPoleBump_add_sub_eq_add_sub]; exact isSmoothNear_logPoleBump_add_const hψ R _ h2'
  refine ⟨?_, ?_⟩
  · filter_upwards [s1, s2] with y hy1 hy2
    exact hy1.add hy2
  · rw [(hL.traceSecondDeriv_add_sub s1 s2).1, logPoleBump_sub_sub_eq_add_neg_sub, logPoleBump_add_sub_eq_add_sub, traceSecondDeriv_logPoleBump_add_const hL hψ R _ h1', traceSecondDeriv_logPoleBump_add_const hL hψ R _ h2']
    congr 2 <;> ring

lemma traceSecondDeriv_latticeBumpSum_nonneg_and_ge_term (hL : TraceSecondDerivRules) (hψ : IsSmoothConvexRamp ψ) (hR : 0 < R) {e₁ e₂ p z : ℂ} (hz : (e₁, e₂, p, z) ∈ latticeBumpSumDomain) :
    0 ≤ traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z ∧
      (∀ m, traceSecondDeriv (logPoleBump ψ R) (z - p - latticePoint e₁ e₂ m) ≤ traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z ∧
        traceSecondDeriv (logPoleBump ψ R) (z + p - latticePoint e₁ e₂ m) ≤ traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z) := by
  obtain ⟨h₀, hm₀⟩ := hz
  have hne1 : ∀ m, z - p - latticePoint e₁ e₂ m ≠ 0 := fun m => sub_ne_zero.mpr (hm₀ m).1
  have hne2 : ∀ m, z + p - latticePoint e₁ e₂ m ≠ 0 := fun m => sub_ne_zero.mpr (hm₀ m).2
  obtain ⟨U, hU, N, hN⟩ := exists_nhds_le_norm_sub_latticePoint_of_not_mem_squareBox (e₁, e₂, p, z) h₀ (R + 1)
  have hι : Continuous fun y : ℂ => ((e₁, e₂, p, y) : ℂ × ℂ × ℂ × ℂ) := by fun_prop
  have hU' : ∀ᶠ y in 𝓝 z, ((e₁, e₂, p, y) : ℂ × ℂ × ℂ × ℂ) ∈ U := hι.continuousAt.preimage_mem_nhds hU
  have heq : latticeBumpSum ψ R e₁ e₂ p =ᶠ[𝓝 z] fun y => ∑ m ∈ squareBox N,
      (logPoleBump ψ R (y - p - latticePoint e₁ e₂ m) + logPoleBump ψ R (y + p - latticePoint e₁ e₂ m)) := by
    filter_upwards [hU'] with y hy
    rw [latticeBumpSum_eq_finset_sum_of_le_norm hψ hR (squareBox N) (squareBox N) (fun m hm => by linarith [(hN _ hy m hm).1])
      (fun m hm => by linarith [(hN _ hy m hm).2]), Finset.sum_add_distrib]
  have hsum : traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z = ∑ m ∈ squareBox N,
      (traceSecondDeriv (logPoleBump ψ R) (z - p - latticePoint e₁ e₂ m) + traceSecondDeriv (logPoleBump ψ R) (z + p - latticePoint e₁ e₂ m)) := by
    rw [(hL.traceSecondDeriv_congr_of_eventuallyEq heq).1, hL.traceSecondDeriv_sum (squareBox N) (fun m _ => (isSmoothNear_and_traceSecondDeriv_logPoleBump_pair hL hψ R (hne1 m) (hne2 m)).1)]
    exact Finset.sum_congr rfl fun m _ => (isSmoothNear_and_traceSecondDeriv_logPoleBump_pair hL hψ R (hne1 m) (hne2 m)).2
  have hterm : ∀ m, 0 ≤ traceSecondDeriv (logPoleBump ψ R) (z - p - latticePoint e₁ e₂ m) + traceSecondDeriv (logPoleBump ψ R) (z + p - latticePoint e₁ e₂ m) :=
    fun m => add_nonneg (traceSecondDeriv_logPoleBump_nonneg_and_pos hL hψ R (hne1 m)).1 (traceSecondDeriv_logPoleBump_nonneg_and_pos hL hψ R (hne2 m)).1
  have hnn : 0 ≤ traceSecondDeriv (latticeBumpSum ψ R e₁ e₂ p) z := by rw [hsum]; exact Finset.sum_nonneg fun m _ => hterm m
  refine ⟨hnn, fun m => ?_⟩
  by_cases hm : m ∈ squareBox N
  · have hle := Finset.single_le_sum (fun m _ => hterm m) hm
    rw [← hsum] at hle
    exact ⟨le_trans (le_add_of_nonneg_right (traceSecondDeriv_logPoleBump_nonneg_and_pos hL hψ R (hne2 m)).1) hle,
      le_trans (le_add_of_nonneg_left (traceSecondDeriv_logPoleBump_nonneg_and_pos hL hψ R (hne1 m)).1) hle⟩
  · have := hN (e₁, e₂, p, z) (mem_of_mem_nhds hU) m hm
    rw [traceSecondDeriv_logPoleBump_eq_zero_of_lt_norm hL hψ hR (by linarith [this.1]), traceSecondDeriv_logPoleBump_eq_zero_of_lt_norm hL hψ hR (by linarith [this.2])]
    exact ⟨hnn, hnn⟩

end MonopoleEquations.LatticeLogPoleBumps
