import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace RescaledCutoffDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma iteratedFDerivNorm_comp_smul_le (F : ℂ → A) (c : ℝ) (hc : c ≠ 0) (j : ℕ) (z : ℂ) :
    iteratedFDerivNorm j (fun x => F (c • x)) z ≤ |c| ^ j * iteratedFDerivNorm j F (c • z) := by
  let g : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ c hc).toContinuousLinearEquiv
  have hgx : ∀ x, g x = c • x := fun x => rfl
  have key := g.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (Set.mem_univ (g z)) j
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at key
  have hcomp : (F ∘ g) = fun x => F (c • x) := rfl
  rw [hcomp] at key
  simp only [iteratedFDerivNorm]
  rw [key]
  have hgn : ‖(g : ℂ →L[ℝ] ℂ)‖ ≤ |c| :=
    ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) (fun x => by
      rw [ContinuousLinearEquiv.coe_coe, hgx, norm_smul, Real.norm_eq_abs])
  calc _ ≤ ‖iteratedFDeriv ℝ j F (g z)‖ * ∏ _i : Fin j, ‖(g : ℂ →L[ℝ] ℂ)‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j F (g z)‖ * |c| ^ j := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr
    _ = _ := by rw [hgx, mul_comm]

def cutoffBump : ContDiffBump (0 : ℂ) := ⟨5 / 4, 7 / 4, by norm_num, by norm_num⟩

def rescaledCutoff (ρ : ℝ) (f : ℂ → A) (z : ℂ) : A := cutoffBump z • f (ρ • z)

lemma contDiffOn_rescaledCutoff (ρ : ℝ) (f : ℂ → A) (hρ : 0 < ρ) (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ))) :
    ContDiffOn ℝ ∞ (rescaledCutoff ρ f) puncturedPlane := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases h2 : ‖z‖ < 2
  · have hz0 : z ≠ 0 := by simpa [puncturedPlane] using hz
    have hmem : ρ • z ∈ puncturedDisc (2 * ρ) := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]; nlinarith [norm_nonneg z]
      · simpa using smul_ne_zero hρ.ne' hz0
    have hopen : IsOpen (puncturedDisc (2 * ρ)) := isOpen_ball.sdiff isClosed_singleton
    have hfa : ContDiffAt ℝ ∞ f (ρ • z) := hf.contDiffAt (hopen.mem_nhds hmem)
    have hc : ContDiffAt ℝ ∞ (fun x : ℂ => f (ρ • x)) z := hfa.comp z (contDiffAt_id.const_smul ρ)
    exact (cutoffBump.contDiff.contDiffAt).smul hc
  · have hev : rescaledCutoff ρ f =ᶠ[𝓝 z] fun _ => (0 : A) := by
      have hO : IsOpen {x : ℂ | 7 / 4 < ‖x‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hO.mem_nhds (show 7 / 4 < ‖z‖ by linarith [not_lt.1 h2])] with x hx
      have : cutoffBump x = 0 := cutoffBump.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hx)
      simp [rescaledCutoff, this]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma iteratedFDerivNorm_rescaledCutoff_eq (ρ : ℝ) (f : ℂ → A) (j : ℕ) (z : ℂ) (hz : ‖z‖ < 5 / 4) :
    iteratedFDerivNorm j (rescaledCutoff ρ f) z = iteratedFDerivNorm j (fun x => f (ρ • x)) z := by
  have hev : rescaledCutoff ρ f =ᶠ[𝓝 z] fun x => f (ρ • x) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with x hx
    have : cutoffBump x = 1 :=
      cutoffBump.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact (mem_ball_zero_iff.1 hx).le)
    simp [rescaledCutoff, this]
  simp only [iteratedFDerivNorm]; rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]

lemma apply_exp_eq_rescaledCutoff (ρ : ℝ) (f : ℂ → A) (hρ : 0 < ρ) (v : ℂ) (hv : v.re < Real.log ρ + Real.log (5 / 4)) :
    f (Complex.exp v) = rescaledCutoff ρ f (Complex.exp (v - Real.log ρ)) := by
  have hρc : Complex.exp (Real.log ρ : ℂ) = ρ := by rw [← Complex.ofReal_exp, Real.exp_log hρ]
  have hn : ‖Complex.exp (v - Real.log ρ)‖ < 5 / 4 := by
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    calc Real.exp (v.re - Real.log ρ) < Real.exp (Real.log (5 / 4)) := Real.exp_lt_exp.2 (by linarith)
      _ = 5 / 4 := Real.exp_log (by norm_num)
  have hb : cutoffBump (Complex.exp (v - Real.log ρ)) = 1 :=
    cutoffBump.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hn.le)
  simp only [rescaledCutoff, hb, one_smul]
  congr 1
  have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  rw [Complex.exp_sub, hρc, Complex.real_smul]; field_simp

lemma iteratedFDerivNorm_comp_exp_eq_rescaledCutoff (ρ : ℝ) (f : ℂ → A) (hρ : 0 < ρ) (j : ℕ) (w : ℂ) (hw : w.re ≤ Real.log ρ) :
    iteratedFDerivNorm j (fun v => f (Complex.exp v)) w = iteratedFDerivNorm j (fun v => rescaledCutoff ρ f (Complex.exp v)) (w - Real.log ρ) := by
  have hlog : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hev : (fun v => f (Complex.exp v)) =ᶠ[𝓝 w]
      fun v => (fun u => rescaledCutoff ρ f (Complex.exp u)) (v - Real.log ρ) := by
    have hO : IsOpen {v : ℂ | v.re < Real.log ρ + Real.log (5 / 4)} :=
      isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hO.mem_nhds (show w.re < Real.log ρ + Real.log (5 / 4) by linarith)] with v hv
    exact apply_exp_eq_rescaledCutoff ρ f hρ v hv
  simp only [iteratedFDerivNorm]
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact congrArg norm (iteratedFDeriv_comp_sub (f := fun u => rescaledCutoff ρ f (Complex.exp u)) j _ w)

lemma iteratedFDerivNorm_rescaledCutoff_comp_exp_eq (ρ : ℝ) (f : ℂ → A) (hρ : 0 < ρ) (j : ℕ) (w : ℂ) (hw : w.re ≤ 0) :
    iteratedFDerivNorm j (fun v => rescaledCutoff ρ f (Complex.exp v)) w = iteratedFDerivNorm j (fun v => f (Complex.exp v)) (w + Real.log ρ) := by
  have hlog : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hev : (fun v => rescaledCutoff ρ f (Complex.exp v)) =ᶠ[𝓝 w]
      fun v => (fun u => f (Complex.exp u)) (v + Real.log ρ) := by
    have hO : IsOpen {v : ℂ | v.re < Real.log (5 / 4)} :=
      isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hO.mem_nhds (show w.re < Real.log (5 / 4) by linarith)] with v hv
    have := apply_exp_eq_rescaledCutoff ρ f hρ (v + Real.log ρ) (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
    rw [add_sub_cancel_right] at this
    exact this.symm
  simp only [iteratedFDerivNorm]
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact congrArg norm (iteratedFDeriv_comp_add_right (f := fun u => f (Complex.exp u)) j _ w)

def cumulativeAbsSum (D : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), |D i|

lemma cumulativeAbsSum_monotone (D : ℕ → ℝ) : Monotone (cumulativeAbsSum D) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.2 (by omega)
  · intro _ _ _; exact abs_nonneg _

lemma le_cumulativeAbsSum (D : ℕ → ℝ) (j : ℕ) : D j ≤ cumulativeAbsSum D j :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_self j)))

end RescaledCutoffDerivBounds
end MonopoleEquations
