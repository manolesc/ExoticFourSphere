import MonopoleEquations.CollarDepthCharts.BoundedGeometryChartProperties
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DeformationSchedule
open MonopoleEquations.BubbleGluing

lemma smoothStep_nonneg (x : ℝ) : 0 ≤ smoothStep x := Real.smoothTransition.nonneg x
lemma smoothStep_le_one (x : ℝ) : smoothStep x ≤ 1 := Real.smoothTransition.le_one x
lemma smoothStep_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
lemma contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff

lemma staggeredStep_eq_zero_of_le {i s : ℝ} (h : 6 * s ≤ i - 1) : staggeredStep i s = 0 := smoothStep_eq_zero_of_nonpos (by linarith)
lemma staggeredStep_eq_one_of_le {i s : ℝ} (h : i ≤ 6 * s) : staggeredStep i s = 1 := smoothStep_eq_one_of_one_le (by linarith)
lemma staggeredStep_nonneg (i s : ℝ) : 0 ≤ staggeredStep i s := smoothStep_nonneg _
lemma staggeredStep_le_one (i s : ℝ) : staggeredStep i s ≤ 1 := smoothStep_le_one _
lemma contDiff_staggeredStep (i : ℝ) : ContDiff ℝ ∞ (staggeredStep i) := by
  show ContDiff ℝ ∞ (fun s => smoothStep (6 * s - i + 1))
  exact contDiff_smoothStep.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const)

variable (a : DeformationData)

lemma foldValue_eq (s : ℝ) : a.foldValue s = a.deformationTime + (a.intermediateDeformationTime - a.deformationTime) * staggeredStep 2 s + (a.deformationTime + 1 - a.intermediateDeformationTime) * staggeredStep 5 s := by
  simp only [DeformationData.foldValue, DeformationData.deformationSchedule]; ring

lemma contDiff_deformationSchedule : ContDiff ℝ ∞ a.deformationSchedule := by
  show ContDiff ℝ ∞ (fun s => a.deformationTime * staggeredStep 1 s + (a.intermediateDeformationTime - a.deformationTime) * staggeredStep 2 s + (a.deformationTime + 1 - a.intermediateDeformationTime) * staggeredStep 5 s)
  exact ((contDiff_const.mul (contDiff_staggeredStep 1)).add (contDiff_const.mul (contDiff_staggeredStep 2))).add
    (contDiff_const.mul (contDiff_staggeredStep 5))

lemma contDiff_foldValue : ContDiff ℝ ∞ a.foldValue := by
  show ContDiff ℝ ∞ (fun s => a.deformationSchedule s + a.deformationTime * (1 - staggeredStep 1 s))
  exact (contDiff_deformationSchedule a).add (contDiff_const.mul (contDiff_const.sub (contDiff_staggeredStep 1)))

lemma contDiff_widthParameter : ContDiff ℝ ∞ DeformationData.widthParameter := by
  show ContDiff ℝ ∞ (fun s => 1 - staggeredStep 3 s - staggeredStep 4 s)
  exact (contDiff_const.sub (contDiff_staggeredStep 3)).sub (contDiff_staggeredStep 4)

lemma contDiff_lowerScaleCutoff : ContDiff ℝ ∞ a.lowerScaleCutoff := by
  show ContDiff ℝ ∞ (fun t => smoothStep (t / a.depth ^ (1 / 5 : ℝ) - 1))
  exact contDiff_smoothStep.comp ((contDiff_id.div_const _).sub contDiff_const)

lemma upperScaleCutoff_eq_zero (hL : 1 ≤ a.depth) {t : ℝ} (ht : |t| ≤ a.depth ^ 3) : a.upperScaleCutoff t = 0 := by
  have hL3 : 0 < a.depth ^ 3 := by positivity
  unfold DeformationData.upperScaleCutoff
  apply smoothStep_eq_zero_of_nonpos
  have h1 : Real.log (t / a.depth ^ 3) ≤ 0 := by
    rw [← Real.log_abs]
    apply Real.log_nonpos (abs_nonneg _)
    rw [abs_div, abs_of_pos hL3]
    exact div_le_one_of_le₀ ht hL3.le
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg hL)

lemma contDiff_upperScaleCutoff (hL : 1 < a.depth) : ContDiff ℝ ∞ a.upperScaleCutoff := by
  have hL0 : (0 : ℝ) < a.depth := by linarith
  have hL3 : 0 < a.depth ^ 3 := by positivity
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have : a.upperScaleCutoff =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hL3] with u hu
      apply upperScaleCutoff_eq_zero a hL.le
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      exact hu.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℝ => Real.log (u / a.depth ^ 3)) t :=
      (Real.contDiffAt_log.2 (div_ne_zero ht hL3.ne')).comp t (contDiffAt_id.div_const _)
    show ContDiffAt ℝ ∞ (fun u => smoothStep (2 * Real.log (u / a.depth ^ 3) / Real.log a.depth)) t
    exact contDiff_smoothStep.contDiffAt.comp t ((contDiffAt_const.mul h1).div_const _)

lemma contDiff_schedule_uncurry (hL : 1 < a.depth) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => a.schedule z.1 z.2) := by
  show ContDiff ℝ ∞ (fun z : ℝ × ℝ => a.deformationSchedule z.1 * a.lowerScaleCutoff z.2 + a.deformationTime * (1 - staggeredStep 1 z.1) * a.upperScaleCutoff z.2)
  exact (((contDiff_deformationSchedule a).comp contDiff_fst).mul ((contDiff_lowerScaleCutoff a).comp contDiff_snd)).add
    ((contDiff_const.mul (contDiff_const.sub ((contDiff_staggeredStep 1).comp contDiff_fst))).mul
      ((contDiff_upperScaleCutoff a hL).comp contDiff_snd))

lemma contDiff_baseTime : ContDiff ℝ ∞ a.baseTime := by
  show ContDiff ℝ ∞ (fun s => (1 - staggeredStep 6 s) * (-9 / 2) + staggeredStep 6 s * (a.capRadius + 2))
  exact ((contDiff_const.sub (contDiff_staggeredStep 6)).mul contDiff_const).add ((contDiff_staggeredStep 6).mul contDiff_const)

lemma contDiff_widthExponent_comp_widthParameter : ContDiff ℝ ∞ (fun s => a.constantData.widthExponent (DeformationData.widthParameter s)) := by
  show ContDiff ℝ ∞ (fun s => 3 * Real.log a.constantData.gluing.depth * smoothStep (DeformationData.widthParameter s))
  exact contDiff_const.mul (contDiff_smoothStep.comp contDiff_widthParameter)

lemma contDiff_widthOfDepth_zero : ContDiff ℝ ∞ (fun p => a.constantData.widthOfDepth p 0) := by
  unfold BubblingData.widthOfDepth BubblingData.widthExponent
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_smoothStep).mul contDiff_const))

end MonopoleEquations.DeformationSchedule
