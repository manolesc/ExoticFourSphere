import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDbarEstimate
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_apply_of_isOrthogonalComplexStructure {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (v : E) : ‖J v‖ = ‖v‖ := by
  have h := hJ.2 v (J v)
  rw [hJ.1 v, inner_neg_right, neg_neg] at h
  have h2 : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem inner_self_apply_eq_zero_of_isOrthogonalComplexStructure {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (v : E) : ⟪v, J v⟫ = 0 := by
  have h := hJ.2 v v
  rw [real_inner_comm] at h
  linarith

theorem inner_apply_apply_of_isOrthogonalComplexStructure {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (v w : E) : ⟪J v, J w⟫ = ⟪v, w⟫ := by
  rw [hJ.2, hJ.1, inner_neg_right, neg_neg]

theorem isOrthogonalComplexStructure_neg {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) : IsOrthogonalComplexStructure (-J) := by
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · simp [hJ.1 v]
  · simp [hJ.2 v w]
end

lemma fderiv_eq_zero_of_not_mem_tsupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {z : ℂ}
    (hz : z ∉ tsupport f) : fderiv ℝ f z = 0 :=
  Function.notMem_support.mp fun h => hz (support_fderiv_subset ℝ h)

lemma eq_zero_of_not_mem_tsupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {z : ℂ}
    (hz : z ∉ tsupport f) : f z = 0 :=
  image_eq_zero_of_notMem_tsupport hz

lemma integrable_of_eq_zero_of_not_mem_tsupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {g : ℂ → ℝ}
    (hf : HasCompactSupport f) (hg : Continuous g) (h : ∀ z, z ∉ tsupport f → g z = 0) :
    Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hf.isCompact h)

theorem hasCompactSupport_of_eq_zero_of_lt_dist {A : Type} [NormedAddCommGroup A] (g : ℂ → A) (z₀ : ℂ) (r : ℝ)
    (h : ∀ z, r < dist z z₀ → g z = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall z₀ r) fun z hz =>
    h z (by simpa [mem_closedBall, not_le] using hz)

theorem fderiv_smul_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℂ → ℝ} {f : ℂ → E}
    {z : ℂ} (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun y => c y • f y) z v = c z • fderiv ℝ f z v + fderiv ℝ c z v • f z := by
  have h4 : HasFDerivAt (fun y => c y • f y) _ z := hc.hasFDerivAt.smul hf.hasFDerivAt
  rw [h4.fderiv]
  simp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bumpCutoff (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) (z : ℂ) : E := χ (z - z₀) • f z

theorem bumpCutoff_eventuallyEq_zero_of_rOut_lt_dist (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {z : ℂ} (hz : χ.rOut < dist z z₀) :
    bumpCutoff χ z₀ f =ᶠ[𝓝 z] 0 := by
  have ho : IsOpen {w : ℂ | χ.rOut < dist w z₀} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  filter_upwards [ho.mem_nhds hz] with w hw
  simp only [bumpCutoff, Pi.zero_apply]
  rw [χ.zero_of_le_dist, zero_smul]
  rw [dist_zero_right, ← dist_eq_norm]
  exact le_of_lt hw

theorem bumpCutoff_eventuallyEq_self_of_dist_lt_rIn (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {z : ℂ} (hz : dist z z₀ < χ.rIn) :
    bumpCutoff χ z₀ f =ᶠ[𝓝 z] f := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hz)] with w hw
  simp only [bumpCutoff]
  rw [χ.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact (mem_ball.1 hw).le

theorem fderiv_bumpCutoff_eq_zero_of_rOut_lt_dist (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {z : ℂ}
    (hz : χ.rOut < dist z z₀) : fderiv ℝ (bumpCutoff χ z₀ f) z = 0 := by
  rw [(bumpCutoff_eventuallyEq_zero_of_rOut_lt_dist χ z₀ f hz).fderiv_eq]
  exact fderiv_const_apply 0

theorem contDiff_bumpCutoff (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {ρ' : ℝ} (hr : χ.rOut < ρ')
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) : ContDiff ℝ ∞ (bumpCutoff χ z₀ f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : dist z z₀ < ρ'
  · have h1 : ContDiffAt ℝ ∞ f z := hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball.2 hz))
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => χ (w - z₀)) z :=
      (χ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact h2.smul h1
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (bumpCutoff_eventuallyEq_zero_of_rOut_lt_dist χ z₀ f (by linarith [not_lt.1 hz]))

theorem fderiv_bumpCutoff_apply (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {ρ' : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) {z : ℂ} (hz : dist z z₀ < ρ') (v : ℂ) :
    fderiv ℝ (bumpCutoff χ z₀ f) z v = fderiv ℝ χ (z - z₀) v • f z + χ (z - z₀) • fderiv ℝ f z v := by
  have h1 : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball.2 hz))).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun w : ℂ => χ (w - z₀)) z :=
    ((χ.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) z
  have h3 : fderiv ℝ (fun w : ℂ => χ (w - z₀)) z = fderiv ℝ χ (z - z₀) :=
    fderiv_comp_sub (f := fun x => χ x) z₀
  show fderiv ℝ (fun w => χ (w - z₀) • f w) z v = _
  have h4 : HasFDerivAt (fun w => χ (w - z₀) • f w) _ z := h2.hasFDerivAt.smul h1.hasFDerivAt
  rw [h4.fderiv, h3]
  simp [add_comm]
end

theorem norm_dbar_bumpCutoff_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J)
    (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {ρ' K : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) {z : ℂ} (hz : dist z z₀ < ρ') :
    ‖dbar J (bumpCutoff χ z₀ f) z‖ ≤ ‖dbar J f z‖ + 2 * K * ‖f z‖ := by
  have e : dbar J (bumpCutoff χ z₀ f) z = χ (z - z₀) • dbar J f z +
      (fderiv ℝ χ (z - z₀) 1 • f z - fderiv ℝ χ (z - z₀) Complex.I • J (f z)) := by
    simp only [dbar, derivAlongReal, derivAlongImag, fderiv_bumpCutoff_apply χ z₀ f hf hz, map_add, map_smul, smul_sub]
    abel
  rw [e]
  have hc0 : 0 ≤ χ (z - z₀) := χ.nonneg
  have hc1 : χ (z - z₀) ≤ 1 := χ.le_one
  have ha : ‖fderiv ℝ χ (z - z₀) 1‖ ≤ K := by
    refine ((fderiv ℝ χ (z - z₀)).le_opNorm 1).trans ?_
    simpa using hK (z - z₀)
  have hb : ‖fderiv ℝ χ (z - z₀) Complex.I‖ ≤ K := by
    refine ((fderiv ℝ χ (z - z₀)).le_opNorm _).trans ?_
    simpa using hK (z - z₀)
  calc _ ≤ ‖χ (z - z₀) • dbar J f z‖ + (‖fderiv ℝ χ (z - z₀) 1 • f z‖ +
        ‖fderiv ℝ χ (z - z₀) Complex.I • J (f z)‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 1 * ‖dbar J f z‖ + (K * ‖f z‖ + K * ‖f z‖) := by
        rw [norm_smul, norm_smul, norm_smul, norm_apply_of_isOrthogonalComplexStructure hJ, Real.norm_of_nonneg hc0]
        gcongr
    _ = _ := by ring

end WeightedDbarEstimate
end MonopoleEquations
