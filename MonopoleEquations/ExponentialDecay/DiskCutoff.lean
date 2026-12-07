import MonopoleEquations.ExponentialDecay.GaugeOnPuncturedDisc
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

def diskCutoff (z : ℂ) : ℝ := Real.smoothTransition (5 - 2 * ‖z‖ ^ 2)

theorem contDiff_diskCutoff : ContDiff ℝ ∞ diskCutoff :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem diskCutoff_eq_one_of_normSq_le {z : ℂ} (h : ‖z‖ ^ 2 ≤ 2) : diskCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem diskCutoff_eq_zero_of_le_normSq {z : ℂ} (h : 5 / 2 ≤ ‖z‖ ^ 2) : diskCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem scaledDerivBound_sub_one_of_expBounded [Fact CylinderChartProperties] {s₁ : ℝ} (hs : 1 / 2 ≤ s₁) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : ContDiffOn ℝ ∞ g (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁))) {C : ℕ → ℝ}
    (hC : ExpBoundedOnLeftHalfPlane (1 / 10) 0 C (fun w => g (Complex.exp w) - 1)) :
    ∀ j, ∃ C', ScaledDerivBoundNearOrigin (1 / 10) j C' (fun z => g z - 1) := by
  set f : ℂ → GaugeAmbientAlgebra 2 2 := fun z => diskCutoff z • (g z - 1) with hf
  have hS := isOpen_puncturedPlane_inter_ball s₁
  have he : (5 / 2 : ℝ) < Real.exp s₁ ^ 2 := by
    have h1 : Real.exp (1 / 2) ≤ Real.exp s₁ := Real.exp_le_exp.2 hs
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := five_half_lt_exp_one
    nlinarith [Real.exp_pos (1 / 2)]
  have hfs : ContDiffOn ℝ ∞ f puncturedPlane := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hzr : ‖z‖ < Real.exp s₁
    · have hzS : z ∈ puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁) := mem_puncturedPlane_inter_ball_iff.2 ⟨hz, hzr⟩
      exact contDiff_diskCutoff.contDiffAt.smul ((hg.contDiffAt (hS.mem_nhds hzS)).sub contDiffAt_const)
    · push Not at hzr
      have hO : IsOpen {y : ℂ | 5 / 2 < ‖y‖ ^ 2} := isOpen_lt continuous_const (by fun_prop)
      have hzO : z ∈ {y : ℂ | 5 / 2 < ‖y‖ ^ 2} := by
        show 5 / 2 < ‖z‖ ^ 2
        nlinarith [Real.exp_pos s₁]
      refine (contDiffAt_const (c := (0 : GaugeAmbientAlgebra 2 2))).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hzO] with y hy
      simp only [hf, diskCutoff_eq_zero_of_le_normSq (le_of_lt hy), zero_smul]
  have hcyl : ExpBoundedOnLeftHalfPlane (1 / 10) 0 C (fun w => f (Complex.exp w)) := by
    refine CylinderDerivBound.congr_of_eventuallyEq hC fun w hw => ?_
    have hO : IsOpen {x : ℂ | x.re < 1 / 4} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hO.mem_nhds (show w.re < 1 / 4 by linarith)] with x hx
    have hx' : x.re < 1 / 4 := hx
    have h1 : ‖Complex.exp x‖ ^ 2 ≤ 2 := by
      rw [Complex.norm_exp]
      have e : Real.exp x.re ^ 2 = Real.exp (2 * x.re) := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have := Real.exp_le_exp.2 (show 2 * x.re ≤ 1 / 2 by linarith)
      linarith [exp_half_lt_two]
    simp only [hf, diskCutoff_eq_one_of_normSq_le h1, one_smul]
  intro j
  obtain ⟨C', hC'⟩ := scaledDerivBoundNearOrigin_of_expBounded_comp_exp hfs hcyl j
  refine ⟨C', PuncturedDiscDerivBound.congr_of_eventuallyEq hC' fun z _ hz1 => ?_⟩
  have hO : IsOpen {y : ℂ | ‖y‖ ^ 2 < 2} := isOpen_lt (by fun_prop) continuous_const
  have hzO : z ∈ {y : ℂ | ‖y‖ ^ 2 < 2} := by
    show ‖z‖ ^ 2 < 2
    nlinarith [norm_nonneg z]
  filter_upwards [hO.mem_nhds hzO] with y hy
  simp only [hf, diskCutoff_eq_one_of_normSq_le (le_of_lt hy), one_smul]
end CylinderExpBoundedPotentials
end MonopoleEquations
