import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped ContDiff Topology
open Set Metric MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeOnDisc
open PlanarFieldEquations

theorem bracket_self (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket ξ ξ = 0 := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem center_add_smul_sub_mem_ball {z₀ z : ℂ} {ρ : ℝ} (hz : z ∈ ball z₀ ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    z₀ + s • (z - z₀) ∈ ball z₀ ρ := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  calc s * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ := by gcongr; exact hs.2
    _ < ρ := by simpa using hz

theorem re_smul_one_add_im_smul_I (w : ℂ) : w.re • (1 : ℂ) + w.im • Complex.I = w := by
  apply Complex.ext <;> simp

theorem derivAlongReal_derivAlongImag_of_radial {z₀ : ℂ} {ρ : ℝ} {a b : ℂ → GaugeAlgebra} (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ))
    (hb : ContDiffOn ℝ ∞ b (ball z₀ ρ))
    (hr : ∀ z ∈ ball z₀ ρ, (z - z₀).re • a z + (z - z₀).im • b z = 0) {y : ℂ} (hy : y ∈ ball z₀ ρ) :
    a y + (y - z₀).re • derivAlongReal a y + (y - z₀).im • derivAlongReal b y = 0 ∧
    (y - z₀).re • derivAlongImag a y + b y + (y - z₀).im • derivAlongImag b y = 0 := by
  have hda : DifferentiableAt ℝ a y :=
    (ha.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy)
  have hdb : DifferentiableAt ℝ b y :=
    (hb.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy)
  have hre : HasFDerivAt (fun y : ℂ => (y - z₀).re) Complex.reCLM y := by
    have := Complex.reCLM.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z₀)
    rw [ContinuousLinearMap.comp_id] at this; exact this
  have him : HasFDerivAt (fun y : ℂ => (y - z₀).im) Complex.imCLM y := by
    have := Complex.imCLM.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z₀)
    rw [ContinuousLinearMap.comp_id] at this; exact this
  have hφ := (hre.smul hda.hasFDerivAt).add (him.smul hdb.hasFDerivAt)
  have h0 : HasFDerivAt (fun y : ℂ => (y - z₀).re • a y + (y - z₀).im • b y) (0 : ℂ →L[ℝ] GaugeAlgebra) y := by
    apply (hasFDerivAt_const (0 : GaugeAlgebra) y).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw using hr w hw
  have he := hφ.unique h0
  have e1 := congrArg (fun L => L 1) he
  have e2 := congrArg (fun L => L Complex.I) he
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add,
    ContinuousLinearMap.zero_apply] at e1 e2
  constructor
  · rw [← e1]; simp only [derivAlongReal]; abel
  · rw [← e2]; simp only [derivAlongImag]; abel

theorem eq_smul_radialIntegral_of_segment_deriv {z₀ : ℂ} {ρ : ℝ} {a c : ℂ → GaugeAlgebra} (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ))
    (hc : ContinuousOn c (ball z₀ ρ)) {z : ℂ} (hz : z ∈ ball z₀ ρ) (k : ℝ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, a (z₀ + s • (z - z₀)) + s • fderiv ℝ a (z₀ + s • (z - z₀)) (z - z₀) =
      k • (s • c (z₀ + s • (z - z₀)))) :
    a z = k • radialIntegral z₀ c z := by
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • (z - z₀) ∈ ball z₀ ρ := fun s hs => center_add_smul_sub_mem_ball hz hs
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s • a (z₀ + s • (z - z₀)))
      (k • (s • c (z₀ + s • (z - z₀)))) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hda : DifferentiableAt ℝ a (z₀ + s • (z - z₀)) :=
      (ha.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds (hS s hs))
    have hin : HasDerivAt (fun s : ℝ => z₀ + s • (z - z₀)) (z - z₀) s := by
      simpa using ((hasDerivAt_id s).smul_const (z - z₀)).const_add z₀
    have h1 : HasDerivAt (fun s : ℝ => s • a (z₀ + s • (z - z₀)))
        (s • fderiv ℝ a (z₀ + s • (z - z₀)) (z - z₀) + (1 : ℝ) • a (z₀ + s • (z - z₀))) s :=
      (hasDerivAt_id s).smul (hda.hasFDerivAt.comp_hasDerivAt s hin)
    exact h1.congr_deriv (by rw [← hd s hs, one_smul, add_comm])
  have hint : IntervalIntegrable (fun s : ℝ => k • (s • c (z₀ + s • (z - z₀)))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.const_smul (ContinuousOn.smul (f := fun s : ℝ => s) continuousOn_id ?_) k
    exact hc.comp (by fun_prop) (fun s hs => hS s hs)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [intervalIntegral.integral_smul] at this
  simp only [one_smul, zero_smul, sub_zero, add_sub_cancel] at this
  rw [radialIntegral, this]

theorem eq_radialIntegral_curvatureComponent_of_radial {z₀ : ℂ} {ρ : ℝ} {a b : ℂ → GaugeAlgebra} (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ))
    (hb : ContDiffOn ℝ ∞ b (ball z₀ ρ))
    (hr : ∀ z ∈ ball z₀ ρ, (z - z₀).re • a z + (z - z₀).im • b z = 0) {z : ℂ} (hz : z ∈ ball z₀ ρ) :
    a z = -(z - z₀).im • radialIntegral z₀ (curvatureComponent a b) z ∧ b z = (z - z₀).re • radialIntegral z₀ (curvatureComponent a b) z := by
  have hfa := ha.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hfb := hb.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hca : ContinuousOn (curvatureComponent a b) (ball z₀ ρ) := by
    show ContinuousOn (fun z => fderiv ℝ b z 1 - fderiv ℝ a z Complex.I + InfinitesimalGaugeAlgebra.bracket (a z) (b z)) _
    exact ((hfb.clm_apply continuousOn_const).sub (hfa.clm_apply continuousOn_const)).add
      ((InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn ha.continuousOn).clm_apply hb.continuousOn)
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (f : ℂ → GaugeAlgebra), ContDiffOn ℝ ∞ f (ball z₀ ρ) →
      s • fderiv ℝ f (z₀ + s • (z - z₀)) (z - z₀) = (s * (z - z₀).re) • derivAlongReal f (z₀ + s • (z - z₀)) +
        (s * (z - z₀).im) • derivAlongImag f (z₀ + s • (z - z₀)) := by
    intro s hs f hf
    have := re_smul_one_add_im_smul_I (s • (z - z₀))
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at this
    have hL : ∀ (L : ℂ →L[ℝ] GaugeAlgebra), s • L (z - z₀) = (s * (z - z₀).re) • L 1 + (s * (z - z₀).im) • L Complex.I := by
      intro L; rw [← map_smul, ← map_smul, ← map_smul, ← map_add, this]
    simp only [derivAlongReal, derivAlongImag]
    exact hL _
  constructor
  · refine eq_smul_radialIntegral_of_segment_deriv ha hca hz _ fun s hs => ?_
    have hy := center_add_smul_sub_mem_ball hz hs
    obtain ⟨h1, -⟩ := derivAlongReal_derivAlongImag_of_radial ha hb hr hy
    have h0 := hr _ hy
    have hw : z₀ + s • (z - z₀) - z₀ = s • (z - z₀) := add_sub_cancel_left _ _
    rw [hw] at h1 h0
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at h1 h0
    have hbr : (s * (z - z₀).im) • InfinitesimalGaugeAlgebra.bracket (a (z₀ + s • (z - z₀))) (b (z₀ + s • (z - z₀))) = 0 := by
      rw [← map_smul, eq_neg_of_add_eq_zero_right h0]; simp [bracket_self]
    rw [key s hs a ha]
    simp only [curvatureComponent]
    linear_combination (norm := module) h1 + hbr
  · refine eq_smul_radialIntegral_of_segment_deriv hb hca hz _ fun s hs => ?_
    have hy := center_add_smul_sub_mem_ball hz hs
    obtain ⟨-, h2⟩ := derivAlongReal_derivAlongImag_of_radial ha hb hr hy
    have h0 := hr _ hy
    have hw : z₀ + s • (z - z₀) - z₀ = s • (z - z₀) := add_sub_cancel_left _ _
    rw [hw] at h2 h0
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at h2 h0
    have hbr : (s * (z - z₀).re) • InfinitesimalGaugeAlgebra.bracket (a (z₀ + s • (z - z₀))) (b (z₀ + s • (z - z₀))) = 0 := by
      rw [← ContinuousLinearMap.smul_apply, ← map_smul, eq_neg_of_add_eq_zero_left h0]; simp [bracket_self]
    rw [key s hs b hb]
    simp only [curvatureComponent]
    linear_combination (norm := module) h2 - hbr

end RadialGaugeOnDisc
end MonopoleEquations
