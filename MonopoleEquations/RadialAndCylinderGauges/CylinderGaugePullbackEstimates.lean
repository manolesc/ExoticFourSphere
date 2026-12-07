import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderGaugePullback
open PlanarFieldEquations

theorem norm_le_one_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖g‖ ≤ 1 := by
  rw [MonopoleEquations.mem_unitary_iff] at hg
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (hg.1 a).le,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => (hg.2 b).le⟩

theorem contDiffOn_norm_puncturedPlane : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) puncturedPlane := fun _ hz =>
  (contDiffAt_norm ℝ (Set.mem_compl_singleton_iff.1 hz)).contDiffWithinAt

theorem contDiffOn_radialCutoff : ContDiffOn ℝ ∞ radialCutoff puncturedPlane := by
  have : radialCutoff = fun z : ℂ => Real.smoothTransition (2 - 2 * ‖z‖) := rfl
  rw [this]
  exact Real.smoothTransition.contDiff.comp_contDiffOn
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_norm_puncturedPlane))

theorem radialCutoff_mem_Icc (z : ℂ) : 0 ≤ radialCutoff z ∧ radialCutoff z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem warpedMetric_isSmoothPositiveOn (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane where
  isOpen := isOpen_compl_singleton
  contDiffOn_logConformalFactor := by
    show ContDiffOn ℝ ∞ (fun z => (coneExponent τ - 1) * radialCutoff z * Real.log ‖z‖) puncturedPlane
    exact (contDiffOn_const.mul contDiffOn_radialCutoff).mul
      (contDiffOn_norm_puncturedPlane.log fun z hz => norm_ne_zero_iff.2 (Set.mem_compl_singleton_iff.1 hz))
  contDiffOn_firstFiberWarp := by
    show ContDiffOn ℝ ∞ (fun z => 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1)) puncturedPlane
    exact contDiffOn_const.add ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_radialCutoff)).mul
      ((Real.contDiff_cosh.comp Complex.reCLM.contDiff).contDiffOn.sub contDiffOn_const))
  contDiffOn_secondFiberWarp := by
    show ContDiffOn ℝ ∞ (fun z => 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1)) puncturedPlane
    exact contDiffOn_const.add ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_radialCutoff)).mul
      ((Real.contDiff_cosh.comp Complex.imCLM.contDiff).contDiffOn.sub contDiffOn_const))
  fiberWarps_pos := by
    intro z _
    obtain ⟨h0, h1⟩ := radialCutoff_mem_Icc z
    have ha : 0 ≤ 1 - (1 - τ) * radialCutoff z := by nlinarith [hτ.1, hτ.2]
    have hr : 0 ≤ Real.cosh z.re - 1 := by linarith [Real.one_le_cosh z.re]
    have hi : 0 ≤ Real.cosh z.im - 1 := by linarith [Real.one_le_cosh z.im]
    constructor
    · show 0 < 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1); nlinarith
    · show 0 < 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1); nlinarith

theorem cylinderMetric_isSmoothPositiveOn (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (cylinderMetric τ).IsSmoothPositiveOn Set.univ := by
  have h := warpedMetric_isSmoothPositiveOn τ hτ
  have hm : Set.MapsTo Complex.exp Set.univ puncturedPlane := fun w _ => Complex.exp_ne_zero w
  have he : ContDiffOn ℝ ∞ Complex.exp Set.univ := Complex.contDiff_exp.contDiffOn
  exact
  { isOpen := isOpen_univ
    contDiffOn_logConformalFactor := (h.contDiffOn_logConformalFactor.comp he hm).add Complex.reCLM.contDiff.contDiffOn
    contDiffOn_firstFiberWarp := h.contDiffOn_firstFiberWarp.comp he hm
    contDiffOn_secondFiberWarp := h.contDiffOn_secondFiberWarp.comp he hm
    fiberWarps_pos := fun w _ => h.fiberWarps_pos _ (Complex.exp_ne_zero w) }

theorem re_mul_mul_star_of_norm_eq_one (q p : ℍ) (hq : ‖q‖ = 1) : (q * p * star q).re = p.re := by
  have h := quaternion_norm_sq_eq_coords q
  rw [hq] at h
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination (-p.re) * h

theorem abs_re_le_norm (p : ℍ) : |p.re| ≤ ‖p‖ := by
  have h := quaternion_norm_sq_eq_coords p
  have h2 : p.re ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK]
  exact (Real.abs_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg p))

theorem re_imaginaryUnits_mul_quaternionExpJ (α : ℝ) : (imaginaryUnits 1 * quaternionExpJ α).re = -Real.sin α := by
  simp [imaginaryUnits, quaternionExpJ, Quaternion.re_mul]

end CylinderGaugePullback
end MonopoleEquations
