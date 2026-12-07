import MonopoleEquations.BubblingCompactness.HomotopyPullbackCurvature
open scoped ContDiff Topology Quaternion
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace HomotopyPullbackPotential
variable {r s : ℕ}

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun r x => by ext <;> simp⟩

def pullbackTimeComponent (H : ℝ × RealFourSpace → RealFourSpace) (A : GaugePotential r s) (z : ℝ × RealFourSpace) : InfinitesimalGaugeAlgebra r s :=
  ∑ m, (fderiv ℝ H z (1, 0)) m • A (H z) m

def gaugedPullbackComponent (g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s) (H : ℝ × RealFourSpace → RealFourSpace) (A : GaugePotential r s) (v : ℝ × RealFourSpace) (z : ℝ × RealFourSpace) :
    GaugeAmbientAlgebra r s :=
  g z * toAmbientOneForm (A (H z)) (fderiv ℝ H z v) * star (g z) - fderiv ℝ g z v * star (g z)

theorem toGaugeAlgebra_pullbackTimeComponent (H : ℝ × RealFourSpace → RealFourSpace) (A : GaugePotential r s) (w : ℝ × RealFourSpace) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackTimeComponent H A w) = toAmbientOneForm (A (H w)) (fderiv ℝ H w (1, 0)) := by
  simp [pullbackTimeComponent, toAmbientOneForm_apply, map_sum, map_smul]

theorem fderiv_gaugedPullbackComponent_time {g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s} {H : ℝ × RealFourSpace → RealFourSpace} {A : GaugePotential r s} {z : ℝ × RealFourSpace}
    (v : ℝ × RealFourSpace) (hg : ContDiffAt ℝ 2 g z) (hH : ContDiffAt ℝ 2 H z)
    (hA : DifferentiableAt ℝ A (H z))
    (hgu : (fun w => fderiv ℝ g w (1, 0)) =ᶠ[𝓝 z] fun w => g w * InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackTimeComponent H A w)) :
    fderiv ℝ (gaugedPullbackComponent g H A v) z (1, 0) = g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, ∑ n,
      (fderiv ℝ H z (1, 0) m * fderiv ℝ H z v n) • fieldStrength Frame.flat A (H z) m n) * star (g z) := by
  have hHd : DifferentiableAt ℝ H z := hH.differentiableAt (by norm_num)
  have hH2 : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hom : DifferentiableAt ℝ (fun y => toAmbientOneForm (A y)) (H z) :=
    toAmbientOneForm.differentiableAt.comp (H z) hA
  have hα : DifferentiableAt ℝ (fun w => toAmbientOneForm (A (H w)) (fderiv ℝ H w v)) z :=
    (hom.comp z hHd).clm_apply (hH2.clm_apply (differentiableAt_const v))
  have hβ : DifferentiableAt ℝ (fun w => toAmbientOneForm (A (H w)) (fderiv ℝ H w (1, 0))) z :=
    (hom.comp z hHd).clm_apply (hH2.clm_apply (differentiableAt_const _))
  simp_rw [toGaugeAlgebra_pullbackTimeComponent] at hgu
  have h1 := fderiv_conj_sub_fderiv_mul_star (1, 0) v hg hα hβ hgu (by rw [← toGaugeAlgebra_pullbackTimeComponent]; exact star_toGaugeAlgebra _)
  have h2 := fderiv_comp_fderiv_sub_swap (om := fun y => toAmbientOneForm (A y)) (1, 0) v hH hom
  beta_reduce at h2
  have h3 := toAmbientOneForm_curvature_eq_sum_fieldStrength A (H z) hA (fderiv ℝ H z (1, 0)) (fderiv ℝ H z v)
  show fderiv ℝ (fun w => g w * toAmbientOneForm (A (H w)) (fderiv ℝ H w v) * star (g w) -
    fderiv ℝ g w v * star (g w)) z (1, 0) = _
  rw [h1, h2, h3]

end HomotopyPullbackPotential
end MonopoleEquations
