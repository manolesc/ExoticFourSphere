import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.QuaternionInversion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConstantCurvatureFrames

theorem contDiffOn_inversionTransition {r s : ℕ} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun y : RealFourSpace => (‖y‖⁻¹ • toQuaternion y, ‖y‖⁻¹ • star (toQuaternion y), g y)) {0}ᶜ := by
  have hn : ContDiffOn ℝ ∞ (fun y : RealFourSpace => ‖y‖⁻¹) {0}ᶜ := fun x hx =>
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).contDiffWithinAt
  have hq : ContDiffOn ℝ ∞ (fun y : RealFourSpace => star (toQuaternion y)) {0}ᶜ :=
    (starCLM.contDiff.comp contDiff_toQuaternion).contDiffOn
  exact (hn.smul contDiff_toQuaternion.contDiffOn).prodMk ((hn.smul hq).prodMk hg)

theorem inversionTransition_mem_unitary {r s : ℕ} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hgu : ∀ y, y ≠ 0 → g y ∈ unitary (GaugeAmbientAlgebra r s))
    (x : RealFourSpace) (hx : x ∈ ({0}ᶜ : Set RealFourSpace)) :
    (‖x‖⁻¹ • toQuaternion x, ‖x‖⁻¹ • star (toQuaternion x), g x) ∈ unitary (SpinGaugeMonoid r s) := by
  have hx' : x ≠ 0 := hx
  have h1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).2 (norm_inv_norm_smul_toQuaternion hx')
  have h2 := (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm _).2 (norm_inv_norm_smul_toQuaternion hx')
  have h3 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).2 (norm_inv_norm_smul_star_toQuaternion hx')
  have h4 := (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm _).2 (norm_inv_norm_smul_star_toQuaternion hx')
  have hg := Unitary.mem_iff.1 (hgu x hx')
  rw [Unitary.mem_iff]
  exact ⟨Prod.ext h1 (Prod.ext h3 hg.1), Prod.ext h2 (Prod.ext h4 hg.2)⟩

theorem isTransition_stereographicSphere_inversion [Fact MetricConformalChange] {r s : ℕ} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g {0}ᶜ)
    (hgu : ∀ y, y ≠ 0 → g y ∈ unitary (GaugeAmbientAlgebra r s)) :
    IsTransition Frame.stereographicSphere {0}ᶜ Frame.stereographicSphere Set.univ (fun y => ofQuaternion (-(toQuaternion y)⁻¹))
      fun y => (‖y‖⁻¹ • toQuaternion y, ‖y‖⁻¹ • star (toQuaternion y), g y) where
  isLocalIsometry :=
    { source_smoothOn := stereographicSphere_isSmoothOn.mono isOpen_compl_singleton (Set.subset_univ _)
      target_smoothOn := stereographicSphere_isSmoothOn
      contDiffOn := contDiffOn_ofQuaternion_neg_inv
      mapsTo := Set.mapsTo_univ _ _
      norm_frameChange_apply := fun x hx v => by
        have hx' : x ≠ 0 := hx
        rw [← norm_toQuaternion, ← norm_toQuaternion v]
        simp only [SpinGaugeMonoid.frameChange, toQuaternion_leftRightMulCLM, norm_mul, norm_star, norm_inv_norm_smul_toQuaternion hx', norm_inv_norm_smul_star_toQuaternion hx', one_mul,
          mul_one]
      fderiv_comp_frame_eq := fun x hx => fderiv_neg_inv_comp_stereographicSphere hx }
  contDiffOn := contDiffOn_inversionTransition hg
  mem_unitary := inversionTransition_mem_unitary hgu

end ConstantCurvatureFrames

theorem constantCurvatureModels [Fact MetricConformalChange] [Fact NaturalUnderLocalIsometry] : ConstantCurvatureModels where
  toQuaternion_ofQuaternion := ConstantCurvatureFrames.toQuaternion_identification_spec
  flat_hasConstSectionalCurvature_zero := ConstantCurvatureFrames.flat_hasConstSectionalCurvature_zero
  stereographicSphere_hasConstSectionalCurvature_one := ⟨ConstantCurvatureFrames.stereographicSphere_isSmoothOn, ConstantCurvatureFrames.stereographicSphere_hasConstSectionalCurvature_one⟩
  curvatures_of_hasConstSectionalCurvature := fun h x hx => ConstantCurvatureFrames.curvature_eq_of_hasConstSectionalCurvature h x hx
  hasConstSectionalCurvature_of_isLocalIsometry := fun h h' => ConstantCurvatureFrames.hasConstSectionalCurvature_of_isLocalIsometry h h'
  isTransition_inversion := fun hg hgu => ConstantCurvatureFrames.isTransition_stereographicSphere_inversion hg hgu

instance instFactStandardFrameFormulas [Fact MetricConformalChange] [Fact NaturalUnderLocalIsometry] :
    Fact ConstantCurvatureModels := ⟨constantCurvatureModels⟩

end MonopoleEquations
