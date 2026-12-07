import MonopoleEquations.BubblingCompactness.PullbackCoordinateCurvature
import MonopoleEquations.BubblingCompactness.TopologicalChargeDensityPullback
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.CurvaturePullback

variable {r s : ℕ}

theorem pullbackPotential_gaugeTransform (e e' : Frame) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (A : GaugePotential r s)
    (g : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) (hg : DifferentiableAt ℝ g (ψ x)) (hψ : DifferentiableAt ℝ ψ x)
    (heq : fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O x) :
    pullbackPotential (gaugeTransform e' g A) ψ O x = gaugeTransform e (g ∘ ψ) (pullbackPotential A ψ O) x := by
  have hd : ∀ i, e.directionalDeriv i (g ∘ ψ) x = ∑ j, matrixEntry (O x) j i • e'.directionalDeriv j g (ψ x) := by
    intro i
    simp only [Frame.directionalDeriv, fderiv_comp x hg hψ, ContinuousLinearMap.comp_apply,
      fderiv_basisVector_eq_sum_matrixEntry e e' ψ O x heq i, map_sum, map_smul]
  ext i
  simp only [gaugeTransform, hd]
  simp [pullbackPotential, pullbackTensorMap, matrixEntry, gaugeTransform, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
    mul_sub, Finset.sum_sub_distrib]

end MonopoleEquations.CurvaturePullback

namespace MonopoleEquations
open CurvaturePullback

theorem fieldStrengthPullbackNaturality_holds : FieldStrengthPullbackNaturality := by
  intro r s e e' U U' ψ O A he he' hψ hmap heq hA
  refine ⟨pullbackPotential_contDiffOn e e' U U' ψ O A he he' hψ hmap heq hA,
    fun x hx i j => fieldStrength_pullbackPotential e e' U U' ψ O A he he' hψ hmap heq hA x hx i j, ?_, ?_⟩
  · intro x hx f
    rw [det_eq_det_matrixEntry]
    exact topologicalChargeDensity_congr_eq_det_mul f (fun m i => matrixEntry (O x) m i) _ _ (fieldStrength_eq_neg_swap e' A (ψ x))
      (fieldStrength_pullbackPotential e e' U U' ψ O A he he' hψ hmap heq hA x hx)
  · intro g hg x hx
    have hgx : DifferentiableAt ℝ g (ψ x) :=
      (hg.differentiableOn (by simp) _ (hmap hx)).differentiableAt (he'.isOpen.mem_nhds (hmap hx))
    have hψx : DifferentiableAt ℝ ψ x :=
      (hψ.differentiableOn (by simp) x hx).differentiableAt (he.isOpen.mem_nhds hx)
    exact pullbackPotential_gaugeTransform e e' ψ O A g x hgx hψx (heq x hx)

instance instFactFieldStrengthPullbackNaturality : Fact FieldStrengthPullbackNaturality := ⟨fieldStrengthPullbackNaturality_holds⟩

end MonopoleEquations
