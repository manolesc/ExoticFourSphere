import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescalingMapComposition
variable {r s : ℕ}

lemma isUnit_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : IsUnit L := by
  obtain ⟨e₀, he₀⟩ := h
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace).symm e₀, by rw [← he₀]; rfl⟩

lemma isInvertible_of_isUnit {L : RealFourSpace →L[ℝ] RealFourSpace} (h : IsUnit L) : L.IsInvertible := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace u, rfl⟩

lemma mul_star_eq_one_of_norm_eq_one {h : ℍ} (hh : ‖h‖ = 1) : h * star h = 1 ∧ star h * h = 1 := by
  have h1 : Quaternion.normSq h = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hh, one_mul]
  refine ⟨?_, ?_⟩
  · rw [Quaternion.self_mul_star, h1]; simp
  · rw [Quaternion.star_mul_self, h1]; simp

lemma leftRightMulCLM_mul_star_eq_one (hA : LeftRightMulIsDoubleCover) {h : ℍ} (hh : ‖h‖ = 1) :
    leftRightMulCLM h 1 * leftRightMulCLM (star h) 1 = 1 ∧ leftRightMulCLM (star h) 1 * leftRightMulCLM h 1 = 1 := by
  obtain ⟨h1, h2⟩ := mul_star_eq_one_of_norm_eq_one hh
  refine ⟨?_, ?_⟩
  · rw [← hA.1, h1, one_mul, hA.2.1]
  · rw [← hA.1, h2, one_mul, hA.2.1]

lemma isUnit_smul_leftRightMulCLM (hA : LeftRightMulIsDoubleCover) {h : ℍ} (hh : ‖h‖ = 1) {κ : ℝ} (hκ : κ ≠ 0) :
    IsUnit (κ • leftRightMulCLM h 1) := by
  obtain ⟨h1, h2⟩ := leftRightMulCLM_mul_star_eq_one hA hh
  refine ⟨⟨κ • leftRightMulCLM h 1, κ⁻¹ • leftRightMulCLM (star h) 1, ?_, ?_⟩, rfl⟩
  · rw [smul_mul_assoc, mul_smul_comm, h1, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  · rw [smul_mul_assoc, mul_smul_comm, h2, smul_smul, inv_mul_cancel₀ hκ, one_smul]

lemma det_smul_leftRightMulCLM (hA : LeftRightMulIsDoubleCover) {h : ℍ} (hh : ‖h‖ = 1) {κ : ℝ} (hκ : 0 < κ) :
    |(κ • leftRightMulCLM h 1).det| = κ ^ 4 := by
  have hd : (leftRightMulCLM h 1).det = 1 := (hA.2.2.1 h 1 hh norm_one).2.1
  have h4 : (κ • leftRightMulCLM h 1).det = κ ^ 4 * (leftRightMulCLM h 1).det := by
    show LinearMap.det ((κ • leftRightMulCLM h 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) =
      κ ^ 4 * LinearMap.det ((leftRightMulCLM h 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace)
    rw [ContinuousLinearMap.coe_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
  rw [h4, hd, mul_one, abs_of_pos (pow_pos hκ 4)]

lemma rescalingMap_rescalingMap (e : Frame) (z c : RealFourSpace) (lam κ : ℝ) (pq : ℍ × ℍ) (hu : IsUnit (frameLeftRightMulConj e z (1, 1)))
    (y : RealFourSpace) : rescalingMap e (rescalingMap e z lam (1, 1) c) (κ * lam) pq y = rescalingMap e z lam (1, 1)
      (c + (κ • (Ring.inverse (frameLeftRightMulConj e z (1, 1)) * frameLeftRightMulConj e (rescalingMap e z lam (1, 1) c) pq)) y) := by
  have h2 : ∀ x, frameLeftRightMulConj e z (1, 1) (Ring.inverse (frameLeftRightMulConj e z (1, 1)) x) = x := fun x => by
    rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]
  show z + lam • frameLeftRightMulConj e z (1, 1) c + (κ * lam) • frameLeftRightMulConj e (rescalingMap e z lam (1, 1) c) pq y =
    z + lam • frameLeftRightMulConj e z (1, 1)
      (c + (κ • (Ring.inverse (frameLeftRightMulConj e z (1, 1)) * frameLeftRightMulConj e (rescalingMap e z lam (1, 1) c) pq)) y)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, map_add, map_smul, h2,
    smul_add, add_assoc, smul_smul, mul_comm lam κ]

lemma tendstoDensityAddAtoms_congr {ι : Type} {l : Filter ι} {u u' : ι → RealFourSpace → ℝ} {f : RealFourSpace → ℝ} {K : Finset RealFourSpace}
    {m : RealFourSpace → ℝ} (h : ∀ᶠ n in l, ∀ y, u n y = u' n y) (hM : TendstoDensityAddAtoms l u f K m) : TendstoDensityAddAtoms l u' f K m := by
  intro φ hφ hs
  refine (hM φ hφ hs).congr' ?_
  filter_upwards [h] with n hn
  congr 1
  funext y
  rw [hn]

lemma eventuallyContinuousNonnegOn_antiSelfDualEnergyDensity (hG : GaugeConnectionIdentities) {ι : Type} {l : Filter ι} {e : ι → Frame} {A : ι → GaugePotential r s}
    {U O : Set RealFourSpace} {ψ : ι → RealFourSpace → RealFourSpace} {lam : ι → ℝ}
    (hsm : ∀ᶠ n in l, (e n).IsSmoothOn U ∧ ContDiffOn ℝ ∞ (A n) U)
    (hψ : ∀ n, Continuous (ψ n)) (hmap : ∀ᶠ n in l, MapsTo (ψ n) O U) :
    EventuallyContinuousNonnegOn l (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (ψ n y)) O := by
  filter_upwards [hsm, hmap] with n hn hm
  refine ⟨?_, fun x _ => mul_nonneg (by positivity) (by unfold antiSelfDualEnergyDensity; positivity)⟩
  have hc : ContinuousOn (fieldStrength (e n) (A n)) U := (hG.adjointConnection_isMetricOn_and_curvature hn.1 hn.2).2.1.continuousOn
  have hc2 : ContinuousOn (antiSelfDualEnergyDensity (e n) (A n)) U := by
    unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
    exact ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn hc).norm.pow 2
  exact continuousOn_const.mul (hc2.comp (hψ n).continuousOn hm)

end RescalingMapComposition
end MonopoleEquations
