import MonopoleEquations.BubblingCompactness.QuaternionAffineChangeOfVariables
open scoped Quaternion ContDiff
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations.QuaternionSimilarityPullback
open MonopoleEquations

variable {r s : ℕ}

theorem quaternionAffineMap_contDiff (c : RealFourSpace) (q : ℍ) : ContDiff ℝ ∞ (quaternionAffineMap c q) :=
  contDiff_const.add (leftRightMulCLM q 1).contDiff

theorem fderiv_quaternionAffineMap (c : RealFourSpace) (q : ℍ) (x : RealFourSpace) : fderiv ℝ (quaternionAffineMap c q) x = leftRightMulCLM q 1 := by
  show fderiv ℝ (fun y => c + leftRightMulCLM q 1 y) x = _
  rw [fderiv_const_add, ContinuousLinearMap.fderiv]

theorem flat_isSmoothOn (U : Set RealFourSpace) (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem contDiffOn_fieldStrength_gaugeTransform_pullbackSimilarity (A : GaugePotential r s) (c : RealFourSpace) (q : ℍ) (U : Set RealFourSpace) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (pullbackSimilarity A c q) (quaternionAffineMap c q ⁻¹' U) ∧
    (∀ x ∈ quaternionAffineMap c q ⁻¹' U, ∀ i j, fieldStrength Frame.flat (pullbackSimilarity A c q) x i j =
      ∑ m, ∑ n, (matrixEntry (leftRightMulCLM q 1) m i * matrixEntry (leftRightMulCLM q 1) n j) • fieldStrength Frame.flat A (quaternionAffineMap c q x) m n) ∧
    ∀ g : RealFourSpace → GaugeAmbientAlgebra r s, ContDiffOn ℝ ∞ g U →
      EqOn (pullbackSimilarity (gaugeTransform Frame.flat g A) c q) (gaugeTransform Frame.flat (g ∘ quaternionAffineMap c q) (pullbackSimilarity A c q))
        (quaternionAffineMap c q ⁻¹' U) := by
  have h := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat (quaternionAffineMap c q ⁻¹' U) U (quaternionAffineMap c q)
    (fun _ => leftRightMulCLM q 1) A
    (flat_isSmoothOn _ (hU.preimage (quaternionAffineMap_contDiff c q).continuous)) (flat_isSmoothOn U hU)
    (quaternionAffineMap_contDiff c q).contDiffOn (fun _ h => h)
    (fun x _ => by rw [fderiv_quaternionAffineMap]; ext v; rfl) hA
  exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem fieldStrength_pullbackSimilarity (A : GaugePotential r s) (c : RealFourSpace) (q : ℍ) (U : Set RealFourSpace) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (y : RealFourSpace) (hy : quaternionAffineMap c q y ∈ U) :
    fieldStrength Frame.flat (pullbackSimilarity A c q) y =
      pullbackTensorMap (leftRightMulCLM q 1) (pullbackTensorMap (leftRightMulCLM q 1) (ContinuousLinearMap.id ℝ _)) (fieldStrength Frame.flat A (quaternionAffineMap c q y)) := by
  have h := (contDiffOn_fieldStrength_gaugeTransform_pullbackSimilarity A c q U hU hA).2.1 y hy
  apply PiLp.ext; intro i; apply PiLp.ext; intro j
  rw [show fieldStrength Frame.flat (pullbackSimilarity A c q) y i j = _ from h i j]
  simp [cotangentTensorMap_apply, matrixEntry, Finset.smul_sum, mul_smul]

theorem fieldStrength_flat_eq_neg_swap (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength Frame.flat A x j i = -fieldStrength Frame.flat A x i j := SelfDualFieldStrengthDivergence.fieldStrength_swap _ _ _ i j

end MonopoleEquations.QuaternionSimilarityPullback

namespace MonopoleEquations
open QuaternionSimilarityPullback

theorem similarityPullbackLaws_holds : SimilarityPullbackLaws := by
  intro r s A c q
  refine ⟨?_, fun t p => leftRightMulCLM_smul_left t p, norm_leftRightMulCLM_one_apply q, ?_, ?_⟩
  · intro x y
    rw [segmentParallelTransport_eq_parallelTransport, segmentParallelTransport_eq_parallelTransport]
    congr 1
    funext σ
    have h1 : quaternionAffineMap c q y - quaternionAffineMap c q x = leftRightMulCLM q 1 (y - x) := by simp [quaternionAffineMap, map_sub]
    have h2 : quaternionAffineMap c q x + σ • (quaternionAffineMap c q y - quaternionAffineMap c q x) = quaternionAffineMap c q (x + σ • (y - x)) := by
      rw [h1]; simp [quaternionAffineMap, map_add, map_smul, add_assoc]
    rw [h2, h1]
    exact contract_cotangentTensorMap_id _ _ _
  · intro U hU hA
    have pc := contDiffOn_fieldStrength_gaugeTransform_pullbackSimilarity A c q U hU hA
    refine ⟨pc.1, fun y hy => ?_, fun g hg y hy => pc.2.2 g hg hy⟩
    have hs := selfDualParts_cotangentTensorMap_leftRightMulCLM q (fieldStrength Frame.flat A (quaternionAffineMap c q y)) (fun i j => fieldStrength_flat_eq_neg_swap A _ i j)
    unfold antiSelfDualFieldStrength selfDualFieldStrength
    rw [fieldStrength_pullbackSimilarity A c q U hU hA y hy]
    exact hs
  · intro W _ _ f hq
    exact integral_comp_quaternionAffineMap f hq c

instance instFactPullbackProperties : Fact SimilarityPullbackLaws := ⟨similarityPullbackLaws_holds⟩

end MonopoleEquations
