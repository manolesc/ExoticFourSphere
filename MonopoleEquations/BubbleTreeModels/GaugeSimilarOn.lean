import MonopoleEquations.BubbleTreeModels.SimilarityParameterMeasure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSimilarityInvariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure IsGaugeSimilarOn (P : QuaternionicRepresentation r s V) {n : ℕ} (Λ Λ' : ChartPotentialData r s V n) (U : Set RealFourSpace) (w : RealFourSpace × ℝ × ℍ) (k : ℍ)
    (u : RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  isOpen : IsOpen U
  isSimilarityParameter : IsSimilarityParameter w
  norm_rotation_eq_one : ‖k‖ = 1
  isSmoothUnitaryOn : IsSmoothUnitaryOn u U
  segmentParallelTransport_eq : ∀ x ∈ U, ∀ y ∈ U, segmentParallelTransport Λ.potential x y = u y * segmentParallelTransport Λ'.potential (similarityMap w x) (similarityMap w y) * star (u x)
  frame_similarityMap : ∀ y x, Λ'.frame (similarityMap w y) (leftRightMulCLM k 1 x) = leftRightMulCLM w.2.2 1 (Λ.frame y x)
  innerCutoff_similarityMap : ∀ y, Λ'.innerCutoff (similarityMap w y) = Λ.innerCutoff y
  outerCutoff_similarityMap : ∀ y, Λ'.outerCutoff (similarityMap w y) = Λ.outerCutoff y
  mem_of_innerCutoff_ne_zero : ∀ y, Λ.innerCutoff y ≠ 0 → y ∈ U
  mem_of_outerCutoff_ne_zero : ∀ y, Λ.outerCutoff y ≠ 0 → y ∈ U
  energyFunctional_eq_comp_similarityMap : ∀ φ, Λ'.energyFunctional φ = Λ.energyFunctional fun y => φ (similarityMap w y)
  sum_sq_energyFunctional_rotate_eq : ∀ y lam, ∑ m, Λ.energyFunctional (fun x => unitBallBump (Λ.rescaledCoord y lam x) * leftRightMulCLM k 1 (Λ.rescaledCoord y lam x) m) ^ 2 =
    ∑ m, Λ.energyFunctional (fun x => unitBallBump (Λ.rescaledCoord y lam x) * Λ.rescaledCoord y lam x m) ^ 2
  localSections_eq_smul_groupAction : ∀ j, ∀ y ∈ U, Λ.localSections j y = w.2.1 ^ 2 • P.groupAction (u y) (Λ'.localSections j (similarityMap w y))

theorem similarityMap_sub (w : RealFourSpace × ℝ × ℍ) (x y : RealFourSpace) :
    similarityMap w x - similarityMap w y = w.2.1 • leftRightMulCLM w.2.2 1 (x - y) := by
  simp [similarityMap, smul_sub]
theorem similarityMap_add (w : RealFourSpace × ℝ × ℍ) (x y : RealFourSpace) :
    similarityMap w (x + y) = similarityMap w x + w.2.1 • leftRightMulCLM w.2.2 1 y := by
  simp [similarityMap, add_assoc]
theorem quaternion_norm_one : ‖(1 : ℍ)‖ = 1 := norm_one
theorem smulLeftRightMulEquiv_apply [Fact LeftRightMulIsDoubleCover] {c : ℝ} (hc : c ≠ 0) {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (x : RealFourSpace) :
    smulLeftRightMulEquiv hc hp hq x = c • leftRightMulCLM p q x := rfl
theorem star_mul_mul_cancel_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : GaugeAmbientAlgebra r s) : star g * (g * a) = a := by
  rw [← mul_assoc, (Unitary.mem_iff.1 hg).1, one_mul]

def RadialGaugesCorrespond {n : ℕ} (Λ Λ' : ChartPotentialData r s V n) (U : Set RealFourSpace) (w : RealFourSpace × ℝ × ℍ) (u : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace)
    (g : GaugeGroup r s) (y' : RealFourSpace) (g' : GaugeGroup r s) : Prop :=
  ∀ x ∈ U, Λ.radialGauge y g x = u x * Λ'.radialGauge y' g' (similarityMap w x)

namespace IsGaugeSimilarOn
variable [Fact LeftRightMulIsDoubleCover] {P : QuaternionicRepresentation r s V} {n : ℕ} {Λ Λ' : ChartPotentialData r s V n} {U : Set RealFourSpace} {w : RealFourSpace × ℝ × ℍ} {k : ℍ}
  {u : RealFourSpace → GaugeAmbientAlgebra r s} (I : IsGaugeSimilarOn P Λ Λ' U w k u)
include I

theorem frame_similarityMap_eq (y : RealFourSpace) : Λ'.frame (similarityMap w y) = (smulLeftRightMulEquiv one_ne_zero I.isSimilarityParameter.2 quaternion_norm_one : RealFourSpace →L[ℝ] RealFourSpace) ∘L
    (Λ.frame y ∘L ((smulLeftRightMulEquiv one_ne_zero I.norm_rotation_eq_one quaternion_norm_one).symm : RealFourSpace →L[ℝ] RealFourSpace)) := by
  ext1 x
  obtain ⟨x, rfl⟩ := (smulLeftRightMulEquiv one_ne_zero I.norm_rotation_eq_one quaternion_norm_one).surjective x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  simp only [smulLeftRightMulEquiv_apply, one_smul, I.frame_similarityMap]

theorem inverse_frame_similarityMap_apply (y x : RealFourSpace) :
    (Λ'.frame (similarityMap w y)).inverse (leftRightMulCLM w.2.2 1 x) = leftRightMulCLM k 1 ((Λ.frame y).inverse x) := by
  have : leftRightMulCLM w.2.2 1 x = smulLeftRightMulEquiv one_ne_zero I.isSimilarityParameter.2 quaternion_norm_one x := by simp [smulLeftRightMulEquiv_apply]
  rw [I.frame_similarityMap_eq, this, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_symm]
  rw [smulLeftRightMulEquiv_apply, one_smul]

theorem volumeDensity_similarityMap (y : RealFourSpace) : Λ'.frame.volumeDensity (similarityMap w y) = Λ.frame.volumeDensity y := by
  have h : Λ'.frame (similarityMap w y) ∘L leftRightMulCLM k 1 = leftRightMulCLM w.2.2 1 ∘L Λ.frame y := by ext1 x; exact I.frame_similarityMap y x
  have h2 := congrArg (fun f : RealFourSpace →L[ℝ] RealFourSpace => LinearMap.det (f : RealFourSpace →ₗ[ℝ] RealFourSpace)) h
  have a1 := det_leftRightMulCLM I.norm_rotation_eq_one quaternion_norm_one
  have a2 := det_leftRightMulCLM I.isSimilarityParameter.2 quaternion_norm_one
  simp only [ContinuousLinearMap.det] at a1 a2
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, a1, a2, mul_one, one_mul] at h2
  simp only [Frame.volumeDensity, ContinuousLinearMap.det, h2]

theorem rescaledCoord_similarityMap (y : RealFourSpace) (lam : ℝ) (x : RealFourSpace) :
    Λ'.rescaledCoord (similarityMap w y) (w.2.1 * lam) (similarityMap w x) = leftRightMulCLM k 1 (Λ.rescaledCoord y lam x) := by
  simp only [ChartPotentialData.rescaledCoord, similarityMap_sub, map_smul, I.inverse_frame_similarityMap_apply, smul_smul]
  congr 1
  have := I.isSimilarityParameter.1.ne'
  rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ this, one_mul]

theorem unitBallBump_leftRightMulCLM_apply (x : RealFourSpace) : unitBallBump (leftRightMulCLM k 1 x) = unitBallBump x := by simp only [unitBallBump, norm_leftRightMulCLM_apply I.norm_rotation_eq_one quaternion_norm_one]

theorem localMass_similarityMap (y : RealFourSpace) (lam : ℝ) : Λ'.localMass (similarityMap w y) (w.2.1 * lam) = Λ.localMass y lam := by
  simp only [ChartPotentialData.localMass, I.energyFunctional_eq_comp_similarityMap, I.rescaledCoord_similarityMap, I.unitBallBump_leftRightMulCLM_apply]

theorem energySpread_similarityMap (y : RealFourSpace) (lam : ℝ) : Λ'.energySpread (similarityMap w y) (w.2.1 * lam) = Λ.energySpread y lam := by
  simp only [ChartPotentialData.energySpread, I.localMass_similarityMap, I.energyFunctional_eq_comp_similarityMap, I.rescaledCoord_similarityMap, I.unitBallBump_leftRightMulCLM_apply, norm_leftRightMulCLM_apply I.norm_rotation_eq_one quaternion_norm_one, I.sum_sq_energyFunctional_rotate_eq]

theorem radialGaugesCorrespond_of_eq {y y' : RealFourSpace} {g g' : GaugeGroup r s} (hy : y ∈ U) (e1 : y' = similarityMap w y)
    (e2 : g'.1 = star (u y) * g.1) : RadialGaugesCorrespond Λ Λ' U w u y g y' g' := fun x hx => by
  simp only [ChartPotentialData.radialGauge, e1, e2, I.segmentParallelTransport_eq y hy x hx, mul_assoc]

theorem linearPart_eq_of_correspondingParameters {ξ ξ' : BubbleParameters r s} (h : CorrespondingParameters U w k u ξ ξ') :
    Λ'.linearPart ξ' = (smulLeftRightMulEquiv I.isSimilarityParameter.1.ne' I.isSimilarityParameter.2 quaternion_norm_one : RealFourSpace →L[ℝ] RealFourSpace) ∘L Λ.linearPart ξ := by
  ext1 x
  have : leftRightMulCLM (k * ξ.2.2.1.1.1 0) 1 x = leftRightMulCLM k 1 (leftRightMulCLM (ξ.2.2.1.1.1 0) 1 x) := by rw [leftRightMulCLM_apply_leftRightMulCLM, mul_one]
  simp only [ChartPotentialData.linearPart, h.1, h.2.1, h.2.2.1, ContinuousLinearMap.comp_apply,
    smul_apply, this, I.frame_similarityMap, ContinuousLinearEquiv.coe_coe, smulLeftRightMulEquiv_apply, map_smul,
    smul_smul, mul_comm]

theorem affineChart_eq_of_correspondingParameters {ξ ξ' : BubbleParameters r s} (h : CorrespondingParameters U w k u ξ ξ') (z : RealFourSpace) : Λ'.affineChart ξ' z = similarityMap w (Λ.affineChart ξ z) := by
  simp only [ChartPotentialData.affineChart, I.linearPart_eq_of_correspondingParameters h, h.1, similarityMap_add]; rfl

theorem inverse_linearPart_sub_eq_of_correspondingParameters {ξ ξ' : BubbleParameters r s} (h : CorrespondingParameters U w k u ξ ξ') (x : RealFourSpace) :
    (Λ'.linearPart ξ').inverse (similarityMap w x - ξ'.1) = (Λ.linearPart ξ).inverse (x - ξ.1) := by
  rw [I.linearPart_eq_of_correspondingParameters h, h.1, similarityMap_sub, ← smulLeftRightMulEquiv_apply I.isSimilarityParameter.1.ne' I.isSimilarityParameter.2 quaternion_norm_one]
  simp

theorem algebraPairing_eq {y y' : RealFourSpace} {g g' : GaugeGroup r s} (h : RadialGaugesCorrespond Λ Λ' U w u y g y' g') {κ κ' : RealFourSpace → RealFourSpace}
    (hκ : ∀ z, κ' z = similarityMap w (κ z)) (φ : RealFourSpace × RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) :
    Λ.holonomyPairing y g κ φ ℓ = Λ'.holonomyPairing y' g' κ' φ ℓ := by
  unfold ChartPotentialData.holonomyPairing
  congr 1
  funext q
  simp only [hκ, I.outerCutoff_similarityMap]
  by_cases h1 : Λ.outerCutoff (κ q.1) = 0
  · simp [h1]
  by_cases h2 : Λ.outerCutoff (κ q.2) = 0
  · simp [h2]
  have m1 := I.mem_of_outerCutoff_ne_zero _ h1
  have m2 := I.mem_of_outerCutoff_ne_zero _ h2
  rw [h _ m1, h _ m2, I.segmentParallelTransport_eq _ m1 _ m2]
  simp only [star_mul, mul_assoc, star_mul_mul_cancel_of_mem_unitary (I.isSmoothUnitaryOn.mem_unitary _ m1), star_mul_mul_cancel_of_mem_unitary (I.isSmoothUnitaryOn.mem_unitary _ m2)]

theorem sectionPairing_eq (hP : P.IsQuaternionicUnitary) {y y' : RealFourSpace} {g g' : GaugeGroup r s} (h : RadialGaugesCorrespond Λ Λ' U w u y g y' g') {κ κ' : RealFourSpace → RealFourSpace}
    (hκ : ∀ z, κ' z = similarityMap w (κ z)) {f f' : RealFourSpace → V} {b c c' : ℝ}
    (hf : ∀ y ∈ U, f y = b • P.groupAction (u y) (f' (similarityMap w y))) (hc : c' = c * b) (φ : RealFourSpace → ℝ) (v : V) :
    Λ.sectionPairing P y g κ c f φ v = Λ'.sectionPairing P y' g' κ' c' f' φ v := by
  unfold ChartPotentialData.sectionPairing
  congr 1
  funext q
  simp only [hκ, I.outerCutoff_similarityMap]
  by_cases h1 : Λ.outerCutoff (κ q) = 0
  · simp [h1]
  have m1 := I.mem_of_outerCutoff_ne_zero _ h1
  have e : P.groupAction (star (u (κ q) * Λ'.radialGauge y' g' (similarityMap w (κ q)))) (P.groupAction (u (κ q)) (f' (similarityMap w (κ q)))) =
      P.groupAction (star (Λ'.radialGauge y' g' (similarityMap w (κ q)))) (f' (similarityMap w (κ q))) := by
    rw [← mul_apply_eq_comp, ← hP.groupAction_mul, star_mul, mul_assoc,
      (Unitary.mem_iff.1 (I.isSmoothUnitaryOn.mem_unitary _ m1)).1, mul_one]
  rw [h _ m1, hf _ m1, map_smul, e, inner_smul_right, hc]
  ring

theorem outerCutoff_smul_star_radialGauge_mul_eq {y y' p p' : RealFourSpace} {g g' q q' : GaugeGroup r s} (h : RadialGaugesCorrespond Λ Λ' U w u y g y' g')
    (h' : RadialGaugesCorrespond Λ Λ' U w u p q p' q') (x : RealFourSpace) :
    Λ.outerCutoff x • (star (Λ.radialGauge y g x) * Λ.radialGauge p q x) =
      Λ'.outerCutoff (similarityMap w x) • (star (Λ'.radialGauge y' g' (similarityMap w x)) * Λ'.radialGauge p' q' (similarityMap w x)) := by
  rw [I.outerCutoff_similarityMap]
  by_cases h1 : Λ.outerCutoff x = 0
  · simp [h1]
  have m1 := I.mem_of_outerCutoff_ne_zero _ h1
  rw [h _ m1, h' _ m1]
  simp only [star_mul, mul_assoc, star_mul_mul_cancel_of_mem_unitary (I.isSmoothUnitaryOn.mem_unitary _ m1)]
end IsGaugeSimilarOn

end GaugeSimilarityInvariance
end MonopoleEquations
