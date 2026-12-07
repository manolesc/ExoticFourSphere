import MonopoleEquations.BubblingCompactness.IsometryChangeOfVariables
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem star_mul_self_and_mul_star_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  constructor
  · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem leftRightMulCLM_norm_det_and_inverse [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (∀ v, ‖leftRightMulCLM (star p) (star q) v‖ = ‖v‖) ∧ (leftRightMulCLM (star p) (star q)).det = 1 ∧
    (∀ v, ‖leftRightMulCLM p q v‖ = ‖v‖) ∧ leftRightMulCLM (star p) (star q) ∘L leftRightMulCLM p q = 1 ∧
    leftRightMulCLM p q ∘L leftRightMulCLM (star p) (star q) = 1 := by
  obtain ⟨hmul, h11, hiso, -⟩ := (Fact.out : LeftRightMulIsDoubleCover)
  have hp' : ‖star p‖ = 1 := by rw [norm_star]; exact hp
  have hq' : ‖star q‖ = 1 := by rw [norm_star]; exact hq
  refine ⟨(hiso _ _ hp' hq').1, (hiso _ _ hp' hq').2.1, (hiso _ _ hp hq).1, ?_, ?_⟩
  · change leftRightMulCLM (star p) (star q) * leftRightMulCLM p q = 1
    rw [← hmul, (star_mul_self_and_mul_star_of_norm_eq_one hp).1, (star_mul_self_and_mul_star_of_norm_eq_one hq).1, h11]
  · change leftRightMulCLM p q * leftRightMulCLM (star p) (star q) = 1
    rw [← hmul, (star_mul_self_and_mul_star_of_norm_eq_one hp).2, (star_mul_self_and_mul_star_of_norm_eq_one hq).2, h11]

abbrev constFrameChange (pq : ℍ × ℍ) : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (star pq.1) (star pq.2)

abbrev blowUpLinearPart (D : LocalConfiguration r s V) (z : RealFourSpace) (pq : ℍ × ℍ) : RealFourSpace →L[ℝ] RealFourSpace := D.frame z ∘L constFrameChange pq

abbrev constTransition (r s : ℕ) (pq : ℍ × ℍ) : RealFourSpace → SpinGaugeMonoid r s := fun _ => (pq.1, pq.2, 1)

theorem gaugeTransform_one (e : Frame) (A : GaugePotential r s) : gaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x
  ext i : 1
  simp [gaugeTransform, InfinitesimalGaugeAlgebra.adjointAction_one]

theorem constFrameChange_isInvertible [Fact LeftRightMulIsDoubleCover] {pq : ℍ × ℍ} (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) :
    (constFrameChange pq).IsInvertible := by
  obtain ⟨-, -, -, h1, h2⟩ := leftRightMulCLM_norm_det_and_inverse hp hq
  refine ⟨ContinuousLinearEquiv.equivOfInverse (constFrameChange pq) (leftRightMulCLM pq.1 pq.2) (fun v => ?_) (fun v => ?_),
    rfl⟩
  · exact congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) h2
  · exact congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) h1

theorem blowUpLinearPart_isInvertible [Fact LeftRightMulIsDoubleCover] (D : LocalConfiguration r s V) (z : RealFourSpace) {pq : ℍ × ℍ} (hez : (D.frame z).IsInvertible)
    (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) : (blowUpLinearPart D z pq).IsInvertible :=
  hez.comp (constFrameChange_isInvertible hp hq)

theorem blowUpLinearPart_det [Fact LeftRightMulIsDoubleCover] (D : LocalConfiguration r s V) (z : RealFourSpace) {pq : ℍ × ℍ} (hp : ‖pq.1‖ = 1)
    (hq : ‖pq.2‖ = 1) : (blowUpLinearPart D z pq).det = (D.frame z).det := by
  show LinearMap.det ((D.frame z : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (constFrameChange pq : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  rw [LinearMap.det_comp]
  have := (leftRightMulCLM_norm_det_and_inverse hp hq).2.1
  rw [ContinuousLinearMap.det] at this
  rw [this, mul_one]

theorem constTransition_mem_unitary {pq : ℍ × ℍ} (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) (x : RealFourSpace) :
    constTransition r s pq x ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff]
  refine ⟨Prod.ext (star_mul_self_and_mul_star_of_norm_eq_one hp).1 (Prod.ext (star_mul_self_and_mul_star_of_norm_eq_one hq).1 ?_), Prod.ext (star_mul_self_and_mul_star_of_norm_eq_one hp).2 (Prod.ext (star_mul_self_and_mul_star_of_norm_eq_one hq).2 ?_)⟩
  · simp
  · simp

theorem rescale_isSmooth (D : LocalConfiguration r s V) (x₀ : RealFourSpace) (ρ : ℝ) (h : D.IsSmooth) : (D.rescale x₀ ρ).IsSmooth := by
  have ha : ContDiff ℝ ∞ (fun y : RealFourSpace => x₀ + ρ • y) := by fun_prop
  refine ⟨⟨h.frame_isSmoothOn.isOpen.preimage ha.continuous, ?_, fun y hy => h.frame_isSmoothOn.isInvertible _ hy⟩, ?_, ?_⟩
  · exact h.frame_isSmoothOn.contDiffOn.comp ha.contDiffOn (fun _ hy => hy)
  · exact (h.potential_contDiffOn.comp ha.contDiffOn (fun _ hy => hy)).const_smul ρ
  · exact (h.spinor_contDiffOn.comp ha.contDiffOn (fun _ hy => hy)).const_smul ρ

theorem blowUp_frame_isSmoothOn [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ)
    (pq : ℍ × ℍ) (hD : D.IsSmooth) (hez : (D.frame z).IsInvertible) (hlam : 0 < lam) (hp : ‖pq.1‖ = 1)
    (hq : ‖pq.2‖ = 1) : (D.blowUp P z lam pq).frame.IsSmoothOn (D.blowUp P z lam pq).domain := by
  have h := (Fact.out : CovariantJetBlowUpScaling) ℝ D.frame D.domain 0 0 z lam (blowUpLinearPart D z pq) (constFrameChange pq) hD.frame_isSmoothOn contDiffOn_const
    contDiffOn_const hlam (blowUpLinearPart_isInvertible D z hez hp hq) (leftRightMulCLM_norm_det_and_inverse hp hq).1
  exact h.1

theorem blowUp_isSmooth [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ)
    (pq : ℍ × ℍ) (hD : D.IsSmooth) (hez : (D.frame z).IsInvertible) (hlam : 0 < lam) (hp : ‖pq.1‖ = 1)
    (hq : ‖pq.2‖ = 1) : (D.blowUp P z lam pq).IsSmooth := by
  have hψ : ContDiff ℝ ∞ (blowUpMap D.frame z lam pq) := by
    have : blowUpMap D.frame z lam pq = fun y => z + lam • blowUpLinearPart D z pq y := rfl
    rw [this]; fun_prop
  refine ⟨blowUp_frame_isSmoothOn P D z lam pq hD hez hlam hp hq, ?_, ?_⟩
  · exact ((pullbackTensorMap (constFrameChange pq) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))).contDiff.comp_contDiffOn
      (hD.potential_contDiffOn.comp hψ.contDiffOn (fun _ hy => hy))).const_smul lam
  · exact ((P.quaternionMul pq.1).contDiff.comp_contDiffOn
      (hD.spinor_contDiffOn.comp hψ.contDiffOn (fun _ hy => hy))).const_smul lam

theorem blowUp_isTransition [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ)
    (pq : ℍ × ℍ) (hD : D.IsSmooth) (hez : (D.frame z).IsInvertible) (hlam : 0 < lam) (hp : ‖pq.1‖ = 1)
    (hq : ‖pq.2‖ = 1) : IsTransition (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).domain (D.rescale z lam).frame
      (D.rescale z lam).domain (fun y => blowUpLinearPart D z pq y) (constTransition r s pq) := by
  have hL := blowUpLinearPart_isInvertible D z hez hp hq
  refine ⟨⟨blowUp_frame_isSmoothOn P D z lam pq hD hez hlam hp hq, (rescale_isSmooth D z lam hD).frame_isSmoothOn,
    (blowUpLinearPart D z pq).contDiff.contDiffOn, fun y hy => hy, fun x _ v => (leftRightMulCLM_norm_det_and_inverse hp hq).1 v,
    fun x _ => ?_⟩, contDiffOn_const, fun x _ => constTransition_mem_unitary hp hq x⟩
  rw [ContinuousLinearMap.fderiv]
  show blowUpLinearPart D z pq ∘L ((blowUpLinearPart D z pq).inverse ∘L D.frame (blowUpMap D.frame z lam pq x) ∘L constFrameChange pq) = _
  rw [← ContinuousLinearMap.comp_assoc, hL.self_comp_inverse, ContinuousLinearMap.id_comp]
  rfl

theorem blowUp_potential (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (x : RealFourSpace) :
    (D.blowUp P z lam pq).potential x = transitionPotential (D.blowUp P z lam pq).frame (fun y => blowUpLinearPart D z pq y) (constTransition r s pq)
      (D.rescale z lam).potential x := by
  show _ = gaugeTransform _ (fun _ => (1 : GaugeAmbientAlgebra r s)) _ x
  rw [gaugeTransform_one]
  show lam • pullbackTensorMap (constFrameChange pq) (ContinuousLinearMap.id ℝ _) (D.potential (blowUpMap D.frame z lam pq x)) =
    pullbackTensorMap (constFrameChange pq) (ContinuousLinearMap.id ℝ _) (lam • D.potential (z + lam • blowUpLinearPart D z pq x))
  rw [map_smul]; rfl

theorem blowUp_spinor_apply (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ)
    (x : RealFourSpace) : (D.blowUp P z lam pq).spinor x = P.positiveAction (constTransition r s pq x) ((D.rescale z lam).spinor (blowUpLinearPart D z pq x)) := by
  show lam • P.quaternionMul pq.1 (D.spinor (blowUpMap D.frame z lam pq x)) =
    (P.quaternionMul pq.1 * P.groupAction 1) (lam • D.spinor (z + lam • blowUpLinearPart D z pq x))
  rw [hP.groupAction_one, mul_one, map_smul]; rfl

end BlowUpRescaling
end MonopoleEquations
