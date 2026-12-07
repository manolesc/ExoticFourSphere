import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Set
noncomputable section
namespace MonopoleEquations
namespace ScaledFrameOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev scaledFrame (lam : ℝ) (e : Frame) : Frame := fun x => lam • e x

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem basisVector_scaledFrame (lam : ℝ) (e : Frame) (i : Fin 4) (x : RealFourSpace) : (scaledFrame lam e).basisVector i x = lam • e.basisVector i x := rfl

theorem directionalDeriv_scaledFrame (lam : ℝ) (e : Frame) (i : Fin 4) (f : RealFourSpace → A) (x : RealFourSpace) :
    (scaledFrame lam e).directionalDeriv i f x = lam • e.directionalDeriv i f x := by
  simp only [Frame.directionalDeriv, basisVector_scaledFrame, map_smul]

theorem fderiv_const_smul_comp_eq (c : ℝ) (f : RealFourSpace → A) (x : RealFourSpace) :
    fderiv ℝ (fun y => c • f y) x = c • fderiv ℝ f x := by
  have : (fun y => c • f y) = c • f := rfl
  rw [this, fderiv_const_smul_field]; rfl

theorem directionalDeriv_const_smul (e : Frame) (c : ℝ) (i : Fin 4) (f : RealFourSpace → A) (x : RealFourSpace) :
    e.directionalDeriv i (fun y => c • f y) x = c • e.directionalDeriv i f x := by
  simp only [Frame.directionalDeriv, fderiv_const_smul_comp_eq, ContinuousLinearMap.smul_apply]
end

theorem inverse_smul_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (T : RealFourSpace →L[ℝ] RealFourSpace) :
    (lam • T).inverse = lam⁻¹ • T.inverse := by
  by_cases h : T.IsInvertible
  · apply ContinuousLinearMap.inverse_eq
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        mul_inv_cancel₀ hlam, one_smul, h.self_comp_inverse]
    · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        inv_mul_cancel₀ hlam, one_smul, h.inverse_comp_self]
  · have h' : ¬ (lam • T).IsInvertible := by
      intro h2
      apply h
      refine ContinuousLinearMap.IsInvertible.of_inverse (g := lam • (lam • T).inverse) ?_ ?_
      · have := h2.self_comp_inverse
        rw [ContinuousLinearMap.smul_comp] at this
        rw [ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp]; exact this
      · have := h2.inverse_comp_self
        rw [ContinuousLinearMap.comp_smul] at this
        rw [ContinuousLinearMap.smul_comp]; exact this
    rw [ContinuousLinearMap.inverse_of_not_isInvertible h, ContinuousLinearMap.inverse_of_not_isInvertible h',
      smul_zero]

theorem coframe_scaledFrame {lam : ℝ} (hlam : lam ≠ 0) (e : Frame) (x : RealFourSpace) : (scaledFrame lam e).coframe x = lam⁻¹ • e.coframe x :=
  inverse_smul_of_ne_zero hlam (e x)

theorem structureCoeff_scaledFrame {lam : ℝ} (hlam : lam ≠ 0) (e : Frame) (i j k : Fin 4) (x : RealFourSpace) :
    (scaledFrame lam e).structureCoeff i j k x = lam * e.structureCoeff i j k x := by
  have hv : ∀ i, (scaledFrame lam e).basisVector i = fun y => lam • e.basisVector i y := fun i => rfl
  have hb : VectorField.lieBracket ℝ ((scaledFrame lam e).basisVector i) ((scaledFrame lam e).basisVector j) x =
      (lam * lam) • VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x := by
    rw [hv, hv]
    simp only [VectorField.lieBracket, fderiv_const_smul_comp_eq, ContinuousLinearMap.smul_apply, map_smul,
      smul_sub, smul_smul]
  simp only [Frame.structureCoeff, coframe_scaledFrame hlam, hb, ContinuousLinearMap.smul_apply, map_smul, PiLp.smul_apply,
    smul_eq_mul]
  field_simp

theorem connectionCoeff_scaledFrame {lam : ℝ} (hlam : lam ≠ 0) (e : Frame) (i j k : Fin 4) (x : RealFourSpace) :
    (scaledFrame lam e).connectionCoeff i j k x = lam * e.connectionCoeff i j k x := by
  simp only [Frame.connectionCoeff, structureCoeff_scaledFrame hlam]; ring

theorem selfDualConnectionForm_scaledFrame {lam : ℝ} (hlam : lam ≠ 0) (e : Frame) (x : RealFourSpace) (i : Fin 4) :
    (scaledFrame lam e).selfDualConnectionForm x i = lam • e.selfDualConnectionForm x i := by
  simp only [Frame.selfDualConnectionForm, connectionCoeff_scaledFrame hlam, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

theorem antiSelfDualConnectionForm_scaledFrame {lam : ℝ} (hlam : lam ≠ 0) (e : Frame) (x : RealFourSpace) (i : Fin 4) :
    (scaledFrame lam e).antiSelfDualConnectionForm x i = lam • e.antiSelfDualConnectionForm x i := by
  simp only [Frame.antiSelfDualConnectionForm, connectionCoeff_scaledFrame hlam, Finset.smul_sum, smul_smul, smul_neg]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

end ScaledFrameOperators

namespace ScaledFrameOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem orthogonalSum_ext {a b : OrthogonalSum W W'} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem imCoords_smul (c : ℝ) (p : ℍ) (a : Fin 3) : imCoords (c • p) a = c * imCoords p a := by
  fin_cases a <;> simp [imCoords]

theorem cotangentTensor_smul {lam : ℝ} {Γ Γ' : Connection W} {e e' : Frame} (h : ∀ x i, Γ' x i = lam • Γ x i)
    (hl : ∀ i j k x, e'.connectionCoeff i j k x = lam * e.connectionCoeff i j k x) (x : RealFourSpace) (i : Fin 4) :
    Γ'.cotangentTensor e' x i = lam • Γ.cotangentTensor e x i := by
  ext1 w
  refine PiLp.ext fun j => ?_
  simp [Connection.cotangentTensor, h, hl, piLpCLM_apply, Finset.smul_sum, smul_smul, smul_sub]

theorem imaginaryTensor_smul {lam : ℝ} {Γ Γ' : Connection W} {sp sp' : RealFourSpace → Fin 4 → ℍ}
    (h : ∀ x i, Γ' x i = lam • Γ x i) (hs : ∀ x i, sp' x i = lam • sp x i) (x : RealFourSpace) (i : Fin 4) :
    Γ'.imaginaryTensor sp' x i = lam • Γ.imaginaryTensor sp x i := by
  ext1 w
  refine PiLp.ext fun a => ?_
  simp only [Connection.imaginaryTensor, h, hs, piLpCLM_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply,
    smul_mul_assoc, mul_smul_comm, ← smul_sub, imCoords_smul, smul_add, Finset.smul_sum, smul_smul]

theorem orthogonalSum_apply_eq_smul_of_eq_smul {lam : ℝ} {Γ1 Γ1' : Connection W} {Γ2 Γ2' : Connection W'} (h1 : ∀ x i, Γ1' x i = lam • Γ1 x i)
    (h2 : ∀ x i, Γ2' x i = lam • Γ2 x i) (x : RealFourSpace) (i : Fin 4) :
    (Γ1'.orthogonalSum Γ2') x i = lam • (Γ1.orthogonalSum Γ2) x i := by
  ext1 v
  refine orthogonalSum_ext ?_ ?_
  · show (Γ1' x i) v.fst = (lam • (Γ1.orthogonalSum Γ2) x i v).fst
    rw [h1]; rfl
  · show (Γ2' x i) v.snd = (lam • (Γ1.orthogonalSum Γ2) x i v).snd
    rw [h2]; rfl

theorem covariantDerivAlong_scaledFrame_of_eq_smul {lam : ℝ} {e : Frame} {Γ Γ' : Connection W} (h : ∀ x i, Γ' x i = lam • Γ x i)
    (i : Fin 4) (u : RealFourSpace → W) (x : RealFourSpace) : covariantDerivAlong (scaledFrame lam e) Γ' i u x = lam • covariantDerivAlong e Γ i u x := by
  simp only [covariantDerivAlong, directionalDeriv_scaledFrame, h, ContinuousLinearMap.smul_apply, smul_add]

theorem firstOrderOperator_scaledFrame_of_eq_smul {lam : ℝ} {e : Frame} {Γ Γ' : Connection W} (h : ∀ x i, Γ' x i = lam • Γ x i)
    (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator (scaledFrame lam e) Γ' γ u x = lam • covariantFirstOrderOperator e Γ γ u x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong_scaledFrame_of_eq_smul h, map_smul, Finset.smul_sum]
end

section
variable {lam : ℝ} (hlam : lam ≠ 0) (e : Frame) (A : GaugePotential r s)
include hlam

theorem adjointConnection_smul (x : RealFourSpace) (i : Fin 4) : adjointConnection (lam • A) x i = lam • adjointConnection A x i := by
  simp only [adjointConnection, Pi.smul_apply, PiLp.smul_apply, map_smul]

theorem positiveSpinorConnection_scaledFrame_smul (P : QuaternionicRepresentation r s V) (x : RealFourSpace) (i : Fin 4) :
    P.positiveSpinorConnection (scaledFrame lam e) (lam • A) x i = lam • P.positiveSpinorConnection e A x i := by
  simp only [QuaternionicRepresentation.positiveSpinorConnection, selfDualConnectionForm_scaledFrame hlam, Pi.smul_apply, PiLp.smul_apply, map_smul, smul_add]

theorem negativeSpinorConnection_scaledFrame_smul (P : QuaternionicRepresentation r s V) (x : RealFourSpace) (i : Fin 4) :
    P.negativeSpinorConnection (scaledFrame lam e) (lam • A) x i = lam • P.negativeSpinorConnection e A x i := by
  simp only [QuaternionicRepresentation.negativeSpinorConnection, antiSelfDualConnectionForm_scaledFrame hlam, Pi.smul_apply, PiLp.smul_apply, map_smul, smul_add]

theorem cotangentTensor_adjointConnection_scaledFrame_smul (x : RealFourSpace) (i : Fin 4) :
    (adjointConnection (lam • A)).cotangentTensor (scaledFrame lam e) x i = lam • (adjointConnection A).cotangentTensor e x i :=
  cotangentTensor_smul (adjointConnection_smul hlam A) (fun i j k x => connectionCoeff_scaledFrame hlam e i j k x) x i

theorem domainFiberConnection_scaledFrame_smul (P : QuaternionicRepresentation r s V) (x : RealFourSpace) (i : Fin 4) :
    P.domainFiberConnection (scaledFrame lam e) (lam • A) x i = lam • P.domainFiberConnection e A x i :=
  orthogonalSum_apply_eq_smul_of_eq_smul (positiveSpinorConnection_scaledFrame_smul hlam e A P) (orthogonalSum_apply_eq_smul_of_eq_smul (adjointConnection_smul hlam A)
    (imaginaryTensor_smul (adjointConnection_smul hlam A) (selfDualConnectionForm_scaledFrame hlam e))) x i

theorem chiralOperatorAdjoint_scaledFrame_smul (P : QuaternionicRepresentation r s V) (Ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperatorAdjoint (scaledFrame lam e) (lam • A) Ψ x = lam • P.chiralOperatorAdjoint e A Ψ x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, firstOrderOperator_scaledFrame_of_eq_smul (negativeSpinorConnection_scaledFrame_smul hlam e A P), smul_neg]

theorem codiffSelfDualOperator_scaledFrame_smul (a : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) :
    codiffSelfDualOperator (scaledFrame lam e) (adjointConnection (lam • A)) a x = lam • codiffSelfDualOperator e (adjointConnection A) a x :=
  firstOrderOperator_scaledFrame_of_eq_smul (cotangentTensor_adjointConnection_scaledFrame_smul hlam e A) _ a x

theorem adjointChiralCodiffOperator_scaledFrame_smul (P : QuaternionicRepresentation r s V) (χ : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator (scaledFrame lam e) (lam • A) χ x = lam • P.adjointChiralCodiffOperator e A χ x := by
  refine orthogonalSum_ext ?_ ?_
  · show P.chiralOperatorAdjoint (scaledFrame lam e) (lam • A) _ x = (lam • P.adjointChiralCodiffOperator e A χ x).fst
    rw [chiralOperatorAdjoint_scaledFrame_smul hlam]; rfl
  · show codiffSelfDualOperator (scaledFrame lam e) (adjointConnection (lam • A)) _ x = (lam • P.adjointChiralCodiffOperator e A χ x).snd
    rw [codiffSelfDualOperator_scaledFrame_smul hlam]; rfl

theorem fieldStrength_scaledFrame_smul (x : RealFourSpace) : fieldStrength (scaledFrame lam e) (lam • A) x = lam ^ 2 • fieldStrength e A x := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [fieldStrength, PiLp.smul_apply, Pi.smul_apply, directionalDeriv_scaledFrame, directionalDeriv_const_smul, structureCoeff_scaledFrame hlam, map_smul,
    ContinuousLinearMap.smul_apply, smul_sub, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1
    · rw [sq]
    · rw [sq]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring

theorem antiSelfDualFieldStrength_scaledFrame_smul (x : RealFourSpace) : antiSelfDualFieldStrength (scaledFrame lam e) (lam • A) x = lam ^ 2 • antiSelfDualFieldStrength e A x := by
  simp only [antiSelfDualFieldStrength, fieldStrength_scaledFrame_smul hlam, map_smul]
end

end ScaledFrameOperators
end MonopoleEquations
