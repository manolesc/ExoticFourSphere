import MonopoleEquations.BubblingCompactness.BlowUpConfiguration
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contDiffOn_potential_apply {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => A y i) U :=
  (contDiffOn_piLp 2).1 hA i

theorem positiveSpinorConnection_contDiffOn (P : QuaternionicRepresentation r s V) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (P.positiveSpinorConnection e A) U :=
  contDiffOn_pi.2 fun i => (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)).add
    (P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i))

theorem fieldStrengthNormSq_eq_norm_sq (D : LocalConfiguration r s V) (x : RealFourSpace) : D.fieldStrengthNormSq x = ‖fieldStrength D.frame D.potential x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

section
variable [FiniteDimensional ℝ V] [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] [Fact RescalingProperties] [Fact FieldEquationTransitionCovariance]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ)
  (pq : ℍ × ℍ) (hD : D.IsSmooth) (hez : (D.frame z).IsInvertible) (hlam : 0 < lam) (hp : ‖pq.1‖ = 1)
  (hq : ‖pq.2‖ = 1)
include hP hD hez hlam hp hq

theorem fieldStrength_rescale (w : RealFourSpace) : fieldStrength (D.rescale z lam).frame (D.rescale z lam).potential w =
    lam ^ 2 • fieldStrength D.frame D.potential (z + lam • w) := by
  have hR := ((Fact.out : RescalingProperties) r s V P (fun _ => 0) hP D z lam hlam).2.2.2.2.1
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have := hR i j w
  simp only [LocalConfiguration.fieldStrengthComponent] at this
  rw [this]; rfl

theorem fieldStrength_blowUp (y : RealFourSpace) (hy : y ∈ (D.blowUp P z lam pq).domain) :
    fieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential y =
      lam ^ 2 • pullbackTensorMap (constFrameChange pq) (pullbackTensorMap (constFrameChange pq) 1) (fieldStrength D.frame D.potential (blowUpMap D.frame z lam pq y)) ∧
    selfDualFieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential y =
      lam ^ 2 • selfDualTensorMap pq.1 1 (selfDualFieldStrength D.frame D.potential (blowUpMap D.frame z lam pq y)) ∧
    antiSelfDualFieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential y =
      lam ^ 2 • selfDualTensorMap pq.2 1 (antiSelfDualFieldStrength D.frame D.potential (blowUpMap D.frame z lam pq y)) ∧
    ‖fieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential y‖ =
      lam ^ 2 * ‖fieldStrength D.frame D.potential (blowUpMap D.frame z lam pq y)‖ := by
  have hT := blowUp_isTransition P D z lam pq hD hez hlam hp hq
  have h := (Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition hT (rescale_isSmooth D z lam hD).potential_contDiffOn
    (fun x _ => blowUp_potential P D z lam pq x) y hy
  have hg : InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (constTransition r s pq) y) = 1 := InfinitesimalGaugeAlgebra.adjointAction_one
  have hr := fieldStrength_rescale P hP D z lam pq hD hez hlam hp hq (blowUpLinearPart D z pq y)
  obtain ⟨h1, h2, h3, -, -, -, h7⟩ := h
  rw [hg] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hr, map_smul]; rfl
  · rw [h2]
    show selfDualTensorMap pq.1 1 (selfDualComponents _ (fieldStrength (D.rescale z lam).frame (D.rescale z lam).potential (blowUpLinearPart D z pq y))) = _
    rw [hr, map_smul, map_smul]; rfl
  · rw [h3]
    show selfDualTensorMap pq.2 1 (antiSelfDualComponents _ (fieldStrength (D.rescale z lam).frame (D.rescale z lam).potential (blowUpLinearPart D z pq y))) = _
    rw [hr, map_smul, map_smul]; rfl
  · rw [h7, hr, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl

theorem equations_blowUp (y : RealFourSpace) (hy : y ∈ (D.blowUp P z lam pq).domain) :
    P.curvatureResidual τ (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential (D.blowUp P z lam pq).spinor y =
      lam ^ 2 • selfDualTensorMap pq.1 1 (P.curvatureResidual τ D.frame D.potential D.spinor (blowUpMap D.frame z lam pq y)) ∧
    P.chiralOperator (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential (D.blowUp P z lam pq).spinor y =
      lam ^ 2 • P.quaternionMul pq.2 (P.chiralOperator D.frame D.potential D.spinor (blowUpMap D.frame z lam pq y)) ∧
    (D.blowUp P z lam pq).chiralSecondOrderResidual P y = lam ^ 3 • P.quaternionMul pq.1 (D.chiralSecondOrderResidual P (blowUpMap D.frame z lam pq y)) := by
  have hT := blowUp_isTransition P D z lam pq hD hez hlam hp hq
  have hR := (Fact.out : RescalingProperties) r s V P τ hP D z lam hlam
  have hok := rescale_isSmooth D z lam hD
  have hg : InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (constTransition r s pq) y) = 1 := InfinitesimalGaugeAlgebra.adjointAction_one
  have hE1 := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition hP hT hok.potential_contDiffOn hok.spinor_contDiffOn (fun x _ => blowUp_potential P D z lam pq x)).1
    (fun x _ => blowUp_spinor_apply P hP D z lam pq x)
  have hDsm : ContDiffOn ℝ ∞ (P.chiralOperator (D.rescale z lam).frame (D.rescale z lam).potential (D.rescale z lam).spinor)
      (D.rescale z lam).domain := contDiffOn_firstOrderOperator_of_frame hok.frame_isSmoothOn (positiveSpinorConnection_contDiffOn P hok.frame_isSmoothOn hok.potential_contDiffOn) hok.spinor_contDiffOn P.symbol
  have hE2 := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition hP hT hok.potential_contDiffOn hDsm (fun x _ => blowUp_potential P D z lam pq x)).2
    (fun x hx => (hE1 x hx).1)
  have hM : ∀ v, P.negativeAction (constTransition r s pq y) v = P.quaternionMul pq.2 v := fun v => by
    simp [QuaternionicRepresentation.negativeAction, hP.groupAction_one]
  have hPl : ∀ v, P.positiveAction (constTransition r s pq y) v = P.quaternionMul pq.1 v := fun v => by
    simp [QuaternionicRepresentation.positiveAction, hP.groupAction_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [(hE1 y hy).2 τ, hg]
    have : P.curvatureResidual τ (D.rescale z lam).frame (D.rescale z lam).potential (D.rescale z lam).spinor (blowUpLinearPart D z pq y) =
        lam ^ 2 • P.curvatureResidual τ D.frame D.potential D.spinor (blowUpMap D.frame z lam pq y) := by
      refine PiLp.ext fun a => ?_
      have := hR.2.2.2.2.2.1 a (blowUpLinearPart D z pq y)
      simp only [LocalConfiguration.curvatureResidual] at this
      rw [this]; rfl
    rw [this, map_smul]
  · rw [(hE1 y hy).1, hM, hR.2.2.2.2.2.2.1, map_smul]; rfl
  · show P.chiralOperatorAdjoint _ _ _ y = _
    rw [hE2 y hy, hPl]
    have := hR.2.2.2.2.2.2.2.1 (blowUpLinearPart D z pq y)
    simp only [LocalConfiguration.chiralSecondOrderResidual] at this
    rw [this, map_smul]; rfl

theorem norm_blowUp_spinor (y : RealFourSpace) : ‖(D.blowUp P z lam pq).spinor y‖ = lam * ‖D.spinor (blowUpMap D.frame z lam pq y)‖ := by
  have h := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP (constTransition_mem_unitary (r := r) (s := s) hp hq y)).1
  have hPl : ∀ v, P.positiveAction (constTransition r s pq y) v = P.quaternionMul pq.1 v := fun v => by
    simp [QuaternionicRepresentation.positiveAction, hP.groupAction_one]
  show ‖lam • P.quaternionMul pq.1 (D.spinor (blowUpMap D.frame z lam pq y))‖ = _
  rw [norm_smul, Real.norm_of_nonneg hlam.le, ← hPl, h]

end
end BlowUpRescaling
end MonopoleEquations
