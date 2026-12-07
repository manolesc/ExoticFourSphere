import MonopoleEquations.ConnectionsAndCurvature.SelfDualConnectionForms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConnectionCurvatureIdentities
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem directionalDeriv_quaternionMul_add_infinitesimalAction {P : QuaternionicRepresentation r s V} {e : Frame} {sp : RealFourSpace → Fin 4 → ℍ} {A : GaugePotential r s} {x : RealFourSpace} {j : Fin 4}
    (hs : DifferentiableAt ℝ (fun y => sp y j) x) (hd : DifferentiableAt ℝ (fun y => A y j) x)
    (i : Fin 4) : e.directionalDeriv i (fun y => P.quaternionMul (sp y j) + P.infinitesimalAction (A y j)) x =
      P.quaternionMul (e.directionalDeriv i (fun y => sp y j) x) + P.infinitesimalAction (e.directionalDeriv i (fun y => A y j) x) := by
  rw [Frame.directionalDeriv_add (f := fun y => P.quaternionMul (sp y j)) (g := fun y => P.infinitesimalAction (A y j))
    (P.quaternionMul.differentiableAt.comp x hs) (P.infinitesimalAction.differentiableAt.comp x hd),
    Frame.directionalDeriv_continuousLinearMap (f := fun y => sp y j) P.quaternionMul hs, Frame.directionalDeriv_continuousLinearMap (f := fun y => A y j) P.infinitesimalAction hd]

theorem curvature_quaternionMul_add_infinitesimalAction {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    {sp : RealFourSpace → Fin 4 → ℍ} (hsp : ContDiffOn ℝ ∞ sp U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U)
    {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    curvature e (fun y k => P.quaternionMul (sp y k) + P.infinitesimalAction (A y k)) x i j =
      P.quaternionMul (e.directionalDeriv i (fun y => sp y j) x - e.directionalDeriv j (fun y => sp y i) x +
        (sp x i * sp x j - sp x j * sp x i) - ∑ k, e.structureCoeff i j k x • sp x k) +
      P.infinitesimalAction (fieldStrength e A x i j) := by
  have hs : ∀ k, DifferentiableAt ℝ (fun y => sp y k) x :=
    fun k => he.differentiableAt (contDiffOn_pi.1 hsp k) hx
  have hd : ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun k => he.differentiableAt (contDiffOn_apply_of_contDiffOn hA k) hx
  simp only [curvature]
  rw [directionalDeriv_quaternionMul_add_infinitesimalAction (hs j) (hd j), directionalDeriv_quaternionMul_add_infinitesimalAction (hs i) (hd i), fieldStrength_apply]
  simp only [map_sub, map_add, map_sum, map_smul, h.quaternionMul_mul, h.infinitesimalAction_bracket, mul_add, add_mul, h.infinitesimalAction_mul_quaternionMul_comm,
    smul_add, Finset.sum_add_distrib]
  abel

theorem curvature_gaugeConnection {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    curvature e (P.gaugeConnection A) x i j = P.infinitesimalAction (fieldStrength e A x i j) := by
  have hd : ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun k => he.differentiableAt (contDiffOn_apply_of_contDiffOn hA k) hx
  simp only [curvature, QuaternionicRepresentation.gaugeConnection]
  rw [Frame.directionalDeriv_continuousLinearMap (f := fun y => A y j) P.infinitesimalAction (hd j), Frame.directionalDeriv_continuousLinearMap (f := fun y => A y i) P.infinitesimalAction (hd i),
    fieldStrength_apply]
  simp only [map_sub, map_add, map_sum, map_smul, h.infinitesimalAction_bracket]

theorem curvature_spinorConnections (hC : CurvatureOfInducedConnections) {P : QuaternionicRepresentation r s V} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}
    (h : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ∀ x ∈ U, ∀ i j, curvature e (P.gaugeConnection A) x i j = P.infinitesimalAction (fieldStrength e A x i j) ∧
      curvature e (P.positiveSpinorConnection e A) x i j = P.quaternionMul (e.selfDualCurvatureQuaternion x i j) + P.infinitesimalAction (fieldStrength e A x i j) ∧
      curvature e (P.negativeSpinorConnection e A) x i j = P.quaternionMul (e.antiSelfDualCurvatureQuaternion x i j) + P.infinitesimalAction (fieldStrength e A x i j) := by
  intro x hx i j
  refine ⟨curvature_gaugeConnection h he hA hx i j, ?_, ?_⟩
  · show curvature e (fun y k => P.quaternionMul (e.selfDualConnectionForm y k) + P.infinitesimalAction (A y k)) x i j = _
    rw [curvature_quaternionMul_add_infinitesimalAction h he he.contDiffOn_selfDualConnectionForm hA hx, curvature_selfDualConnectionForm hC he hx]
  · show curvature e (fun y k => P.quaternionMul (e.antiSelfDualConnectionForm y k) + P.infinitesimalAction (A y k)) x i j = _
    rw [curvature_quaternionMul_add_infinitesimalAction h he he.contDiffOn_antiSelfDualConnectionForm hA hx, curvature_antiSelfDualConnectionForm hC he hx]

end ConnectionCurvatureIdentities
end MonopoleEquations
