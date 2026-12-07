import MonopoleEquations.RadialAndCylinderGauges.CentralElementSymmetryActions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CentralSignElements
open PlanarFieldEquations

theorem centralInvolution_mem_unitary : centralInvolution ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  refine centralElement_mem_unitary _ _ (fun a => ?_) (fun b => ?_)
  · fin_cases a
    · exact Or.inr rfl
    · exact Or.inl rfl
  · fin_cases b <;> simp

theorem groupAction_centralInvolution : bifundamentalDoubletFirstRep.groupAction centralInvolution = -1 := by
  have h := ((QuaternionicRepresentationFacts.signTwistedActionKernels (-1) (Or.inr rfl)).2.1 centralInvolution centralInvolution_mem_unitary).2
    ⟨-1, 1, Or.inr rfl, Or.inl rfl, by
      refine Prod.ext rfl (funext fun b => ?_)
      fin_cases b <;> simp [centralInvolution, centralElement]⟩
  rw [Quaternion.coe_neg, Quaternion.coe_one, map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, neg_one_mul] at h
  rw [← neg_neg (bifundamentalDoubletFirstRep.groupAction centralInvolution), h]

theorem leftRightMulCLM_neg_one : leftRightMulCLM (-1) (-1) = leftRightMulCLM 1 1 := by
  unfold leftRightMulCLM leftRightMulMatrix
  congr 1; funext m; congr 1; funext n; congr 2
  simp

theorem selfDualTensorMap_neg_one {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') : selfDualTensorMap (-1) κ = selfDualTensorMap 1 κ := by
  unfold selfDualTensorMap conjImMatrix
  congr 1; funext a; congr 1; funext b; congr 2
  simp

theorem quaternionMul_neg_one : bifundamentalDoubletFirstRep.quaternionMul (-1) = -1 := by rw [map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem rotationLift_two_pi_one : rotationLift (2 * Real.pi) 1 = (-1, -1, 1) := by
  have e1 : -(2 * Real.pi) / 2 = -Real.pi := by ring
  have e2 : 2 * Real.pi / 2 = Real.pi := by ring
  simp only [rotationLift, e1, e2]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ext <;> simp [quaternionExpJ]

theorem imaginaryUnitGauge_eq_torusExp : imaginaryUnitGauge = torusExp ![1 / 2, 1 / 2, 0, 0] Real.pi := by
  have e : Real.pi * 2⁻¹ = Real.pi / 2 := by ring
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> (simp only [imaginaryUnitGauge, torusExp]; ext <;> simp [quaternionExpJ, imaginaryUnits, e])
  · fin_cases b <;> simp [imaginaryUnitGauge, torusExp]

end CentralSignElements
end MonopoleEquations
