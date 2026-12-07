import MonopoleEquations.RadialAndCylinderGauges.PolynomialCylinderFrame
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations EquationSymmetryCovariance

theorem equationsChartCompatibility_holds [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] [Fact BranchedCylinderCoverProperties] [Fact FrameChangeActionProperties] : EquationsChartCompatibility := by
  intro t₀ t' e c v hc hv he
  have hC : ConformalCoordChangeCovariance := Fact.out
  have hA : FrameChangeActionProperties := Fact.out
  have hY : CylinderChartProperties := Fact.out
  have hU : BranchedCylinderCoverProperties := Fact.out
  refine ⟨fun w => isEquivariant_conjugate hA (rotationLift_one_mem_unitary hA _) _ (he _), fun τ hτ w => ?_, fun hrot w => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ :=
      equations_fieldPullback_rotationLift_eq hC hA (hY.1 τ hτ).1 t₀ t' e (polynomialToCylinderFrame e) c v hc hv (Set.mem_univ w) rfl
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5, Complex.deriv_exp]
  · obtain ⟨h1, h2, h3, h4, h5⟩ :=
      equations_fieldPullback_rotationLift_eq hC hA (conformalCoordChange_puncturedPlane hU.1) t₀ t' (polynomialToBranchedFrame e) (polynomialToCylinderFrame e) c v hc hv (Set.mem_univ w) (polynomialToCylinderFrame_eq_conjugate hA e hrot w)
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5, norm_deriv_expTwoThirds]

instance instFactEquationsChartCompatibility [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] [Fact BranchedCylinderCoverProperties]
    [Fact FrameChangeActionProperties] : Fact EquationsChartCompatibility := ⟨equationsChartCompatibility_holds⟩

end MonopoleEquations
