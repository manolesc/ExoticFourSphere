import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignFibreAlgebra
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationOrientationSign

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

theorem pointwiseFamily_zero [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) :
    IsEquivariantPointwisePerturbation B (fun _ => (0 : 𝒜.LocalFamily (V → EquationFibre r s V))) where
  isSmoothFibreMapFamily := ⟨fun _ => contDiffOn_const, fun t a b x _ v => by simp⟩
  apply_groupAction_eq := fun t a x _ g _ v => by simp [gaugeToFibreAlgebra_actOnEquation_apply P hP]

theorem algebraicIndex_eq_deformationPair_index [Fact FibreAlgebraOperationsContinuousLinear] [Fact DeformationOperatorProperties] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ)
    (cf : Configuration 𝒜 r s V) (hcf : M.IsSmoothConfiguration cf) (T : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections)
    (hT : ∀ v a, ∀ x ∈ 𝒜.chartTarget a, (T v).1 a x = P.deformationOperator c (M.frame a) (cf.potential a) (cf.matterField a) (v.1 a) x) :
    InnerProductScale.algebraicIndex T = B.deformationPair.index M.frameGeometry ∧ IsFirstOrderWithSymbol M.frameGeometry B.deformationPair.symbol (κ := B.deformationPair.sourceCocycle) (κ' := B.deformationPair.targetCocycle) T := by
  have h := (Fact.out : DeformationOperatorProperties) X 𝒜 r s V P hP B M c 0 (pointwiseFamily_zero hP B) cf hcf
  have hR : M.IsDeformationOperator c 0 cf T := fun v a x hx => by
    rw [hT v a x hx]
    have h0 : fderiv ℝ (0 : V → EquationFibre r s V) (cf.matterField a x) = 0 := by
      rw [show (0 : V → EquationFibre r s V) = fun _ => 0 from rfl, fderiv_const_apply]
    simp [EquationFibre.toGaugeFixedEquationFibre, h0]
  exact ⟨(h.2.2.1 T hR).2.1, (h.2.2.1 T hR).1⟩

end
end DeformationOrientationSign
end MonopoleEquations
