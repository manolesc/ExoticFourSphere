import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationOrientationSign

theorem algebraicIndex_linearEquiv_comp {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    [AddCommGroup S''] [Module ℝ S''] (T : S →ₗ[ℝ] S') (Φ : S' ≃ₗ[ℝ] S'') :
    InnerProductScale.algebraicIndex (Φ.toLinearMap ∘ₗ T) = InnerProductScale.algebraicIndex T := by
  unfold InnerProductScale.algebraicIndex
  have hk : LinearMap.ker (Φ.toLinearMap ∘ₗ T) = LinearMap.ker T := LinearEquiv.ker_comp Φ T
  have hr : LinearMap.range (Φ.toLinearMap ∘ₗ T) = (LinearMap.range T).map Φ.toLinearMap :=
    LinearMap.range_comp T Φ.toLinearMap
  have e : (S' ⧸ LinearMap.range T) ≃ₗ[ℝ] (S'' ⧸ LinearMap.range (Φ.toLinearMap ∘ₗ T)) :=
    Submodule.Quotient.equiv _ _ Φ hr.symm
  rw [hk, e.finrank_eq]

@[simp] theorem toLp_zero_zero {A A' : Type} [AddCommGroup A] [AddCommGroup A'] :
    (WithLp.toLp 2 ((0 : A), (0 : A')) : WithLp 2 (A × A')) = 0 := by
  first | rfl | exact WithLp.toLp_zero (p := 2) (V := A × A') | simp

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem gaugeToFibreAlgebra_adjointPart [hW : Fact FibreAlgebraOperationsContinuousLinear] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (h : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra h).adjointPart = InfinitesimalGaugeAlgebra.adjointAction h :=
  (((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _).2.1

theorem gaugeToFibreAlgebra_positivePart [hW : Fact FibreAlgebraOperationsContinuousLinear] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (h : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra h).positivePart = P.groupAction h :=
  (((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _).2.2.1

theorem gaugeToFibreAlgebra_negativePart [hW : Fact FibreAlgebraOperationsContinuousLinear] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (h : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra h).negativePart = P.groupAction h :=
  (((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _).2.2.2

theorem gaugeToFibreAlgebra_actOnConfiguration_apply [Fact FibreAlgebraOperationsContinuousLinear] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (h : GaugeAmbientAlgebra r s) (w : ConfigurationFibre r s V) :
    (P.gaugeToFibreAlgebra h).actOnConfig w = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.adjointAction h)) (P.groupAction h) w := by
  rw [FibreAlgebra.actOnConfig, gaugeToFibreAlgebra_adjointPart P hP, gaugeToFibreAlgebra_positivePart P hP]
  simp [orthogonalSumMap, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, oneFormMap]

theorem gaugeToFibreAlgebra_actOnEquation_apply [Fact FibreAlgebraOperationsContinuousLinear] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (h : GaugeAmbientAlgebra r s) (w : EquationFibre r s V) :
    (P.gaugeToFibreAlgebra h).actOnEquation w = WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction h) w.fst, P.groupAction h w.snd) := by
  rw [FibreAlgebra.actOnEquation, gaugeToFibreAlgebra_adjointPart P hP, gaugeToFibreAlgebra_negativePart P hP]

end
end DeformationOrientationSign
end MonopoleEquations
