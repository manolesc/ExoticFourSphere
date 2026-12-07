import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignContinuousExtension
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationOrientationSign

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

theorem orthogonalSumMap_scalarSelfDualMap_fst_fst (h : GaugeAmbientAlgebra r s) (w : GaugeFixedEquationFibre r s V) :
    (orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction h)) (P.groupAction h) w).fst.fst = InfinitesimalGaugeAlgebra.adjointAction h w.fst.fst := by
  simp [orthogonalSumMap, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, scalarSelfDualMap]

theorem orthogonalSumMap_scalarSelfDualMap_equation [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (h : GaugeAmbientAlgebra r s) (w : GaugeFixedEquationFibre r s V) :
    (WithLp.toLp 2 ((orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction h)) (P.groupAction h) w).fst.snd, (orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction h)) (P.groupAction h) w).snd)
      : EquationFibre r s V) = (P.gaugeToFibreAlgebra h).actOnEquation (WithLp.toLp 2 (w.fst.snd, w.snd)) := by
  rw [gaugeToFibreAlgebra_actOnEquation_apply P hP]
  simp [orthogonalSumMap, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, scalarSelfDualMap]

variable [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem} (hg : 𝒟.IsGeometric 𝒮)
  (g : B.fibreAlgebraCocycle.smoothSections) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hgh : ∀ a, ∀ x ∈ 𝒜.chartTarget a, g.1 a x = P.gaugeToFibreAlgebra (h a x))
include hP hg hgh

theorem configurationAction_eq_of_pointwise (u v : B.configCocycle.smoothSections)
    (huv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.adjointAction (h a x))) (P.groupAction (h a x)) (u.1 a x)) :
    𝒮.configRep g u = v := by
  apply smoothSections_ext
  intro a x hx
  rw [hg.configRep_apply g u a x hx, hgh a x hx, huv a x hx, gaugeToFibreAlgebra_actOnConfiguration_apply P hP]

theorem infinitesimalGaugeRep_eq_of_pointwise (pL : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections) (hpL : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst)
    (u v : B.gaugeFixedEquationCocycle.smoothSections)
    (huv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction (h a x))) (P.groupAction (h a x)) (u.1 a x)) :
    pL v = 𝒮.infinitesimalGaugeRep g (pL u) := by
  apply smoothSections_ext
  intro a x hx
  rw [hg.adjointRep_apply g _ a x hx, hgh a x hx, hpL v a x hx, hpL u a x hx, huv a x hx, orthogonalSumMap_scalarSelfDualMap_fst_fst, gaugeToFibreAlgebra_adjointPart P hP]

theorem equationAction_eq_of_pointwise (pY : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hpY : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd))
    (u v : B.gaugeFixedEquationCocycle.smoothSections)
    (huv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction (h a x))) (P.groupAction (h a x)) (u.1 a x)) :
    pY v = 𝒮.equationRep g (pY u) := by
  apply smoothSections_ext
  intro a x hx
  rw [hg.equationRep_apply g _ a x hx, hgh a x hx, hpY v a x hx, hpY u a x hx, huv a x hx, orthogonalSumMap_scalarSelfDualMap_equation hP]

end
end DeformationOrientationSign
end MonopoleEquations
