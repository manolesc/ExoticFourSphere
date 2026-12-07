import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPerturbationExtension

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def factorIndicator (f : GaugeFactor r s) : GaugeFactor r s → ℝ := Pi.single f 1

theorem scaledMomentMap_add_left (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (v v' w : V) :
    P.scaledMomentMap c (v + v') w = P.scaledMomentMap c v w + P.scaledMomentMap c v' w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_smul_left (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (k : ℝ) (v w : V) :
    P.scaledMomentMap c (k • v) w = k • P.scaledMomentMap c v w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_add_right (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (v w w' : V) :
    P.scaledMomentMap c v (w + w') = P.scaledMomentMap c v w + P.scaledMomentMap c v w' := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_smul_right (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (k : ℝ) (v w : V) :
    P.scaledMomentMap c v (k • w) = k • P.scaledMomentMap c v w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_add_coupling (P : QuaternionicRepresentation r s V) (c c' : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap (c + c') v w = P.scaledMomentMap c v w + P.scaledMomentMap c' v w := by
  ext a α; simp [QuaternionicRepresentation.scaledMomentMap, InfinitesimalGaugeAlgebra.couplingScale, add_mul]
theorem scaledMomentMap_smul_coupling (P : QuaternionicRepresentation r s V) (k : ℝ) (c : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap (k • c) v w = k • P.scaledMomentMap c v w := by
  ext a α; simp [QuaternionicRepresentation.scaledMomentMap, InfinitesimalGaugeAlgebra.couplingScale, mul_assoc]

def scaledMomentMapCouplingLinearMap (P : QuaternionicRepresentation r s V) (v w : V) : (GaugeFactor r s → ℝ) →ₗ[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) where
  toFun c := P.scaledMomentMap c v w
  map_add' c c' := scaledMomentMap_add_coupling P c c' v w
  map_smul' k c := scaledMomentMap_smul_coupling P k c v w

def scaledMomentMapLeftLinearMap (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (w : V) : V →ₗ[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) where
  toFun v := P.scaledMomentMap c v w
  map_add' v v' := scaledMomentMap_add_left P c v v' w
  map_smul' k v := scaledMomentMap_smul_left P c k v w

theorem scaledMomentMap_eq_sum_factorIndicator (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap c v w = ∑ f, c f • P.scaledMomentMap (factorIndicator f) v w := by
  have hc : c = ∑ f, c f • factorIndicator f := by
    ext f'
    simp [factorIndicator, Pi.single_apply, Finset.sum_apply]
  have := map_sum (scaledMomentMapCouplingLinearMap P v w) (fun f => c f • factorIndicator f) Finset.univ
  simp only [map_smul] at this
  conv_lhs => rw [hc]
  exact this

theorem scaledMomentMap_sub_weightOperator_eq_sum (P : QuaternionicRepresentation r s V) (E : BlockWeightedExtension V) (hB : P.IrreducibleDecomposition E.numBlocks E.blockProjection) (c : GaugeFactor r s → ℝ)
    (n : Fin E.numBlocks → ℝ) (Φ : V) :
    P.scaledMomentMap c Φ Φ - P.scaledMomentMap c (E.weightOperator n Φ) Φ =
      ∑ β, ∑ f, (c f * (1 - E.blockWeight n β)) • P.scaledMomentMap (factorIndicator f) (E.blockProjection β Φ) Φ := by
  have h1 : Φ = ∑ β, E.blockProjection β Φ := by
    conv_lhs => rw [show Φ = (∑ β, E.blockProjection β) Φ by rw [hB.sum_eq_one]; rfl]
    rw [ContinuousLinearMap.sum_apply]
  have h2 : E.weightOperator n Φ = ∑ β, E.blockWeight n β • E.blockProjection β Φ := by
    simp [BlockWeightedExtension.weightOperator]
  have e1 : P.scaledMomentMap c Φ Φ = ∑ β, P.scaledMomentMap c (E.blockProjection β Φ) Φ := by
    have := map_sum (scaledMomentMapLeftLinearMap P c Φ) (fun β => E.blockProjection β Φ) Finset.univ
    rw [← h1] at this
    exact this
  have e2 : P.scaledMomentMap c (E.weightOperator n Φ) Φ = ∑ β, E.blockWeight n β • P.scaledMomentMap c (E.blockProjection β Φ) Φ := by
    have := map_sum (scaledMomentMapLeftLinearMap P c Φ) (fun β => E.blockWeight n β • E.blockProjection β Φ) Finset.univ
    rw [← h2] at this
    exact this.trans (Finset.sum_congr rfl fun β _ => map_smul _ _ _)
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [scaledMomentMap_eq_sum_factorIndicator P c, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  ring
