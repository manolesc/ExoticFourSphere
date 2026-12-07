import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationAndChargeInstances
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.SelfDualCodifferentialIdentities
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section

namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions

def invCoupling : GaugeFactor 2 2 → ℝ := fun f => (firstRepCouplings f)⁻¹
def invCouplingScale : GaugeAlgebra →L[ℝ] GaugeAlgebra := InfinitesimalGaugeAlgebra.couplingScale invCoupling

theorem firstRepCouplings_bounds (f : GaugeFactor 2 2) : 1 / 2 ≤ firstRepCouplings f ∧ firstRepCouplings f ≤ 3 := by
  rcases f with i | i <;> fin_cases i <;> simp [firstRepCouplings, doubletCouplings] <;> norm_num

theorem invCoupling_bounds (f : GaugeFactor 2 2) : 1 / 3 ≤ invCoupling f ∧ invCoupling f ≤ 2 := by
  obtain ⟨h1, h2⟩ := firstRepCouplings_bounds f
  have hp : 0 < firstRepCouplings f := by linarith
  refine ⟨?_, ?_⟩
  · unfold invCoupling; rw [le_inv_comm₀ (by norm_num) hp]; linarith
  · unfold invCoupling; rw [inv_le_comm₀ hp (by norm_num)]; linarith

theorem invCouplingScale_couplingScale (x : GaugeAlgebra) : invCouplingScale (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x) = x := by
  simp only [invCouplingScale, InfinitesimalGaugeAlgebra.couplingScale_couplingScale]
  ext α
  have h : (firstRepCouplings α.factor) ≠ 0 := by have := (firstRepCouplings_bounds α.factor).1; positivity
  simp [InfinitesimalGaugeAlgebra.couplingScale_apply, invCoupling, h]

theorem inner_invCouplingScale_symm (x y : GaugeAlgebra) : ⟪invCouplingScale x, y⟫ = ⟪x, invCouplingScale y⟫ := InfinitesimalGaugeAlgebra.inner_couplingScale _ _ _

theorem inner_invCouplingScale_self_bounds (y : GaugeAlgebra) : ‖y‖ ^ 2 / 3 ≤ ⟪invCouplingScale y, y⟫ ∧ ⟪invCouplingScale y, y⟫ ≤ 2 * ‖y‖ ^ 2 := by
  rw [invCouplingScale, InfinitesimalGaugeAlgebra.inner_couplingScale_self, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · rw [Finset.sum_div]; refine Finset.sum_le_sum fun α _ => ?_
    have := (invCoupling_bounds α.factor).1; have := sq_nonneg (y α); nlinarith
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α _ => ?_
    have := (invCoupling_bounds α.factor).2; have := sq_nonneg (y α); nlinarith

def balancedWeight (v : FieldSpace) : FieldSpace := WithLp.toLp 2 (pullbackTensorMap 1 invCouplingScale v.fst, (2 : ℝ) • v.snd)
def balancedInner (v w : FieldSpace) : ℝ := ⟪balancedWeight v, w⟫

theorem balancedWeight_add (v w : FieldSpace) : balancedWeight (v + w) = balancedWeight v + balancedWeight w := by
  simp only [balancedWeight, WithLp.add_fst, WithLp.add_snd, map_add, smul_add]; rfl
theorem balancedWeight_sub (v w : FieldSpace) : balancedWeight (v - w) = balancedWeight v - balancedWeight w := by
  simp only [balancedWeight, WithLp.sub_fst, WithLp.sub_snd, map_sub, smul_sub]; rfl

theorem balancedInner_eq_sum (v w : FieldSpace) : balancedInner v w = (∑ i, ⟪invCouplingScale (v.fst i), w.fst i⟫) + 2 * ⟪v.snd, w.snd⟫ := by
  have e1 : ⟪pullbackTensorMap 1 invCouplingScale v.fst, w.fst⟫ = ∑ i, ⟪invCouplingScale (v.fst i), w.fst i⟫ := by
    rw [PiLp.inner_apply]; simp only [cotangentTensorMap_one_apply]
  rw [balancedInner, balancedWeight, WithLp.prod_inner_apply]
  simp only [real_inner_smul_left]
  rw [← e1]; rfl

theorem balancedInner_comm (v w : FieldSpace) : balancedInner v w = balancedInner w v := by
  rw [balancedInner_eq_sum, balancedInner_eq_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [inner_invCouplingScale_symm, real_inner_comm]
  · rw [real_inner_comm]

theorem balancedInner_add_left (u v w : FieldSpace) : balancedInner (u + v) w = balancedInner u w + balancedInner v w := by
  simp only [balancedInner, balancedWeight_add, inner_add_left]
theorem balancedInner_add_right (u v w : FieldSpace) : balancedInner w (u + v) = balancedInner w u + balancedInner w v := by
  simp only [balancedInner, inner_add_right]

theorem norm_sq_div_three_le_balancedInner_self_le_two_mul (v : FieldSpace) : ‖v‖ ^ 2 / 3 ≤ balancedInner v v ∧ balancedInner v v ≤ 2 * ‖v‖ ^ 2 := by
  rw [balancedInner_eq_sum, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, real_inner_self_eq_norm_sq]
  have h := fun i => inner_invCouplingScale_self_bounds (v.fst i)
  have h1 : ∑ i, ‖v.fst i‖ ^ 2 / 3 ≤ ∑ i, ⟪invCouplingScale (v.fst i), v.fst i⟫ := Finset.sum_le_sum fun i _ => (h i).1
  have h2 : ∑ i, ⟪invCouplingScale (v.fst i), v.fst i⟫ ≤ ∑ i, 2 * ‖v.fst i‖ ^ 2 := Finset.sum_le_sum fun i _ => (h i).2
  rw [← Finset.sum_div] at h1; rw [← Finset.mul_sum] at h2
  have := sq_nonneg ‖v.snd‖
  constructor <;> nlinarith

theorem inner_infinitesimalActionDual_left (Φ φ : MatterSpace) (ξ : GaugeAlgebra) : ⟪bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ, ξ⟫ = ⟪φ, bifundamentalDoubletFirstRep.infinitesimalAction ξ Φ⟫ := by
  conv_rhs => rw [InfinitesimalGaugeAlgebra.eq_sum_smul_basisVector ξ]
  rw [map_sum, sum_apply, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_apply, inner_smul_right, real_inner_comm]
  simp only [QuaternionicRepresentation.infinitesimalActionDual]
  simp
  rw [mul_comm]
  congr 1
  exact real_inner_comm _ _

end MonopoleEquations.BalancedGaugeFixing
