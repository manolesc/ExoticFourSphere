import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SliceFrameMap

theorem quaternionMul_one : bifundamentalDoubletFirstRep.quaternionMul 1 = 1 := by
  show QuaternionInnerProductSpace.leftMul 1 = 1
  ext v i <;> simp [QuaternionInnerProductSpace.leftMul]

theorem adjointAction_one : InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra 2 2) = 1 := by
  ext ξ α
  rcases α with ⟨a, k⟩ | b
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem snd_fieldSymmetryAction (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := by
  simp [fieldSymmetryAction, orthogonalSumProd, orthogonalSumSnd]

theorem fst_fieldSymmetryAction_toLp_zero (k : SpinGaugeMonoid 2 2) (v : MatterSpace) : (fieldSymmetryAction k (WithLp.toLp 2 (0, v) : FieldSpace)).fst = 0 := by
  simp [fieldSymmetryAction, orthogonalSumProd, orthogonalSumFst]

theorem norm_quaternionMk_sq (a b c d : ℝ) : ‖quaternionMk a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [sq]

theorem norm_firstRepBasePointAtOne_sq : ‖firstRepBasePointAtOne‖ ^ 2 = 3 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [firstRepBasePointAtOne, firstRepBasePoint, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, norm_smul, imaginaryUnits, mul_pow, norm_quaternionMk_sq]
  norm_num

theorem norm_firstRepBasePointAtOne_le_two : ‖firstRepBasePointAtOne‖ ≤ 2 := by
  nlinarith [norm_firstRepBasePointAtOne_sq, norm_nonneg firstRepBasePointAtOne]

theorem mk_one_one_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1, 1, g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩ <;> ext <;> simp [hg.1, hg.2]

def starLinearMap : GaugeAmbientAlgebra 2 2 →ₗ[ℝ] GaugeAmbientAlgebra 2 2 where
  toFun := star
  map_add' := star_add
  map_smul' c g := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · ext <;> simp
    · apply Complex.ext <;> simp

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) :=
  (LinearMap.toContinuousLinearMap starLinearMap).contDiff

theorem groupAction_eq_positiveAction (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g v = bifundamentalDoubletFirstRep.positiveAction (1, 1, g) v := by
  simp [QuaternionicRepresentation.positiveAction, quaternionMul_one]

section
variable (hA : FrameChangeActionProperties)
include hA

theorem positiveAction_mul_apply (k k' : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction (k * k') v = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction k' v) := by
  have h := congrArg WithLp.snd ((hA.1 k k' hk hk').1 (WithLp.toLp 2 (0, v) : FieldSpace))
  simpa [snd_fieldSymmetryAction] using h

theorem positiveAction_one_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction 1 v = v := by
  have h := congrArg WithLp.snd (hA.2.1 (WithLp.toLp 2 (0, v) : FieldSpace))
  simpa [snd_fieldSymmetryAction] using h

theorem groupAction_one_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by
  rw [groupAction_eq_positiveAction]; exact positiveAction_one_apply hA v

theorem groupAction_one : bifundamentalDoubletFirstRep.groupAction (1 : GaugeAmbientAlgebra 2 2) = 1 := by
  ext1 v; exact groupAction_one_apply hA v

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [groupAction_eq_positiveAction, groupAction_eq_positiveAction, groupAction_eq_positiveAction, ← positiveAction_mul_apply hA _ _ (mk_one_one_mem_unitary g hg) (mk_one_one_mem_unitary h hh)]
  simp

theorem norm_positiveAction (k : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction k v‖ = ‖v‖ := by
  have h := (hA.1 k k hk hk).2.2.2.1 (WithLp.toLp 2 (0, v) : FieldSpace)
  have h2 : ‖fieldSymmetryAction k (WithLp.toLp 2 (0, v) : FieldSpace)‖ ^ 2 = ‖(WithLp.toLp 2 (0, v) : FieldSpace)‖ ^ 2 := by rw [h]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, fst_fieldSymmetryAction_toLp_zero, snd_fieldSymmetryAction] at h2
  simp at h2
  have := norm_nonneg (bifundamentalDoubletFirstRep.positiveAction k v)
  have := norm_nonneg v
  nlinarith [h2]

theorem norm_groupAction (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  rw [groupAction_eq_positiveAction]; exact norm_positiveAction hA _ (mk_one_one_mem_unitary g hg) v

theorem equationSymmetryAction_mul_apply (k k' : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) :
    equationSymmetryAction (k * k') y = equationSymmetryAction k (equationSymmetryAction k' y) := (hA.1 k k' hk hk').2.1 y

theorem equationSymmetryAction_one_apply (y : EquationSpace) : equationSymmetryAction 1 y = y := hA.2.2.1 y

theorem equationSymmetryAction_eq_self_of_groupAction_eq_one (g : GaugeAmbientAlgebra 2 2) (hact : bifundamentalDoubletFirstRep.groupAction g = 1) (hAd : InfinitesimalGaugeAlgebra.adjointAction g = 1) (y : EquationSpace) :
    equationSymmetryAction (1, 1, g) y = y := by
  conv_rhs => rw [← equationSymmetryAction_one_apply hA y]
  have h1 := groupAction_one hA
  simp [equationSymmetryAction, QuaternionicRepresentation.negativeAction, hAd, hact, adjointAction_one, h1]

end
end SliceFrameMap
end MonopoleEquations
