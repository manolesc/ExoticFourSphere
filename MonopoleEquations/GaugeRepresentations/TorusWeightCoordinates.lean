import MonopoleEquations.GaugeRepresentations.WeightCoordinateEigenvectors
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace WeightCoordinates

def bifundamentalWeightCoord (s : Bool) (m : Fin 3) (t : Bool) (v : MatterSpace) : ℂ :=
  circleWeightCoord t fun a => rotationWeightCoord m fun k => quaternionComplexCoord s (v (Sum.inl (a, k)))

def doubletWeightCoord (s t : Bool) (v : MatterSpace) : ℂ := circleWeightCoord t fun a => quaternionComplexCoord s (v (Sum.inr a))

theorem torusExp_fst_zero (y : Fin 4 → ℝ) (θ : ℝ) : (torusExp y θ).1 0 = quaternionExpJ (θ * y 0) := rfl
theorem torusExp_fst_one (y : Fin 4 → ℝ) (θ : ℝ) : (torusExp y θ).1 1 = quaternionExpJ (θ * y 1) := rfl
theorem torusExp_snd_zero (y : Fin 4 → ℝ) (θ : ℝ) :
    (torusExp y θ).2 0 = Complex.exp ((θ * y 2 : ℝ) * Complex.I) := by simp [torusExp]
theorem torusExp_snd_one (y : Fin 4 → ℝ) (θ : ℝ) :
    (torusExp y θ).2 1 = Complex.exp ((θ * y 3 : ℝ) * Complex.I) := by simp [torusExp]

theorem bifundamentalWeightCoord_groupAction_torusExp (s : Bool) (m : Fin 3) (t : Bool) (y : Fin 4 → ℝ) (θ : ℝ) (v : MatterSpace) :
    bifundamentalWeightCoord s m t (bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v) =
      Complex.exp ((boolSign s * (θ * y 0) + rotationWeight m * (θ * y 1) + boolSign t * (θ * y 2) : ℝ) * Complex.I) * bifundamentalWeightCoord s m t v := by
  have hX : ∀ a k, quaternionComplexCoord s (bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v (Sum.inl (a, k))) =
      ∑ b, ∑ l, (complexMulMatrix (Complex.exp ((θ * y 2 : ℝ) * Complex.I)) a b : ℂ) * (conjImMatrix (quaternionExpJ (θ * y 1)) k l : ℂ) *
        (Complex.exp ((boolSign s * (θ * y 0) : ℝ) * Complex.I) * quaternionComplexCoord s (v (Sum.inl (b, l)))) := by
    intro a k
    rw [groupAction_bifundamentalDoubletFirstRep_inl, map_sum, torusExp_fst_zero, torusExp_fst_one, torusExp_snd_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, quaternionComplexCoord_mul_star_quaternionExpJ, Complex.real_smul]
    push_cast; ring
  simp only [bifundamentalWeightCoord, circleWeightCoord_eq_sum, rotationWeightCoord_eq_sum, hX]
  rw [sum_tensor_mul_eq_of_eigenvectors _ _ _ _ _ _ _ _ (signedUnitRow_vecMul_complexMulMatrix t _) (sphericalBasisRow_vecMul_conjImMatrix m _), ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem doubletWeightCoord_groupAction_torusExp (s t : Bool) (y : Fin 4 → ℝ) (θ : ℝ) (v : MatterSpace) :
    doubletWeightCoord s t (bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v) =
      Complex.exp ((boolSign s * (θ * y 0) + boolSign t * (θ * y 3) : ℝ) * Complex.I) * doubletWeightCoord s t v := by
  have hX : ∀ a, quaternionComplexCoord s (bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v (Sum.inr a)) =
      ∑ b, (complexMulMatrix (Complex.exp ((θ * y 3 : ℝ) * Complex.I)) a b : ℂ) *
        (Complex.exp ((boolSign s * (θ * y 0) : ℝ) * Complex.I) * quaternionComplexCoord s (v (Sum.inr b))) := by
    intro a
    rw [groupAction_bifundamentalDoubletFirstRep_inr, map_sum, torusExp_fst_zero, torusExp_snd_one]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, quaternionComplexCoord_mul_star_quaternionExpJ, Complex.real_smul]
  simp only [doubletWeightCoord, circleWeightCoord_eq_sum, hX]
  rw [sum_mul_eq_of_eigenvector _ _ _ _ _ (signedUnitRow_vecMul_complexMulMatrix t _), ← Complex.exp_add]
  congr 2; push_cast; ring

theorem bifundamentalWeightCoord_add (s : Bool) (m : Fin 3) (t : Bool) (v w : MatterSpace) : bifundamentalWeightCoord s m t (v + w) = bifundamentalWeightCoord s m t v + bifundamentalWeightCoord s m t w := by
  simp only [bifundamentalWeightCoord, circleWeightCoord_eq_sum, rotationWeightCoord_eq_sum, PiLp.add_apply, map_add, mul_add, Finset.sum_add_distrib]
theorem bifundamentalWeightCoord_smul (s : Bool) (m : Fin 3) (t : Bool) (c : ℝ) (v : MatterSpace) : bifundamentalWeightCoord s m t (c • v) = c • bifundamentalWeightCoord s m t v := by
  simp only [bifundamentalWeightCoord, circleWeightCoord_eq_sum, rotationWeightCoord_eq_sum, PiLp.smul_apply, map_smul, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
theorem doubletWeightCoord_add (s t : Bool) (v w : MatterSpace) : doubletWeightCoord s t (v + w) = doubletWeightCoord s t v + doubletWeightCoord s t w := by
  simp only [doubletWeightCoord, circleWeightCoord_eq_sum, PiLp.add_apply, map_add, mul_add, Finset.sum_add_distrib]
theorem doubletWeightCoord_smul (s t : Bool) (c : ℝ) (v : MatterSpace) : doubletWeightCoord s t (c • v) = c • doubletWeightCoord s t v := by
  simp only [doubletWeightCoord, circleWeightCoord_eq_sum, PiLp.smul_apply, map_smul, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

end WeightCoordinates
end MonopoleEquations
