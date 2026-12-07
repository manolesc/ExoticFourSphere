import MonopoleEquations.GaugeRepresentations.TorusWeightCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace WeightCoordinates

def weightCoords (v : MatterSpace) : Fin 16 → ℂ :=
  ![bifundamentalWeightCoord true 0 true v,
    bifundamentalWeightCoord true 0 false v,
    bifundamentalWeightCoord false 0 true v,
    bifundamentalWeightCoord false 0 false v,
    bifundamentalWeightCoord true 1 true v,
    bifundamentalWeightCoord true 1 false v,
    bifundamentalWeightCoord false 1 true v,
    bifundamentalWeightCoord false 1 false v,
    bifundamentalWeightCoord true 2 true v,
    bifundamentalWeightCoord true 2 false v,
    bifundamentalWeightCoord false 2 true v,
    bifundamentalWeightCoord false 2 false v,
    doubletWeightCoord true true v,
    doubletWeightCoord true false v,
    doubletWeightCoord false true v,
    doubletWeightCoord false false v]

def weightCoordsLinearMap : MatterSpace →ₗ[ℝ] EuclideanSpace ℂ (Fin 16) where
  toFun v := WithLp.toLp 2 (weightCoords v)
  map_add' v w := by
    ext i
    fin_cases i <;> simp [weightCoords, bifundamentalWeightCoord_add, doubletWeightCoord_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [weightCoords, bifundamentalWeightCoord_smul, doubletWeightCoord_smul]

theorem weightCoordsLinearMap_apply (v : MatterSpace) (i : Fin 16) : weightCoordsLinearMap v i = weightCoords v i := rfl

theorem norm_sq_weightCoordsLinearMap (v : MatterSpace) : ‖weightCoordsLinearMap v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [weightCoordsLinearMap_apply, weightCoords, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero]
  have : ‖bifundamentalWeightCoord true 0 true v‖ ^ 2 + ‖bifundamentalWeightCoord true 0 false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => rotationWeightCoord 0 fun k => quaternionComplexCoord true (v (Sum.inl (a, k)))
  have : ‖bifundamentalWeightCoord true 1 true v‖ ^ 2 + ‖bifundamentalWeightCoord true 1 false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => rotationWeightCoord 1 fun k => quaternionComplexCoord true (v (Sum.inl (a, k)))
  have : ‖bifundamentalWeightCoord true 2 true v‖ ^ 2 + ‖bifundamentalWeightCoord true 2 false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => rotationWeightCoord 2 fun k => quaternionComplexCoord true (v (Sum.inl (a, k)))
  have : ‖bifundamentalWeightCoord false 0 true v‖ ^ 2 + ‖bifundamentalWeightCoord false 0 false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => rotationWeightCoord 0 fun k => quaternionComplexCoord false (v (Sum.inl (a, k)))
  have : ‖bifundamentalWeightCoord false 1 true v‖ ^ 2 + ‖bifundamentalWeightCoord false 1 false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => rotationWeightCoord 1 fun k => quaternionComplexCoord false (v (Sum.inl (a, k)))
  have : ‖bifundamentalWeightCoord false 2 true v‖ ^ 2 + ‖bifundamentalWeightCoord false 2 false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => rotationWeightCoord 2 fun k => quaternionComplexCoord false (v (Sum.inl (a, k)))
  have := norm_sq_rotationWeightCoord_sum fun k => quaternionComplexCoord true (v (Sum.inl (0, k)))
  have := norm_sq_rotationWeightCoord_sum fun k => quaternionComplexCoord true (v (Sum.inl (1, k)))
  have := norm_sq_rotationWeightCoord_sum fun k => quaternionComplexCoord false (v (Sum.inl (0, k)))
  have := norm_sq_rotationWeightCoord_sum fun k => quaternionComplexCoord false (v (Sum.inl (1, k)))
  have : ‖doubletWeightCoord true true v‖ ^ 2 + ‖doubletWeightCoord true false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => quaternionComplexCoord true (v (Sum.inr a))
  have : ‖doubletWeightCoord false true v‖ ^ 2 + ‖doubletWeightCoord false false v‖ ^ 2 = _ := norm_sq_circleWeightCoord_add_norm_sq fun a => quaternionComplexCoord false (v (Sum.inr a))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inl (0, 0)))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inl (0, 1)))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inl (0, 2)))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inl (1, 0)))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inl (1, 1)))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inl (1, 2)))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inr 0))
  have := norm_sq_quaternionComplexCoord_add_norm_sq (v (Sum.inr 1))
  linarith

theorem norm_weightCoordsLinearMap (v : MatterSpace) : ‖weightCoordsLinearMap v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_sq_weightCoordsLinearMap v)

def weightCoordsLinearIsometry : MatterSpace →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 16) := ⟨weightCoordsLinearMap, norm_weightCoordsLinearMap⟩

theorem finrank_matterSpace_eq : Module.finrank ℝ MatterSpace = Module.finrank ℝ (EuclideanSpace ℂ (Fin 16)) := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, (WithLp.linearEquiv 2 ℝ _).finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four, Complex.finrank_real_complex]

def weightCoordsLinearIsometryEquiv : MatterSpace ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 16) := weightCoordsLinearIsometry.toLinearIsometryEquiv finrank_matterSpace_eq

theorem weightCoordsLinearIsometryEquiv_apply (v : MatterSpace) (i : Fin 16) : weightCoordsLinearIsometryEquiv v i = weightCoords v i := rfl

theorem exp_ofReal_mul_I_mul_congr (a b : ℝ) (X : ℂ) (h : a = b) :
    Complex.exp (a * Complex.I) * X = Complex.exp (b * Complex.I) * X := by rw [h]

end WeightCoordinates
open WeightCoordinates

theorem matterWeightDecomposition_holds : MatterWeightDecomposition := by
  refine ⟨weightCoordsLinearIsometryEquiv, fun y θ v i => ?_⟩
  rw [weightCoordsLinearIsometryEquiv_apply, weightCoordsLinearIsometryEquiv_apply]
  fin_cases i <;> simp only [weightCoords, Matrix.cons_val, bifundamentalWeightCoord_groupAction_torusExp, doubletWeightCoord_groupAction_torusExp] <;> refine exp_ofReal_mul_I_mul_congr _ _ _ ?_ <;>
    simp [matterTorusWeights, boolSign, rotationWeight, Fin.sum_univ_four] <;> ring

instance instFactMatterWeightDecomposition : Fact MatterWeightDecomposition := ⟨matterWeightDecomposition_holds⟩

end MonopoleEquations
