import MonopoleEquations.ConnectionsAndCurvature.SelfDualConnectionForm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeComputation
variable {r s : ℕ}

theorem imCoords_mul_sub_mul_comm (p q : ℍ) (m : Fin 3) :
    imCoords (p * q - q * p) m = 2 * crossProduct (imCoords p) (imCoords q) m := by
  fin_cases m <;> simp [imCoords, cross_apply, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem imCoords_sum_smul_quaternionBasis_mul_star (w : Fin 4 → Fin 4 → ℝ) (hw : ∀ k l, w l k = -w k l) (m : Fin 3) :
    imCoords (∑ k, ∑ l, (w k l / 4) • (quaternionBasis l * star (quaternionBasis k))) m =
      (![w 0 1 + w 2 3, w 0 2 + w 3 1, w 0 3 + w 1 2] m) / 2 := by
  have h10 := hw 0 1
  have h20 := hw 0 2
  have h30 := hw 0 3
  have h21 := hw 1 2
  have h31 := hw 1 3
  have h32 := hw 2 3
  fin_cases m <;> simp [imCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> linarith

theorem fieldStrength_inl_eq_selfDualCurvatureQuaternion (hC : CurvatureOfInducedConnections) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {f : Fin r} (hAf : ∀ y i m, A y i (.inl (f, m)) = imCoords (e.selfDualConnectionForm y i) m)
    {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) (m : Fin 3) :
    fieldStrength e A x i j (.inl (f, m)) = imCoords (e.selfDualCurvatureQuaternion x i j) m := by
  have hdA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun k =>
    he.differentiableAt (ConnectionCurvatureIdentities.contDiffOn_apply_of_contDiffOn hA k) hx
  have hds : ∀ k, DifferentiableAt ℝ (fun y => e.selfDualConnectionForm y k) x := fun k =>
    he.differentiableAt (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm k) hx
  have hd : ∀ k l, e.directionalDeriv k (fun y => A y l) x (.inl (f, m)) =
      imCoords (e.directionalDeriv k (fun y => e.selfDualConnectionForm y l) x) m := by
    intro k l
    rw [Frame.directionalDeriv_piLp_apply (hdA l)]
    simp only [hAf, imCoords_eq_imCoordCLM]
    exact Frame.directionalDeriv_continuousLinearMap (imCoordCLM m) (hds l) k
  rw [ConnectionCurvatureIdentities.fieldStrength_apply, ← ConnectionCurvatureIdentities.curvature_selfDualConnectionForm hC he hx i j]
  rw [imCoords_eq_imCoordCLM, map_sub, map_add, map_sub, map_sum, ← imCoords_eq_imCoordCLM, ← imCoords_eq_imCoordCLM, ← imCoords_eq_imCoordCLM, imCoords_mul_sub_mul_comm]
  simp only [map_smul, smul_eq_mul, ← imCoords_eq_imCoordCLM]
  simp [hd, InfinitesimalGaugeAlgebra.bracket_inl, hAf]

theorem selfDualPart_fieldStrength_inl (hC : CurvatureOfInducedConnections) (hR : CurvatureTensorSymmetries) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {f : Fin r} (hAf : ∀ y i m, A y i (.inl (f, m)) = imCoords (e.selfDualConnectionForm y i) m)
    {x : RealFourSpace} (hx : x ∈ U) (a m : Fin 3) :
    selfDualComponents _ (fieldStrength e A x) a (.inl (f, m)) = e.curvatureSelfDualBlock x a m / 2 := by
  have hF : ∀ i j m, fieldStrength e A x i j (.inl (f, m)) = ![e.curvatureTensor x i j 0 1 + e.curvatureTensor x i j 2 3,
      e.curvatureTensor x i j 0 2 + e.curvatureTensor x i j 3 1, e.curvatureTensor x i j 0 3 + e.curvatureTensor x i j 1 2] m / 2 := by
    intro i j m
    rw [fieldStrength_inl_eq_selfDualCurvatureQuaternion hC he hA hAf hx, Frame.selfDualCurvatureQuaternion, imCoords_sum_smul_quaternionBasis_mul_star _ (fun k l => hR.curvatureTensor_antisymm_last_pair he x hx i j k l)]
  fin_cases a <;> fin_cases m <;> simp [selfDualComponents, cotangentTensorEntry, hF, Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor] <;> ring

theorem antiSelfDualPart_fieldStrength_inl (hC : CurvatureOfInducedConnections) (hR : CurvatureTensorSymmetries) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {f : Fin r} (hAf : ∀ y i m, A y i (.inl (f, m)) = imCoords (e.selfDualConnectionForm y i) m)
    {x : RealFourSpace} (hx : x ∈ U) (a m : Fin 3) :
    antiSelfDualComponents _ (fieldStrength e A x) a (.inl (f, m)) = e.curvatureMixedBlock x m a / 2 := by
  have hF : ∀ i j m, fieldStrength e A x i j (.inl (f, m)) = ![e.curvatureTensor x 0 1 i j + e.curvatureTensor x 2 3 i j,
      e.curvatureTensor x 0 2 i j + e.curvatureTensor x 3 1 i j, e.curvatureTensor x 0 3 i j + e.curvatureTensor x 1 2 i j] m / 2 := by
    intro i j m
    rw [fieldStrength_inl_eq_selfDualCurvatureQuaternion hC he hA hAf hx, Frame.selfDualCurvatureQuaternion, imCoords_sum_smul_quaternionBasis_mul_star _ (fun k l => hR.curvatureTensor_antisymm_last_pair he x hx i j k l)]
    simp only [hR.curvatureTensor_pair_symm he x hx i j]
  fin_cases a <;> fin_cases m <;> simp [selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, hF, Frame.curvatureMixedBlock, Frame.curvatureAsTensor] <;> ring

theorem sum_ite_factor_eq_inl (f : Fin r) (g : GaugeAlgebraBasisIndex r s → ℝ) :
    ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = .inl f then g α else 0) = ∑ m : Fin 3, g (.inl (f, m)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, reduceCtorEq, if_false,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single f (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem topologicalChargeDensity_fieldStrength_inl (hC : CurvatureOfInducedConnections) (hR : CurvatureTensorSymmetries) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) {f : Fin r}
    (hAf : ∀ y i m, A y i (.inl (f, m)) = imCoords (e.selfDualConnectionForm y i) m) {x : RealFourSpace} (hx : x ∈ U) :
    4 * topologicalChargeDensity (.inl f) (fieldStrength e A x) = ∑ a, ∑ b, (e.curvatureSelfDualBlock x a b ^ 2 - e.curvatureMixedBlock x a b ^ 2) := by
  unfold topologicalChargeDensity
  simp only [sum_ite_factor_eq_inl, selfDualPart_fieldStrength_inl hC hR he hA hAf hx, antiSelfDualPart_fieldStrength_inl hC hR he hA hAf hx, Fin.sum_univ_three]
  ring

end TopologicalChargeComputation
end MonopoleEquations
