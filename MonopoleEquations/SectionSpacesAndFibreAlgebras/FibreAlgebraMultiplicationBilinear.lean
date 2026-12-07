import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraComponentMaps
open scoped RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraLinearMaps
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def mulComponents (w w' : FibreAlgebra r s V) : GaugeAmbientAlgebra r s × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) × (V →L[ℝ] V) × (V →L[ℝ] V) :=
  (algebraComponent w * algebraComponent w', adjointEnd w * adjointEnd w', positiveSpinorEnd w * positiveSpinorEnd w', negativeSpinorEnd w * negativeSpinorEnd w')
theorem mul_eq_ofComponentsCLM_mulComponents (w w' : FibreAlgebra r s V) : w.mul w' = ofComponentsCLM (mulComponents w w') := rfl

def mulBilinearMap : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V :=
  continuousBilinearMapOfBilinear (fun w w' => w.mul w')
    (fun x x' y => by
      simp only [mul_eq_ofComponentsCLM_mulComponents, ← map_add]; congr 1; simp only [mulComponents, map_add, add_mul, Prod.mk_add_mk])
    (fun c x y => by
      simp only [mul_eq_ofComponentsCLM_mulComponents, ← map_smul]; congr 1; simp only [mulComponents, map_smul, smul_mul_assoc, Prod.smul_mk])
    (fun x y y' => by
      simp only [mul_eq_ofComponentsCLM_mulComponents, ← map_add]; congr 1; simp only [mulComponents, map_add, mul_add, Prod.mk_add_mk])
    (fun c x y => by
      simp only [mul_eq_ofComponentsCLM_mulComponents, ← map_smul]; congr 1; simp only [mulComponents, map_smul, mul_smul_comm, Prod.smul_mk])

theorem mulBilinearMap_apply (w w' : FibreAlgebra r s V) : mulBilinearMap w w' = w.mul w' := rfl

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem cotangentTensorMap_add (O : RealFourSpace →L[ℝ] RealFourSpace) (κ κ' : W →L[ℝ] W') :
    pullbackTensorMap O (κ + κ') = pullbackTensorMap O κ + pullbackTensorMap O κ' := by
  ext u i
  simp [pullbackTensorMap, Finset.sum_add_distrib]
theorem cotangentTensorMap_smul (O : RealFourSpace →L[ℝ] RealFourSpace) (c : ℝ) (κ : W →L[ℝ] W') :
    pullbackTensorMap O (c • κ) = c • pullbackTensorMap O κ := by
  ext u i
  simp [pullbackTensorMap, Finset.smul_sum, smul_comm c]
theorem selfDualTensorMap_add (q : ℍ) (κ κ' : W →L[ℝ] W') : selfDualTensorMap q (κ + κ') = selfDualTensorMap q κ + selfDualTensorMap q κ' := by
  ext u i
  simp [selfDualTensorMap, Finset.sum_add_distrib]
theorem selfDualTensorMap_smul (q : ℍ) (c : ℝ) (κ : W →L[ℝ] W') : selfDualTensorMap q (c • κ) = c • selfDualTensorMap q κ := by
  ext u i
  simp [selfDualTensorMap, Finset.smul_sum, smul_comm c]
end

def actOnConfigBilinear : FibreAlgebra r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V :=
  continuousBilinearMapOfBilinear (fun w u => w.actOnConfig u)
    (fun x x' y => orthogonalSum_ext (by simp [FibreAlgebra.actOnConfig, ← adjointEnd_apply, map_add, cotangentTensorMap_add])
      (by simp [FibreAlgebra.actOnConfig, ← positiveSpinorEnd_apply, map_add]))
    (fun c x y => orthogonalSum_ext (by simp [FibreAlgebra.actOnConfig, ← adjointEnd_apply, map_smul, cotangentTensorMap_smul])
      (by simp [FibreAlgebra.actOnConfig, ← positiveSpinorEnd_apply, map_smul]))
    (fun x y y' => orthogonalSum_ext (by simp [FibreAlgebra.actOnConfig]) (by simp [FibreAlgebra.actOnConfig]))
    (fun c x y => orthogonalSum_ext (by simp [FibreAlgebra.actOnConfig]) (by simp [FibreAlgebra.actOnConfig]))
theorem actOnConfigBilinear_apply (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) : actOnConfigBilinear w u = w.actOnConfig u := rfl

def actOnEquationBilinear : FibreAlgebra r s V →L[ℝ] EquationFibre r s V →L[ℝ] EquationFibre r s V :=
  continuousBilinearMapOfBilinear (fun w u => w.actOnEquation u)
    (fun x x' y => orthogonalSum_ext (by simp [FibreAlgebra.actOnEquation, ← adjointEnd_apply, map_add, selfDualTensorMap_add])
      (by simp [FibreAlgebra.actOnEquation, ← negativeSpinorEnd_apply, map_add]))
    (fun c x y => orthogonalSum_ext (by simp [FibreAlgebra.actOnEquation, ← adjointEnd_apply, map_smul, selfDualTensorMap_smul])
      (by simp [FibreAlgebra.actOnEquation, ← negativeSpinorEnd_apply, map_smul]))
    (fun x y y' => orthogonalSum_ext (by simp [FibreAlgebra.actOnEquation]) (by simp [FibreAlgebra.actOnEquation]))
    (fun c x y => orthogonalSum_ext (by simp [FibreAlgebra.actOnEquation]) (by simp [FibreAlgebra.actOnEquation]))
theorem actOnEquationBilinear_apply (w : FibreAlgebra r s V) (u : EquationFibre r s V) : actOnEquationBilinear w u = w.actOnEquation u := rfl

def negDerivMulStarBilinear : CotangentTensor (FibreAlgebra r s V) →L[ℝ] FibreAlgebra r s V →L[ℝ] ConfigurationFibre r s V :=
  continuousBilinearMapOfBilinear (fun τ w => FibreAlgebra.negDerivMulStar τ w)
    (fun x x' y => orthogonalSum_ext (by ext i; simp [FibreAlgebra.negDerivMulStar, ← algebraComponent_apply, map_add, add_mul]; abel) (by simp [FibreAlgebra.negDerivMulStar]))
    (fun c x y => orthogonalSum_ext (by ext i; simp [FibreAlgebra.negDerivMulStar, ← algebraComponent_apply, map_smul]) (by simp [FibreAlgebra.negDerivMulStar]))
    (fun x y y' => orthogonalSum_ext (by ext i; simp [FibreAlgebra.negDerivMulStar, ← algebraComponent_apply, map_add, mul_add]; abel)
      (by simp [FibreAlgebra.negDerivMulStar]))
    (fun c x y => orthogonalSum_ext (by ext i; simp [FibreAlgebra.negDerivMulStar, ← algebraComponent_apply, map_smul, gaugeAmbientAlgebra_star_smul])
      (by simp [FibreAlgebra.negDerivMulStar]))
theorem negDerivMulStarBilinear_apply (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) : negDerivMulStarBilinear τ w = FibreAlgebra.negDerivMulStar τ w := rfl

end FibreAlgebraLinearMaps
end MonopoleEquations
