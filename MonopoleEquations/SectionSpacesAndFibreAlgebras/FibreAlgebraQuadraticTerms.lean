import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraMultiplicationBilinear
open scoped RealInnerProductSpace Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraLinearMaps
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def bracketTensor (x y : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (x i) (y j)
theorem bracketTensor_add_left (x x' y : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketTensor (x + x') y = bracketTensor x y + bracketTensor x' y := by
  ext i j; simp [bracketTensor]
theorem bracketTensor_add_right (x y y' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketTensor x (y + y') = bracketTensor x y + bracketTensor x y' := by
  ext i j; simp [bracketTensor]
theorem bracketTensor_smul_left (c : ℝ) (x y : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketTensor (c • x) y = c • bracketTensor x y := by
  ext i j; simp [bracketTensor]
theorem bracketTensor_smul_right (c : ℝ) (x y : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketTensor x (c • y) = c • bracketTensor x y := by
  ext i j; simp [bracketTensor]

variable (P : QuaternionicRepresentation r s V)

def uncoupledQuadratic (u v : ConfigurationFibre r s V) : EquationFibre r s V :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • selfDualComponents _ (antisymmetrize _ (bracketTensor u.fst v.fst)), ∑ i, P.symbol i (P.infinitesimalAction (u.fst i) v.snd))

def uncoupledBilinearMap : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] EquationFibre r s V :=
  continuousBilinearMapOfBilinear (uncoupledQuadratic P)
    (fun x x' y => orthogonalSum_ext (by simp [uncoupledQuadratic, bracketTensor_add_left]) (by simp [uncoupledQuadratic, Finset.sum_add_distrib]))
    (fun c x y => orthogonalSum_ext (by simp [uncoupledQuadratic, bracketTensor_smul_left, smul_comm c]) (by simp [uncoupledQuadratic, Finset.smul_sum]))
    (fun x y y' => orthogonalSum_ext (by simp [uncoupledQuadratic, bracketTensor_add_right]) (by simp [uncoupledQuadratic, Finset.sum_add_distrib]))
    (fun c x y => orthogonalSum_ext (by simp [uncoupledQuadratic, bracketTensor_smul_right, smul_comm c]) (by simp [uncoupledQuadratic, Finset.smul_sum]))

theorem scaledMomentMap_add_coeff (c c' : GaugeFactor r s → ℝ) (v w : V) : P.scaledMomentMap (c + c') v w = P.scaledMomentMap c v w + P.scaledMomentMap c' v w := by
  ext a α; simp [QuaternionicRepresentation.scaledMomentMap, InfinitesimalGaugeAlgebra.couplingScale, add_mul]
theorem scaledMomentMap_smul_coeff (k : ℝ) (c : GaugeFactor r s → ℝ) (v w : V) : P.scaledMomentMap (k • c) v w = k • P.scaledMomentMap c v w := by
  ext a α; simp [QuaternionicRepresentation.scaledMomentMap, InfinitesimalGaugeAlgebra.couplingScale, mul_assoc]
theorem scaledMomentMap_add_left (c : GaugeFactor r s → ℝ) (v v' w : V) : P.scaledMomentMap c (v + v') w = P.scaledMomentMap c v w + P.scaledMomentMap c v' w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_smul_left (c : GaugeFactor r s → ℝ) (k : ℝ) (v w : V) : P.scaledMomentMap c (k • v) w = k • P.scaledMomentMap c v w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_add_right (c : GaugeFactor r s → ℝ) (v w w' : V) : P.scaledMomentMap c v (w + w') = P.scaledMomentMap c v w + P.scaledMomentMap c v w' := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_smul_right (c : GaugeFactor r s → ℝ) (k : ℝ) (v w : V) : P.scaledMomentMap c v (k • w) = k • P.scaledMomentMap c v w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

def couplingQuadratic (c : GaugeFactor r s → ℝ) (u v : ConfigurationFibre r s V) : EquationFibre r s V := WithLp.toLp 2 (P.scaledMomentMap c u.snd v.snd, 0)

def couplingBilinearMap (c : GaugeFactor r s → ℝ) : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] EquationFibre r s V :=
  continuousBilinearMapOfBilinear (couplingQuadratic P c)
    (fun x x' y => orthogonalSum_ext (by simp [couplingQuadratic, scaledMomentMap_add_left]) (by simp [couplingQuadratic]))
    (fun k x y => orthogonalSum_ext (by simp [couplingQuadratic, scaledMomentMap_smul_left]) (by simp [couplingQuadratic]))
    (fun x y y' => orthogonalSum_ext (by simp [couplingQuadratic, scaledMomentMap_add_right]) (by simp [couplingQuadratic]))
    (fun k x y => orthogonalSum_ext (by simp [couplingQuadratic, scaledMomentMap_smul_right]) (by simp [couplingQuadratic]))

def couplingToBilinearMap : (GaugeFactor r s → ℝ) →L[ℝ] ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] EquationFibre r s V :=
  continuousLinearMapOfLinear (couplingBilinearMap P)
    (fun c c' => by
      ext u v
      exact orthogonalSum_ext (by simp [couplingBilinearMap, couplingQuadratic, scaledMomentMap_add_coeff]) (by simp [couplingBilinearMap, couplingQuadratic]))
    (fun k c => by
      ext u v
      exact orthogonalSum_ext (by simp [couplingBilinearMap, couplingQuadratic, scaledMomentMap_smul_coeff]) (by simp [couplingBilinearMap, couplingQuadratic]))

theorem uncoupledBilinearMap_sub_couplingToBilinearMap_apply (c : GaugeFactor r s → ℝ) (u v : ConfigurationFibre r s V) : (uncoupledBilinearMap P - couplingToBilinearMap P c) u v = P.equationQuadraticPart c u v :=
  orthogonalSum_ext (by simp [uncoupledBilinearMap, couplingToBilinearMap, couplingBilinearMap, uncoupledQuadratic, couplingQuadratic, QuaternionicRepresentation.equationQuadraticPart, bracketTensor]) (by simp [uncoupledBilinearMap, couplingToBilinearMap, couplingBilinearMap, uncoupledQuadratic, couplingQuadratic, QuaternionicRepresentation.equationQuadraticPart])

theorem contDiff_uncoupledBilinearMap_sub_couplingToBilinearMap : ContDiff ℝ ∞ (fun c => uncoupledBilinearMap P - couplingToBilinearMap P c) :=
  contDiff_const.sub (couplingToBilinearMap P).contDiff

end FibreAlgebraLinearMaps
end MonopoleEquations
