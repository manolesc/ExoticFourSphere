import MonopoleEquations.BubblingCompactness.HomotopyPullbackGaugeAlgebra
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace HomotopyPullbackPotential
variable {r s : ℕ}

theorem flat_structureCoeff (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have hv : ∀ i, Frame.flat.basisVector i = fun _ => EuclideanSpace.single i (1 : ℝ) := fun i => rfl
  simp [Frame.structureCoeff, VectorField.lieBracket, hv]

theorem fderiv_apply_coord (A : GaugePotential r s) (y : RealFourSpace) (hA : DifferentiableAt ℝ A y) (n : Fin 4) (w : RealFourSpace) :
    fderiv ℝ (fun y => A y n) y w = fderiv ℝ A y w n := by
  have h := (piLpProj (InfinitesimalGaugeAlgebra r s) n).hasFDerivAt.comp y hA.hasFDerivAt
  rw [show (fun y => A y n) = (piLpProj (InfinitesimalGaugeAlgebra r s) n) ∘ A from rfl, h.fderiv]
  simp

theorem fieldStrength_flat (A : GaugePotential r s) (y : RealFourSpace) (hA : DifferentiableAt ℝ A y) (m n : Fin 4) :
    fieldStrength Frame.flat A y m n = fderiv ℝ A y (EuclideanSpace.single m 1) n -
      fderiv ℝ A y (EuclideanSpace.single n 1) m + InfinitesimalGaugeAlgebra.bracket (A y m) (A y n) := by
  simp [fieldStrength, Frame.directionalDeriv, Frame.basisVector, flat_structureCoeff, fderiv_apply_coord A y hA]
  rfl

theorem fderiv_apply_eq_sum_smul_single (A : GaugePotential r s) (y : RealFourSpace) (p : RealFourSpace) (n : Fin 4) :
    fderiv ℝ A y p n = ∑ m, p m • fderiv ℝ A y (EuclideanSpace.single m 1) n := by
  conv_lhs => rw [eq_sum_smul_single p]
  simp [map_sum, map_smul]

theorem toAmbientOneForm_curvature_eq_sum_fieldStrength (A : GaugePotential r s) (y : RealFourSpace) (hA : DifferentiableAt ℝ A y) (p q : RealFourSpace) :
    fderiv ℝ (fun y => toAmbientOneForm (A y)) y p q - fderiv ℝ (fun y => toAmbientOneForm (A y)) y q p +
      (toAmbientOneForm (A y) p * toAmbientOneForm (A y) q - toAmbientOneForm (A y) q * toAmbientOneForm (A y) p) =
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, ∑ n, (p m * q n) • fieldStrength Frame.flat A y m n) := by
  have hL : HasFDerivAt (fun y => toAmbientOneForm (A y)) (toAmbientOneForm ∘L fderiv ℝ A y) y :=
    toAmbientOneForm.hasFDerivAt.comp y hA.hasFDerivAt
  rw [hL.fderiv]
  set D : Fin 4 → Fin 4 → InfinitesimalGaugeAlgebra r s := fun m n => fderiv ℝ A y (EuclideanSpace.single m 1) n
  set a : Fin 4 → GaugeAmbientAlgebra r s := fun m => InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y m)
  have h1 : toAmbientOneForm (fderiv ℝ A y p) q = ∑ m, ∑ n, (p m * q n) • InfinitesimalGaugeAlgebra.toGaugeAlgebra (D m n) := by
    rw [toAmbientOneForm_apply]; simp_rw [fderiv_apply_eq_sum_smul_single A y p]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm]
  have h2 : toAmbientOneForm (fderiv ℝ A y q) p = ∑ m, ∑ n, (p m * q n) • InfinitesimalGaugeAlgebra.toGaugeAlgebra (D n m) := by
    rw [toAmbientOneForm_apply]; simp_rw [fderiv_apply_eq_sum_smul_single A y q]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rfl
  have h3 : toAmbientOneForm (A y) p * toAmbientOneForm (A y) q = ∑ m, ∑ n, (p m * q n) • (a m * a n) := by
    rw [toAmbientOneForm_apply, toAmbientOneForm_apply, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, a]
  have h4 : toAmbientOneForm (A y) q * toAmbientOneForm (A y) p = ∑ m, ∑ n, (p m * q n) • (a n * a m) := by
    rw [toAmbientOneForm_apply, toAmbientOneForm_apply, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [smul_mul_smul_comm, mul_comm (q n)]
  have h5 : InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, ∑ n, (p m * q n) • fieldStrength Frame.flat A y m n) =
      ∑ m, ∑ n, (p m * q n) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (D m n) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (D n m) + (a m * a n - a n * a m)) := by
    simp only [map_sum, map_smul, fieldStrength_flat A y hA, map_add, map_sub, toGaugeAlgebra_bracket, D, a]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h1, h2, h3, h4, h5]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [smul_add, smul_sub]

end HomotopyPullbackPotential
end MonopoleEquations
