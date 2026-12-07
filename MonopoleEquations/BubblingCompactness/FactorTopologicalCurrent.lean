import MonopoleEquations.BubblingCompactness.TopologicalCurrent
import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace TopologicalCurrentDivergence
variable {r s : ℕ}

theorem integral_partialDeriv_eq_zero (g : RealFourSpace → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (k : Fin 4) :
    ∫ x, partialDeriv g k x = 0 := by
  have hd : ∀ x, DifferentiableAt ℝ g x := fun x => (hg.differentiable (by norm_num)) x
  have hcf : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single k 1) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hI : Integrable (fun x => fderiv ℝ g x (EuclideanSpace.single k 1)) :=
    hcf.integrable_of_hasCompactSupport ((hc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [h0]))
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : RealFourSpace => (1 : ℝ)) (g := g) (v := EuclideanSpace.single k 1)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hI)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)
  simpa [partialDeriv] using h

theorem integrable_partialDeriv (g : RealFourSpace → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (k : Fin 4) :
    Integrable fun x => partialDeriv g k x :=
  ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [h0]))

def factorCoupling : GaugeFactor r s → ℝ
  | .inl _ => 2
  | .inr _ => 0

def factorComponents : GaugeFactor r s → GaugePotential r s → Fin 4 → Fin 3 → RealFourSpace → ℝ
  | .inl a, A => fun i m y => A y i (.inl (a, m))
  | .inr b, A => fun i m y => if m = 0 then A y i (.inr b) else 0

def factorCurrent (f : GaugeFactor r s) (A : GaugePotential r s) (i : Fin 4) : RealFourSpace → ℝ := topologicalCurrent (factorCoupling f) (factorComponents f A) i

theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have hv : ∀ i, Frame.flat.basisVector i = fun _ => EuclideanSpace.single i (1 : ℝ) := fun i => rfl
  simp [Frame.structureCoeff, VectorField.lieBracket, hv]

def coordFunctional (j : Fin 4) (α : GaugeAlgebraBasisIndex r s) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] ℝ := piLpProj ℝ α ∘L piLpProj (InfinitesimalGaugeAlgebra r s) j

theorem partialDeriv_eq_fderiv_apply (A : GaugePotential r s) (x : RealFourSpace) (hA : DifferentiableAt ℝ A x) (i j : Fin 4) (α : GaugeAlgebraBasisIndex r s) :
    partialDeriv (fun y => A y j α) i x = fderiv ℝ A x (EuclideanSpace.single i 1) j α := by
  have h := (coordFunctional j α).hasFDerivAt.comp x hA.hasFDerivAt
  rw [show (fun y => A y j α) = (coordFunctional j α) ∘ A from rfl]
  unfold partialDeriv; rw [h.fderiv]; rfl

theorem fieldStrength_flat_eq (A : GaugePotential r s) (x : RealFourSpace) (hA : DifferentiableAt ℝ A x) (i j : Fin 4) (α : GaugeAlgebraBasisIndex r s) :
    fieldStrength Frame.flat A x i j α = partialDeriv (fun y => A y j α) i x - partialDeriv (fun y => A y i α) j x +
      InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) α := by
  rw [partialDeriv_eq_fderiv_apply A x hA, partialDeriv_eq_fderiv_apply A x hA]
  have h : ∀ j, fderiv ℝ (fun y => A y j) x = piLpProj (InfinitesimalGaugeAlgebra r s) j ∘L fderiv ℝ A x := fun j =>
    ((piLpProj (InfinitesimalGaugeAlgebra r s) j).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  simp [fieldStrength, Frame.directionalDeriv, Frame.basisVector, structureCoeff_flat, h]
  rfl

theorem topologicalChargeDensity_eq (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) : topologicalChargeDensity f F =
    4 * ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then
      F 0 1 α * F 2 3 α + F 0 2 α * F 3 1 α + F 0 3 α * F 1 2 α else 0 := by
  simp only [topologicalChargeDensity, Fin.sum_univ_three, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · simp [selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp

end TopologicalCurrentDivergence
end MonopoleEquations
