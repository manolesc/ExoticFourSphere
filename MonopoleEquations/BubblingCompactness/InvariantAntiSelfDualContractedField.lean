import MonopoleEquations.BubblingCompactness.InvariantAntiSelfDualQuaternionCoords
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace InvariantAntiSelfDualPotential
variable {r s : ℕ}

def contractLeftMulVectorField (A : GaugePotential r s) (I : ℍ) (y : RealFourSpace) : InfinitesimalGaugeAlgebra r s := contract (leftRightMulCLM I 1 y) (A y)

theorem contractLeftMulVectorField_eq (A : GaugePotential r s) (I : ℍ) : contractLeftMulVectorField A I = fun y => ∑ m, leftRightMulCLM I 1 y m • A y m := rfl

theorem bracket_eq_ofGaugeAlgebra_commutator (a b : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket a b = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra a * InfinitesimalGaugeAlgebra.toGaugeAlgebra b - InfinitesimalGaugeAlgebra.toGaugeAlgebra b * InfinitesimalGaugeAlgebra.toGaugeAlgebra a) := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem bracket_anticomm (a b : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket a b = -InfinitesimalGaugeAlgebra.bracket b a := by
  rw [bracket_eq_ofGaugeAlgebra_commutator, bracket_eq_ofGaugeAlgebra_commutator, ← map_neg, neg_sub]

theorem flat_directionalDeriv_eq_fderiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (i : Fin 4) (x : RealFourSpace) :
    Frame.flat.directionalDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

theorem fderiv_apply_eq_sum_flat_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (x v : RealFourSpace) :
    fderiv ℝ f x v = ∑ i, v i • Frame.flat.directionalDeriv i f x := by
  have h := Frame.apply_eq_sum_basisVector Frame.flat x v
  have h2 : Frame.flat x v = v := rfl
  rw [h2] at h
  conv_lhs => rw [h]
  simp [map_sum, map_smul, flat_directionalDeriv_eq_fderiv, Frame.basisVector, Frame.flat]

theorem fieldStrength_flat (A : GaugePotential r s) (x : RealFourSpace) (m j : Fin 4) :
    fieldStrength Frame.flat A x m j = Frame.flat.directionalDeriv m (fun y => A y j) x - Frame.flat.directionalDeriv j (fun y => A y m) x +
      InfinitesimalGaugeAlgebra.bracket (A x m) (A x j) := by
  simp [fieldStrength]

theorem flat_directionalDeriv_leftRightMulCLM (I : ℍ) (m j : Fin 4) (x : RealFourSpace) :
    Frame.flat.directionalDeriv j (fun z => leftRightMulCLM I 1 z m) x = leftRightMulCLM I 1 (EuclideanSpace.single j 1) m := by
  have : (fun z => leftRightMulCLM I 1 z m) = fun z => (piLpProj ℝ m ∘L leftRightMulCLM I 1) z := rfl
  rw [this, flat_directionalDeriv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl

theorem differentiableAt_of_contDiffOn_compl_zero {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A {0}ᶜ) {y : RealFourSpace} (hy : y ≠ 0) :
    DifferentiableAt ℝ A y :=
  (Frame.isSmoothOn_flat isOpen_compl_singleton).differentiableAt hA hy

theorem differentiableAt_apply_of_contDiffOn_compl_zero {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A {0}ᶜ) {y : RealFourSpace} (hy : y ≠ 0) (j : Fin 4) :
    DifferentiableAt ℝ (fun z => A z j) y :=
  (piLpProj (InfinitesimalGaugeAlgebra r s) j).differentiableAt.comp y (differentiableAt_of_contDiffOn_compl_zero hA hy)

theorem sum_smul_add_sum_directionalDeriv_eq_zero {A : GaugePotential r s} {I : ℍ} (hA : ContDiffOn ℝ ∞ A {0}ᶜ)
    (hinv : ∀ (σ : ℝ) y, y ≠ 0 → pullbackSimilarity A 0 (NormedSpace.exp (σ • I)) y = A y) (y : RealFourSpace) (hy : y ≠ 0)
    (i : Fin 4) : ∑ j, leftRightMulCLM I 1 (EuclideanSpace.single i 1) j • A y j +
      ∑ m, leftRightMulCLM I 1 y m • Frame.flat.directionalDeriv m (fun z => A z i) y = 0 := by
  set p : ℝ → ℍ := fun σ => NormedSpace.exp (σ • I) with hpdef
  have hp : HasDerivAt p I 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) I (0 : ℝ)
    simpa using this
  have hp0 : p 0 = 1 := by simp [p]
  have hv : ∀ v : RealFourSpace, HasDerivAt (fun σ => leftRightMulCLM (p σ) 1 v) (leftRightMulCLM I 1 v) 0 := by
    intro v
    exact (mulRightCLM v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have hcomp : ∀ v : RealFourSpace, ∀ j : Fin 4, HasDerivAt (fun σ => leftRightMulCLM (p σ) 1 v j) (leftRightMulCLM I 1 v j) 0 := by
    intro v j
    exact (piLpProj ℝ j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hv v)
  have hAj : ∀ j : Fin 4, HasDerivAt (fun σ => A (leftRightMulCLM (p σ) 1 y) j)
      (fderiv ℝ (fun z => A z j) y (leftRightMulCLM I 1 y)) 0 := by
    intro j
    have h1 : HasFDerivAt (fun z => A z j) (fderiv ℝ (fun z => A z j) y) (leftRightMulCLM (p 0) 1 y) := by
      rw [hp0, leftRightMulCLM_one_one_apply]; exact (differentiableAt_apply_of_contDiffOn_compl_zero hA hy j).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) (hv y)
  have hsum : HasDerivAt
      (fun σ => ∑ j, leftRightMulCLM (p σ) 1 (EuclideanSpace.single i 1) j • A (leftRightMulCLM (p σ) 1 y) j)
      (∑ j, (leftRightMulCLM (p 0) 1 (EuclideanSpace.single i 1) j • fderiv ℝ (fun z => A z j) y (leftRightMulCLM I 1 y) +
        leftRightMulCLM I 1 (EuclideanSpace.single i 1) j • A (leftRightMulCLM (p 0) 1 y) j)) 0 :=
    HasDerivAt.fun_sum fun j _ => (hcomp _ j).smul (hAj j)
  have hconst : (fun σ => ∑ j, leftRightMulCLM (p σ) 1 (EuclideanSpace.single i 1) j •
      A (leftRightMulCLM (p σ) 1 y) j) = fun _ => A y i := by
    funext σ
    have := congrArg (fun w : CotangentTensor (InfinitesimalGaugeAlgebra r s) => w i) (hinv σ y hy)
    simpa [pullbackSimilarity, pullbackPotential, quaternionAffineMap, cotangentTensorMap_apply] using this
  rw [hconst] at hsum
  have h0 := hsum.unique (hasDerivAt_const (0 : ℝ) (A y i))
  rw [hp0, leftRightMulCLM_one_one_apply, leftRightMulCLM_one_one_apply] at h0
  rw [Finset.sum_add_distrib] at h0
  have hs : ∑ j, (EuclideanSpace.single i 1 : RealFourSpace) j • fderiv ℝ (fun z => A z j) y (leftRightMulCLM I 1 y) =
      fderiv ℝ (fun z => A z i) y (leftRightMulCLM I 1 y) := by
    simp [PiLp.single_apply]
  rw [hs, fderiv_apply_eq_sum_flat_directionalDeriv] at h0
  rw [add_comm]; exact h0

theorem covariantDerivAlong_contractLeftMulVectorField {A : GaugePotential r s} {I : ℍ} (hA : ContDiffOn ℝ ∞ A {0}ᶜ)
    (hinv : ∀ (σ : ℝ) y, y ≠ 0 → pullbackSimilarity A 0 (NormedSpace.exp (σ • I)) y = A y) (y : RealFourSpace) (hy : y ≠ 0)
    (j : Fin 4) : covariantDerivAlong Frame.flat (adjointConnection A) j (contractLeftMulVectorField A I) y =
      -∑ m, leftRightMulCLM I 1 y m • fieldStrength Frame.flat A y m j := by
  have hd : ∀ m, DifferentiableAt ℝ (fun z => leftRightMulCLM I 1 z m) y := fun m =>
    (piLpProj ℝ m ∘L leftRightMulCLM I 1).differentiableAt
  have h1 : Frame.flat.directionalDeriv j (contractLeftMulVectorField A I) y = ∑ m, (leftRightMulCLM I 1 (EuclideanSpace.single j 1) m • A y m +
      leftRightMulCLM I 1 y m • Frame.flat.directionalDeriv j (fun z => A z m) y) := by
    rw [contractLeftMulVectorField_eq, Frame.directionalDeriv_sum (f := fun m z => leftRightMulCLM I 1 z m • A z m) _
      (fun m _ => (hd m).smul (differentiableAt_apply_of_contDiffOn_compl_zero hA hy m))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Frame.directionalDeriv_smul (hd m) (differentiableAt_apply_of_contDiffOn_compl_zero hA hy m), flat_directionalDeriv_leftRightMulCLM]
  have hk := sum_smul_add_sum_directionalDeriv_eq_zero hA hinv y hy j
  have h2 : covariantDerivAlong Frame.flat (adjointConnection A) j (contractLeftMulVectorField A I) y =
      Frame.flat.directionalDeriv j (contractLeftMulVectorField A I) y + InfinitesimalGaugeAlgebra.bracket (A y j) (contractLeftMulVectorField A I y) := rfl
  rw [h2, h1, Finset.sum_add_distrib, eq_neg_of_add_eq_zero_left hk]
  have h3 : InfinitesimalGaugeAlgebra.bracket (A y j) (contractLeftMulVectorField A I y) = -∑ m, leftRightMulCLM I 1 y m • InfinitesimalGaugeAlgebra.bracket (A y m) (A y j) := by
    rw [contractLeftMulVectorField_eq, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, bracket_anticomm, smul_neg]
  rw [h3]
  simp only [fieldStrength_flat, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end InvariantAntiSelfDualPotential
end MonopoleEquations
