import MonopoleEquations.BundlePairOrientation.CocycleConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace StandardCoordinateCocycle

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def coordinateMatrixEntry (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (f : W →L[ℝ] W) (j i : ι) : ℝ :=
  e (f (e.symm (EuclideanSpace.single j 1))) i
theorem matrixEntry_one (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (j i : ι) :
    coordinateMatrixEntry e 1 j i = if i = j then 1 else 0 := by
  simp [coordinateMatrixEntry]
end

def selfDualPairLinearEquiv : OrthogonalSum (SelfDualTensor ℝ) (SelfDualTensor ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ BifundamentalIndex where
  toFun w := WithLp.toLp 2 fun i => if i.1 = 0 then w.fst i.2 else w.snd i.2
  map_add' x y := by ext i; by_cases h : i.1 = 0 <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i.1 = 0 <;> simp [h]
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 fun a => y (0, a), WithLp.toLp 2 fun a => y (1, a))
  left_inv w := by
    apply WithLp.ofLp_injective 2
    ext a <;> simp
  right_inv y := by
    ext ⟨m, a⟩
    fin_cases m <;> simp
def selfDualPairIsometry : OrthogonalSum (SelfDualTensor ℝ) (SelfDualTensor ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ BifundamentalIndex := selfDualPairLinearEquiv.isometryOfInner fun x y => by
  simp [selfDualPairLinearEquiv, WithLp.prod_inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
theorem selfDualPairIsometry_apply (w : OrthogonalSum (SelfDualTensor ℝ) (SelfDualTensor ℝ)) (i : BifundamentalIndex) :
    selfDualPairIsometry w i = if i.1 = 0 then w.fst i.2 else w.snd i.2 := rfl
theorem selfDualPairIsometry_symm_fst (y : EuclideanSpace ℝ BifundamentalIndex) (a : Fin 3) : (selfDualPairIsometry.symm y).fst a = y (0, a) := rfl
theorem selfDualPairIsometry_symm_snd (y : EuclideanSpace ℝ BifundamentalIndex) (a : Fin 3) : (selfDualPairIsometry.symm y).snd a = y (1, a) := rfl

def realPairLinearEquiv : OrthogonalSum ℝ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun w := WithLp.toLp 2 ![w.fst, w.snd]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun y := WithLp.toLp 2 (y 0, y 1)
  left_inv w := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
def realPairIsometry : OrthogonalSum ℝ ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := realPairLinearEquiv.isometryOfInner fun x y => by
  simp [realPairLinearEquiv, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]

def quaternionLinearEquiv : ℍ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 (quaternionCoords p)
  map_add' x y := by ext i; fin_cases i <;> simp [quaternionCoords]
  map_smul' c x := by ext i; fin_cases i <;> simp [quaternionCoords]
  invFun y := quaternionMk (y 0) (y 1) (y 2) (y 3)
  left_inv p := by ext <;> simp [quaternionCoords]
  right_inv y := by ext i; fin_cases i <;> simp [quaternionCoords]
def quaternionIsometry : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := quaternionLinearEquiv.isometryOfInner fun x y => by
  simp [quaternionLinearEquiv, PiLp.inner_apply, Fin.sum_univ_four, quaternionCoords, quaternion_inner_eq_coords]
  ring

end StandardCoordinateCocycle
end MonopoleEquations
