import MonopoleEquations.BundlePairOrientation.SelfDualPairIsometry
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace StandardCoordinateCocycle

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {W₁ W₂ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

def orthogonalSumLinearEquiv (e₁ : W₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (e₂ : W₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) :
    OrthogonalSum W₁ W₂ ≃ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun w := WithLp.toLp 2 (Sum.elim (fun i => e₁ w.fst i) (fun i => e₂ w.snd i))
  map_add' x y := by ext (i | i) <;> simp
  map_smul' c x := by ext (i | i) <;> simp
  invFun y := WithLp.toLp 2 (e₁.symm (WithLp.toLp 2 fun i => y (.inl i)),
    e₂.symm (WithLp.toLp 2 fun i => y (.inr i)))
  left_inv w := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  right_inv y := by ext (i | i) <;> simp

def orthogonalSumLinearIsometryEquiv (e₁ : W₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (e₂ : W₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) :
    OrthogonalSum W₁ W₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) := (orthogonalSumLinearEquiv e₁ e₂).isometryOfInner fun x y => by
  rw [WithLp.prod_inner_apply, ← e₁.inner_map_map, ← e₂.inner_map_map]
  simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

theorem toLp_single_inl_inl (j : ι) : (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inl j : ι ⊕ κ) (1 : ℝ))
    (Sum.inl i) : EuclideanSpace ℝ ι) = EuclideanSpace.single j 1 := by
  ext i; simp [PiLp.single_apply]

theorem toLp_single_inl_inr (j : ι) : (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inl j : ι ⊕ κ) (1 : ℝ))
    (Sum.inr i) : EuclideanSpace ℝ κ) = 0 := by
  ext i; simp [PiLp.single_apply]

theorem toLp_single_inr_comp_inr (j : κ) : (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inr j : ι ⊕ κ) (1 : ℝ))
    (Sum.inr i) : EuclideanSpace ℝ κ) = EuclideanSpace.single j 1 := by
  ext i; simp [PiLp.single_apply]

theorem toLp_single_inr_comp_inl_eq_zero (j : κ) : (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inr j : ι ⊕ κ) (1 : ℝ))
    (Sum.inl i) : EuclideanSpace ℝ ι) = 0 := by
  ext i; simp [PiLp.single_apply]

variable (e₁ : W₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (e₂ : W₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ)
  (f : W₁ →L[ℝ] W₁) (g : W₂ →L[ℝ] W₂)

theorem matrixEntry_orthogonalSumMap_inl_inl (j i : ι) : coordinateMatrixEntry (orthogonalSumLinearIsometryEquiv e₁ e₂) (orthogonalSumMap f g) (.inl j) (.inl i) = coordinateMatrixEntry e₁ f j i := by
  show e₁ (f (e₁.symm (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inl j : ι ⊕ κ) (1 : ℝ))
    (Sum.inl i)))) i = _
  rw [toLp_single_inl_inl]; rfl

theorem matrixEntry_orthogonalSumMap_inl_inr (j : ι) (i : κ) : coordinateMatrixEntry (orthogonalSumLinearIsometryEquiv e₁ e₂) (orthogonalSumMap f g) (.inl j) (.inr i) = 0 := by
  show e₂ (g (e₂.symm (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inl j : ι ⊕ κ) (1 : ℝ))
    (Sum.inr i)))) i = _
  rw [toLp_single_inl_inr]; simp

theorem matrixEntry_orthogonalSumMap_inr_inl (j : κ) (i : ι) : coordinateMatrixEntry (orthogonalSumLinearIsometryEquiv e₁ e₂) (orthogonalSumMap f g) (.inr j) (.inl i) = 0 := by
  show e₁ (f (e₁.symm (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inr j : ι ⊕ κ) (1 : ℝ))
    (Sum.inl i)))) i = _
  rw [toLp_single_inr_comp_inl_eq_zero]; simp

theorem matrixEntry_orthogonalSumMap_inr_inr (j i : κ) : coordinateMatrixEntry (orthogonalSumLinearIsometryEquiv e₁ e₂) (orthogonalSumMap f g) (.inr j) (.inr i) = coordinateMatrixEntry e₂ g j i := by
  show e₂ (g (e₂.symm (WithLp.toLp 2 fun i => (EuclideanSpace.single (Sum.inr j : ι ⊕ κ) (1 : ℝ))
    (Sum.inr i)))) i = _
  rw [toLp_single_inr_comp_inr]; rfl
end

theorem toLp_single_comp_mk (j : BifundamentalIndex) (m : Fin 2) : (WithLp.toLp 2 fun a => (EuclideanSpace.single j (1 : ℝ) :
    EuclideanSpace ℝ BifundamentalIndex) (m, a) : SelfDualTensor ℝ) = if j.1 = m then EuclideanSpace.single j.2 1 else 0 := by
  ext a
  rcases j with ⟨j1, j2⟩
  by_cases h : j1 = m
  · subst h; simp [PiLp.single_apply]
  · simp [PiLp.single_apply, h, Ne.symm h]

theorem matrixEntry_selfDualPairIsometry_orthogonalSumMap (f g : SelfDualTensor ℝ →L[ℝ] SelfDualTensor ℝ) (j i : BifundamentalIndex) : coordinateMatrixEntry selfDualPairIsometry (orthogonalSumMap f g) j i =
    if i.1 = 0 then f (if j.1 = 0 then EuclideanSpace.single j.2 1 else 0) i.2
    else g (if j.1 = 1 then EuclideanSpace.single j.2 1 else 0) i.2 := by
  show (if i.1 = 0 then (f (WithLp.toLp 2 fun a => (EuclideanSpace.single j (1 : ℝ) :
    EuclideanSpace ℝ BifundamentalIndex) (0, a))) i.2 else (g (WithLp.toLp 2 fun a => (EuclideanSpace.single j (1 : ℝ) :
    EuclideanSpace ℝ BifundamentalIndex) (1, a))) i.2) = _
  rw [toLp_single_comp_mk, toLp_single_comp_mk]

theorem selfDualTensorMap_single_apply (q : ℍ) (a b : Fin 3) :
    selfDualTensorMap q (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single b 1) a = conjImMatrix q a b := by
  simp [selfDualTensorMap, PiLp.single_apply]

theorem quaternionIsometry_symm_single (n : Fin 4) : quaternionIsometry.symm (EuclideanSpace.single n 1) = quaternionBasis n := by
  show quaternionMk _ _ _ _ = _
  fin_cases n <;> ext <;> simp [quaternionBasis, PiLp.single_apply]

theorem matrixEntry_quaternionIsometry_mulLeftRight (g : ℍ) (m n : Fin 4) :
    coordinateMatrixEntry quaternionIsometry (ContinuousLinearMap.mulLeftRight ℝ ℍ g (star g)) n m = leftRightMulMatrix g g m n := by
  simp only [coordinateMatrixEntry, quaternionIsometry_symm_single, ContinuousLinearMap.mulLeftRight_apply]
  rfl

end StandardCoordinateCocycle
end MonopoleEquations
