import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedMetricOperatorSmoothness
open MonopoleEquations.BubbleGluing

theorem contDiffAt_of_contDiffAt_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RealFourSpace → RealFourSpace} {g : RealFourSpace → F}
    {a : RealFourSpace} (hφ : ContDiffAt ℝ ∞ φ a) (hinv : (fderiv ℝ φ a).IsInvertible)
    (hg : ContDiffAt ℝ ∞ (g ∘ φ) a) : ContDiffAt ℝ ∞ g (φ a) := by
  obtain ⟨e, he⟩ := hinv
  have hd : HasFDerivAt φ (e : RealFourSpace →L[ℝ] RealFourSpace) a := by
    rw [he]; exact (hφ.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hφ.hasStrictFDerivAt' hd hn
  have h1 := hφ.to_localInverse hd hn
  have h2 : ContDiffAt ℝ ∞ ((g ∘ φ) ∘ hφ.localInverse hd hn) (φ a) := by
    apply ContDiffAt.comp _ _ h1
    rw [hφ.localInverse_apply_image hd hn]; exact hg
  apply h2.congr_of_eventuallyEq
  filter_upwards [hs.eventually_right_inverse] with y hy
  simp only [Function.comp_apply, ContDiffAt.localInverse]
  rw [hy]

theorem isInvertible_of_det_ne_zero {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.det ≠ 0) : A.IsInvertible := by
  let v := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hu : IsUnit (LinearMap.toMatrix v v (A : RealFourSpace →ₗ[ℝ] RealFourSpace)).det := by
    rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr h
  refine ⟨(LinearEquiv.ofIsUnitDet hu).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  simp

theorem det_comp (A B : RealFourSpace →L[ℝ] RealFourSpace) : (A ∘L B).det = A.det * B.det := by
  show LinearMap.det ((A : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (B : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  exact LinearMap.det_comp _ _

theorem det_adjoint (A : RealFourSpace →L[ℝ] RealFourSpace) : (ContinuousLinearMap.adjoint A).det = A.det := by
  let v := EuclideanSpace.basisFun (Fin 4) ℝ
  show LinearMap.det (ContinuousLinearMap.adjoint A : RealFourSpace →ₗ[ℝ] RealFourSpace) = LinearMap.det (A : RealFourSpace →ₗ[ℝ] RealFourSpace)
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix v.toBasis,
    ← LinearMap.det_toMatrix v.toBasis, LinearMap.toMatrix_adjoint v v, Matrix.det_conjTranspose]
  simp

theorem abs_det_le_norm_pow_four (A : RealFourSpace →L[ℝ] RealFourSpace) : |A.det| ≤ 24 * ‖A‖ ^ 4 := by
  let v := EuclideanSpace.basisFun (Fin 4) ℝ
  show |LinearMap.det (A : RealFourSpace →ₗ[ℝ] RealFourSpace)| ≤ _
  rw [← LinearMap.det_toMatrix v.toBasis]
  have hx : ∀ i j, AbsoluteValue.abs (LinearMap.toMatrix v.toBasis v.toBasis (A : RealFourSpace →ₗ[ℝ] RealFourSpace) i j) ≤ ‖A‖ := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, AbsoluteValue.abs_apply]
    calc |(v.repr (A (v j))) i| ≤ ‖v.repr (A (v j))‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
      _ = ‖A (v j)‖ := v.repr.norm_map _
      _ ≤ ‖A‖ * ‖v j‖ := A.le_opNorm _
      _ = ‖A‖ := by simp [v]
  refine (Matrix.det_le hx).trans (le_of_eq ?_)
  simp [Nat.factorial]

theorem complexStructureCLM_apply (v : RealFourSpace) : complexStructureCLM v = complexStructure v := rfl

theorem complexStructureCLM_mul_self [Fact OrthogonalComplexStructureFacts] : complexStructureCLM * complexStructureCLM = -1 := by
  ext1 v
  show complexStructureCLM (complexStructureCLM v) = -v
  exact (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexStructure v

theorem inner_complexStructureCLM_complexStructureCLM [Fact OrthogonalComplexStructureFacts] (v w : RealFourSpace) : ⟪complexStructureCLM v, complexStructureCLM w⟫ = ⟪v, w⟫ := by
  have h : ∀ x, ‖complexStructureCLM x‖ = ‖x‖ := fun x => (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure x
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add, h, h, h]

theorem adjoint_complexStructureCLM [Fact OrthogonalComplexStructureFacts] : ContinuousLinearMap.adjoint complexStructureCLM = -complexStructureCLM := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h := inner_complexStructureCLM_complexStructureCLM (complexStructureCLM x) y
  have h2 : complexStructureCLM (complexStructureCLM x) = -x := by
    have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T x) complexStructureCLM_mul_self
    simpa using this
  rw [h2, inner_neg_left] at h
  simp [inner_neg_left, ← h]

theorem commute_complexStructureCLM_complexLinearPart [Fact OrthogonalComplexStructureFacts] (T : RealFourSpace →L[ℝ] RealFourSpace) : Commute complexStructureCLM (complexLinearPart T) := by
  have hs := complexStructureCLM_mul_self
  simp only [Commute, SemiconjBy, complexLinearPart, ContinuousLinearMap.mul_def] at *
  ext1 v
  have h : ∀ x, complexStructureCLM (complexStructureCLM x) = -x := fun x => by
    have := congrArg (fun S : RealFourSpace →L[ℝ] RealFourSpace => S x) hs; simpa using this
  simp [h, map_neg]
  abel

theorem commute_inverse {X A : RealFourSpace →L[ℝ] RealFourSpace} (h : Commute X A) : Commute X A.inverse := by
  by_cases hA : A.IsInvertible
  · obtain ⟨e, rfl⟩ := hA
    simp only [ContinuousLinearMap.inverse_equiv]
    simp only [Commute, SemiconjBy, ContinuousLinearMap.mul_def] at *
    ext1 v
    have := congrArg (fun S : RealFourSpace →L[ℝ] RealFourSpace => S (e.symm v)) h
    simp at this
    have h2 := congrArg e.symm this
    simp at h2
    simp [← h2]
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible hA]
    exact Commute.zero_right X

theorem commute_adjoint [Fact OrthogonalComplexStructureFacts] {A : RealFourSpace →L[ℝ] RealFourSpace} (h : Commute complexStructureCLM A) :
    Commute complexStructureCLM (ContinuousLinearMap.adjoint A) := by
  have := h.star_star
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_complexStructureCLM] at this
  exact Commute.neg_left_iff.mp this

theorem adjointConj_eq_star_mul_mul (A H : RealFourSpace →L[ℝ] RealFourSpace) : adjointConj A H = star A * H * A := by
  simp [adjointConj, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  rfl

theorem isSelfAdjoint_adjointConj {A H : RealFourSpace →L[ℝ] RealFourSpace} (hH : IsSelfAdjoint H) : IsSelfAdjoint (adjointConj A H) := by
  rw [adjointConj_eq_star_mul_mul]; exact hH.conjugate' A

theorem commute_adjointConj [Fact OrthogonalComplexStructureFacts] {A H : RealFourSpace →L[ℝ] RealFourSpace} (hA : Commute complexStructureCLM A) (hH : Commute complexStructureCLM H) :
    Commute complexStructureCLM (adjointConj A H) := by
  rw [adjointConj_eq_star_mul_mul, ContinuousLinearMap.star_eq_adjoint]
  exact ((commute_adjoint hA).mul_right hH).mul_right hA

theorem isSelfAdjoint_smul {H : RealFourSpace →L[ℝ] RealFourSpace} (r : ℝ) (hH : IsSelfAdjoint H) : IsSelfAdjoint (r • H) := by
  simp [IsSelfAdjoint, star_smul, hH.star_eq]

theorem isSelfAdjoint_of_inner_apply_eq {H : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫) : IsSelfAdjoint H := by
  have := (ContinuousLinearMap.eq_adjoint_iff H H).mpr h
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; exact this.symm

theorem inner_apply_eq_of_isSelfAdjoint {H : RealFourSpace →L[ℝ] RealFourSpace} (h : IsSelfAdjoint H) (v w : RealFourSpace) : ⟪H v, w⟫ = ⟪v, H w⟫ := by
  have h' : ContinuousLinearMap.adjoint H = H := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact h.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, h']

theorem commute_complexStructureCLM_of_apply_complexStructure {H : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, H (complexStructure v) = complexStructure (H v)) : Commute complexStructureCLM H := by
  ext1 v; exact (h v).symm

theorem apply_complexStructure_of_commute_complexStructureCLM {H : RealFourSpace →L[ℝ] RealFourSpace} (h : Commute complexStructureCLM H) (v : RealFourSpace) : H (complexStructure v) = complexStructure (H v) := by
  have := congrArg (fun S : RealFourSpace →L[ℝ] RealFourSpace => S v) h
  exact this.symm
end MonopoleEquations.GluedMetricOperatorSmoothness
