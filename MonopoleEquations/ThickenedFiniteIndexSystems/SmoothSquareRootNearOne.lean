import MonopoleEquations.ThickenedFiniteIndexSystems.KernelFrameUnitaryChange
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrthonormalKernelFrame

theorem hasFDerivAt_mul_self_one (r : ℕ) :
    HasFDerivAt (fun S : StandardInnerSpaceEnd r => S * S) ((2 : ℝ) • ContinuousLinearMap.id ℝ (StandardInnerSpaceEnd r)) 1 := by
  refine ((hasFDerivAt_id (𝕜 := ℝ) (1 : StandardInnerSpaceEnd r)).fun_mul' (hasFDerivAt_id (1 : StandardInnerSpaceEnd r))).congr_fderiv ?_
  ext1 S
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply]
  simp only [id, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul, two_smul]
  rw [MulOpposite.op_one, one_smul]

theorem exists_continuousLinearEquiv_eq_two_smul_id (r : ℕ) : ∃ e : StandardInnerSpaceEnd r ≃L[ℝ] StandardInnerSpaceEnd r,
    (e : StandardInnerSpaceEnd r →L[ℝ] StandardInnerSpaceEnd r) = (2 : ℝ) • ContinuousLinearMap.id ℝ (StandardInnerSpaceEnd r) :=
  ⟨ContinuousLinearEquiv.equivOfInverse
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (StandardInnerSpaceEnd r)) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (StandardInnerSpaceEnd r))
      (fun S => by simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul]; norm_num)
      (fun S => by simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul]; norm_num),
    rfl⟩

theorem exists_smooth_sqrt_near_one (r : ℕ) : ∃ U : Set (StandardInnerSpaceEnd r), IsOpen U ∧ (1 : StandardInnerSpaceEnd r) ∈ U ∧
    ∃ k : StandardInnerSpaceEnd r → StandardInnerSpaceEnd r, ∀ y ∈ U, ContDiffAt ℝ ∞ k y ∧ k y * k y = y ∧ IsUnit (k y) ∧
      (star y = y → star (k y) = k y) := by
  set h : StandardInnerSpaceEnd r → StandardInnerSpaceEnd r := fun S => S * S with hh
  have hC : ContDiff ℝ ∞ h := contDiff_id.mul contDiff_id
  have hdiff : ∀ S, HasFDerivAt h (fderiv ℝ h S) S := fun S =>
    ((hC.differentiable (by simp)) S).hasFDerivAt
  have hcont : Continuous (fderiv ℝ h) := hC.continuous_fderiv (by simp)
  set E : Set (StandardInnerSpaceEnd r) := fderiv ℝ h ⁻¹' range ((↑) : (StandardInnerSpaceEnd r ≃L[ℝ] StandardInnerSpaceEnd r) → StandardInnerSpaceEnd r →L[ℝ] StandardInnerSpaceEnd r)
  have hE : IsOpen E := ContinuousLinearEquiv.isOpen.preimage hcont
  have h1E : (1 : StandardInnerSpaceEnd r) ∈ E := by
    obtain ⟨e, he⟩ := exists_continuousLinearEquiv_eq_two_smul_id r
    exact ⟨e, by rw [he]; exact ((hasFDerivAt_mul_self_one r).fderiv).symm⟩
  obtain ⟨e₁, he₁⟩ := h1E
  have hf' : HasFDerivAt h (e₁ : StandardInnerSpaceEnd r →L[ℝ] StandardInnerSpaceEnd r) 1 := by rw [he₁]; exact hdiff 1
  obtain ⟨PH, hcoe, hsrc1, htgt1⟩ : ∃ PH : OpenPartialHomeomorph (StandardInnerSpaceEnd r) (StandardInnerSpaceEnd r),
      (PH : StandardInnerSpaceEnd r → StandardInnerSpaceEnd r) = h ∧ (1 : StandardInnerSpaceEnd r) ∈ PH.source ∧ h 1 ∈ PH.target :=
    ⟨hC.contDiffAt.toOpenPartialHomeomorph h hf' (by simp),
      ContDiffAt.toOpenPartialHomeomorph_coe _ _ _,
      hC.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp),
      hC.contDiffAt.image_mem_toOpenPartialHomeomorph_target hf' (by simp)⟩
  have hPH : ∀ S, PH S = S * S := fun S => congrFun hcoe S
  set Ω : Set (StandardInnerSpaceEnd r) := PH.source ∩ E ∩ {S | IsUnit S}
  have hΩ : IsOpen Ω := (PH.open_source.inter hE).inter Units.isOpen
  have h1V0 : (1 : StandardInnerSpaceEnd r) ∈ Ω :=
    ⟨⟨hsrc1, e₁, he₁⟩, isUnit_one⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ 1 h1V0
  refine ⟨PH.target ∩ PH.symm ⁻¹' Metric.ball 1 δ, PH.isOpen_inter_preimage_symm Metric.isOpen_ball,
    ?_, PH.symm, ?_⟩
  · have ht : (1 : StandardInnerSpaceEnd r) ∈ PH.target := by
      simpa [hh] using htgt1
    refine ⟨ht, ?_⟩
    have : PH.symm 1 = 1 := by
      have := PH.left_inv h1V0.1.1
      rwa [hPH, one_mul] at this
    simp [this, hδ]
  · intro y hy
    have hS := hball hy.2
    obtain ⟨⟨hsrc, e, he⟩, hu⟩ := hS
    refine ⟨?_, ?_, hu, ?_⟩
    · exact PH.contDiffAt_symm hy.1 (f₀' := e) (by rw [hcoe, he]; exact hdiff _)
        (by rw [hcoe]; exact hC.contDiffAt)
    · have := PH.right_inv hy.1
      rwa [hPH] at this
    · intro hsy
      have hst : star (PH.symm y) ∈ Metric.ball (1 : StandardInnerSpaceEnd r) δ := by
        have h0 : dist (PH.symm y) 1 < δ := hy.2
        show dist (star (PH.symm y)) 1 < δ
        have hn : ‖star (PH.symm y - 1)‖ = ‖PH.symm y - 1‖ := norm_star _
        rw [star_sub, star_one] at hn
        rwa [dist_eq_norm, hn, ← dist_eq_norm]
      have hsrc' : star (PH.symm y) ∈ PH.source := (hball hst).1.1
      refine PH.injOn hsrc' hsrc ?_
      rw [hPH, hPH, ← star_mul, (by rw [← hPH]; exact PH.right_inv hy.1 : PH.symm y * PH.symm y = y), hsy]

theorem exists_orthonormal_family_mem {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (K : Submodule ℝ Λ)
    [FiniteDimensional ℝ K] {r : ℕ} (hr : Module.finrank ℝ K = r) (B : Λ →L[ℝ] Λ →L[ℝ] ℝ)
    (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ u, u ≠ 0 → 0 < B u u) :
    ∃ w : Fin r → Λ, (∀ i, w i ∈ K) ∧ ∀ i j, B (w i) (w j) = if i = j then 1 else 0 := by
  subst hr
  let Bf : LinearMap.BilinForm ℝ K := LinearMap.mk₂ ℝ (fun u v : K => B u v)
    (fun a b c => by simp) (fun c a b => by simp) (fun a b c => by simp) (fun c a b => by simp)
  have hBf : ∀ u v : K, Bf u v = B u v := fun u v => rfl
  have hS : LinearMap.IsSymm Bf := ⟨fun u v => by simp [hBf, hsymm]⟩
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := Bf) hS
  have hc : ∀ i, 0 < B (v i) (v i) := fun i =>
    hpos _ (by simpa using v.ne_zero i)
  refine ⟨fun i => (Real.sqrt (B (v i) (v i)))⁻¹ • (v i : Λ), fun i => K.smul_mem _ (v i).2, ?_⟩
  intro i j
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have h1 := Real.mul_self_sqrt (hc i).le
    have h2 := Real.sqrt_pos.mpr (hc i)
    field_simp
    linarith
  · have : Bf (v i) (v j) = 0 := hv hij
    rw [hBf] at this
    simp [this]

theorem bilinear_sum_smulRight_eq_inner {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {r : ℕ} (B : Λ →L[ℝ] Λ →L[ℝ] ℝ)
    (w : Fin r → Λ) (hw : ∀ i j, B (w i) (w j) = if i = j then 1 else 0) (a b : RealCoordinateSpace r) :
    B ((∑ i, (EuclideanSpace.proj i : RealCoordinateSpace r →L[ℝ] ℝ).smulRight (w i)) a)
      ((∑ i, (EuclideanSpace.proj i : RealCoordinateSpace r →L[ℝ] ℝ).smulRight (w i)) b) = ⟪a, b⟫ := by
  simp [ContinuousLinearMap.sum_apply, map_sum, map_smul, hw, PiLp.inner_apply, mul_comm]

end OrthonormalKernelFrame
end MonopoleEquations
