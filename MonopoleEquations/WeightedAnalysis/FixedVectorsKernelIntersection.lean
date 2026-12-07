import MonopoleEquations.WeightedAnalysis.ExponentialProductOperator
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ExponentialProductFixedVectors

theorem mem_ker_inf_ker_inf_ker_iff {A B C : MatterSpace →L[ℝ] MatterSpace} (x : MatterSpace) :
    x ∈ LinearMap.ker (A : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (B : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (C : MatterSpace →ₗ[ℝ] MatterSpace) ↔
      A x = 0 ∧ B x = 0 ∧ C x = 0 := by
  simp [LinearMap.mem_ker, and_assoc]

theorem apply_mem_ker_inf_ker_inf_ker_of_commute {A B C X : MatterSpace →L[ℝ] MatterSpace} (hA : Commute X A) (hB : Commute X B) (hC : Commute X C) (x : MatterSpace)
    (hx : x ∈ LinearMap.ker (A : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (B : MatterSpace →ₗ[ℝ] MatterSpace) ⊓
      LinearMap.ker (C : MatterSpace →ₗ[ℝ] MatterSpace)) :
    X x ∈ LinearMap.ker (A : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (B : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (C : MatterSpace →ₗ[ℝ] MatterSpace) := by
  rw [mem_ker_inf_ker_inf_ker_iff] at hx ⊢
  exact ⟨by rw [← apply_apply_comm_of_commute hA, hx.1, map_zero], by rw [← apply_apply_comm_of_commute hB, hx.2.1, map_zero],
    by rw [← apply_apply_comm_of_commute hC, hx.2.2, map_zero]⟩

theorem eq_zero_of_fixed_secondBlock (a b c d : ℝ) (x : MatterSpace) (hx1 : bifundamentalComplexStructure x = 0) (hx2 : tripletHalfRotation x = 0) (hx3 : secondBlockComplexStructure (secondBlockComplexStructure x) = -x)
    (hΦ : exponentialProductOperator a b c d x = x) (hp : Real.cos (a + Real.pi / 2 + d) ≠ 1)
    (hm : Real.cos (a + Real.pi / 2 - d) ≠ 1) : x = 0 := by
  rw [exponentialProductOperator_apply, exp_smul_apply_of_apply_apply_eq_neg secondBlockComplexStructure_cube hx3] at hΦ
  have hy1 : bifundamentalComplexStructure (cosAddSinMul d secondBlockComplexStructure x) = 0 := by simp only [cosAddSinMul_apply, map_add, map_smul, hx1, bifundamentalComplexStructure_secondBlockComplexStructure, smul_zero, add_zero]
  have hy2 : tripletHalfRotation (cosAddSinMul d secondBlockComplexStructure x) = 0 := by simp only [cosAddSinMul_apply, map_add, map_smul, hx2, tripletHalfRotation_secondBlockComplexStructure, smul_zero, add_zero]
  rw [exp_smul_apply_of_apply_eq_zero bifundamentalComplexStructure_cube hy1, exp_smul_apply_of_apply_eq_zero tripletHalfRotation_cube hy2, exp_smul_apply_of_mul_self_eq_neg_one rightMulJ_mul_self] at hΦ
  have hz : tripletHalfRotation (cosAddSinMul a rightMulJ (cosAddSinMul d secondBlockComplexStructure x)) = 0 := by
    simp only [cosAddSinMul_apply a rightMulJ, map_add, map_smul, hy2, ← apply_apply_comm_of_commute commute_rightMulJ_tripletHalfRotation, map_zero, smul_zero, add_zero]
  rw [one_add_two_smul_mul_self_apply, hz, map_zero, smul_zero, add_zero, rightMulJ_cosAddSinMul] at hΦ
  refine eq_zero_of_cosAddSinMul_two_apply_eq_self rightMulJ secondBlockComplexStructure commute_rightMulJ_secondBlockComplexStructure (LinearMap.ker (bifundamentalComplexStructure : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker ((secondBlockComplexStructure * secondBlockComplexStructure + 1 : MatterSpace →L[ℝ] MatterSpace) : MatterSpace →ₗ[ℝ] MatterSpace))
    (fun z hz => apply_mem_ker_inf_ker_of_commute commute_rightMulJ_bifundamentalComplexStructure (commute_mul_self_add_one commute_rightMulJ_secondBlockComplexStructure) z hz)
    (fun z hz => apply_mem_ker_inf_ker_of_commute commute_bifundamentalComplexStructure_secondBlockComplexStructure.symm (commute_mul_self_add_one (Commute.refl secondBlockComplexStructure)) z hz) (fun z _ => rightMulJ_apply_apply z)
    (fun z hz => apply_apply_eq_neg_of_mem_ker_inf_ker z hz) x ((mem_ker_inf_ker_iff x).2 ⟨hx1, ?_⟩) (a + Real.pi / 2) d hΦ hp hm
  show secondBlockComplexStructure (secondBlockComplexStructure x) + x = 0
  rw [hx3, neg_add_cancel]

theorem eq_zero_of_fixed_bifundamental_tripletKernel (a b c d : ℝ) (x : MatterSpace) (hx1 : secondBlockComplexStructure x = 0) (hx2 : tripletHalfRotation x = 0) (hx3 : bifundamentalComplexStructure (bifundamentalComplexStructure x) = -x)
    (hΦ : exponentialProductOperator a b c d x = x) (hp : Real.cos (a + Real.pi / 2 + c) ≠ 1)
    (hm : Real.cos (a + Real.pi / 2 - c) ≠ 1) : x = 0 := by
  rw [exponentialProductOperator_apply, exp_smul_apply_of_apply_eq_zero secondBlockComplexStructure_cube hx1, exp_smul_apply_of_apply_apply_eq_neg bifundamentalComplexStructure_cube hx3] at hΦ
  have hy2 : tripletHalfRotation (cosAddSinMul c bifundamentalComplexStructure x) = 0 := by
    simp only [cosAddSinMul_apply, map_add, map_smul, hx2, apply_apply_comm_of_commute commute_tripletHalfRotation_bifundamentalComplexStructure, map_zero, smul_zero, add_zero]
  rw [exp_smul_apply_of_apply_eq_zero tripletHalfRotation_cube hy2, exp_smul_apply_of_mul_self_eq_neg_one rightMulJ_mul_self] at hΦ
  have hz : tripletHalfRotation (cosAddSinMul a rightMulJ (cosAddSinMul c bifundamentalComplexStructure x)) = 0 := by
    simp only [cosAddSinMul_apply a rightMulJ, map_add, map_smul, hy2, ← apply_apply_comm_of_commute commute_rightMulJ_tripletHalfRotation, map_zero, smul_zero, add_zero]
  rw [one_add_two_smul_mul_self_apply, hz, map_zero, smul_zero, add_zero, rightMulJ_cosAddSinMul] at hΦ
  refine eq_zero_of_cosAddSinMul_two_apply_eq_self rightMulJ bifundamentalComplexStructure commute_rightMulJ_bifundamentalComplexStructure (LinearMap.ker (secondBlockComplexStructure : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker ((bifundamentalComplexStructure * bifundamentalComplexStructure + 1 : MatterSpace →L[ℝ] MatterSpace) : MatterSpace →ₗ[ℝ] MatterSpace))
    (fun z hz => apply_mem_ker_inf_ker_of_commute commute_rightMulJ_secondBlockComplexStructure (commute_mul_self_add_one commute_rightMulJ_bifundamentalComplexStructure) z hz)
    (fun z hz => apply_mem_ker_inf_ker_of_commute commute_bifundamentalComplexStructure_secondBlockComplexStructure (commute_mul_self_add_one (Commute.refl bifundamentalComplexStructure)) z hz) (fun z _ => rightMulJ_apply_apply z)
    (fun z hz => apply_apply_eq_neg_of_mem_ker_inf_ker z hz) x ((mem_ker_inf_ker_iff x).2 ⟨hx1, ?_⟩) (a + Real.pi / 2) c hΦ hp hm
  show bifundamentalComplexStructure (bifundamentalComplexStructure x) + x = 0
  rw [hx3, neg_add_cancel]

theorem eq_zero_of_fixed_bifundamental_tripletComplex (a b c d : ℝ) (x : MatterSpace) (hx1 : secondBlockComplexStructure x = 0) (hx2 : tripletHalfRotation (tripletHalfRotation x) = -x) (hx3 : bifundamentalComplexStructure (bifundamentalComplexStructure x) = -x)
    (hΦ : exponentialProductOperator a b c d x = x)
    (hR1 : ∀ ε ε' : ℝ, ε = 1 ∨ ε = -1 → ε' = 1 ∨ ε' = -1 →
      Real.cos (a + Real.pi / 2 + Real.pi + ε * b + ε' * c) ≠ 1) : x = 0 := by
  let S := LinearMap.ker (secondBlockComplexStructure : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker ((tripletHalfRotation * tripletHalfRotation + 1 : MatterSpace →L[ℝ] MatterSpace) : MatterSpace →ₗ[ℝ] MatterSpace) ⊓
    LinearMap.ker ((bifundamentalComplexStructure * bifundamentalComplexStructure + 1 : MatterSpace →L[ℝ] MatterSpace) : MatterSpace →ₗ[ℝ] MatterSpace)
  have hRjS : ∀ z ∈ S, rightMulJ z ∈ S := fun z hz => apply_mem_ker_inf_ker_inf_ker_of_commute commute_rightMulJ_secondBlockComplexStructure (commute_mul_self_add_one commute_rightMulJ_tripletHalfRotation) (commute_mul_self_add_one commute_rightMulJ_bifundamentalComplexStructure) z hz
  have hKlS : ∀ z ∈ S, tripletHalfRotation z ∈ S := fun z hz => apply_mem_ker_inf_ker_inf_ker_of_commute commute_tripletHalfRotation_secondBlockComplexStructure (commute_mul_self_add_one (Commute.refl tripletHalfRotation)) (commute_mul_self_add_one commute_tripletHalfRotation_bifundamentalComplexStructure) z hz
  have hCRS : ∀ z ∈ S, bifundamentalComplexStructure z ∈ S := fun z hz =>
    apply_mem_ker_inf_ker_inf_ker_of_commute commute_bifundamentalComplexStructure_secondBlockComplexStructure (commute_mul_self_add_one commute_tripletHalfRotation_bifundamentalComplexStructure.symm) (commute_mul_self_add_one (Commute.refl bifundamentalComplexStructure)) z hz
  have czS : ∀ (θ : ℝ) (C : MatterSpace →L[ℝ] MatterSpace), (∀ z ∈ S, C z ∈ S) → ∀ z ∈ S, cosAddSinMul θ C z ∈ S :=
    fun θ C hC z hz => S.add_mem (S.smul_mem _ hz) (S.smul_mem _ (hC z hz))
  have sqK : ∀ z ∈ S, tripletHalfRotation (tripletHalfRotation z) = -z := fun z hz => eq_neg_of_add_eq_zero_left ((mem_ker_inf_ker_inf_ker_iff z).1 hz).2.1
  have sqC : ∀ z ∈ S, bifundamentalComplexStructure (bifundamentalComplexStructure z) = -z := fun z hz => eq_neg_of_add_eq_zero_left ((mem_ker_inf_ker_inf_ker_iff z).1 hz).2.2
  have hxS : x ∈ S := (mem_ker_inf_ker_inf_ker_iff x).2 ⟨hx1, show tripletHalfRotation (tripletHalfRotation x) + x = 0 by rw [hx2, neg_add_cancel],
    show bifundamentalComplexStructure (bifundamentalComplexStructure x) + x = 0 by rw [hx3, neg_add_cancel]⟩
  have hy1 := czS c bifundamentalComplexStructure hCRS x hxS
  have hy2 := czS b tripletHalfRotation hKlS _ hy1
  have hz := czS a rightMulJ hRjS _ hy2
  rw [exponentialProductOperator_apply, exp_smul_apply_of_apply_eq_zero secondBlockComplexStructure_cube hx1, exp_smul_apply_of_apply_apply_eq_neg bifundamentalComplexStructure_cube hx3, exp_smul_apply_of_apply_apply_eq_neg tripletHalfRotation_cube (sqK _ hy1),
    exp_smul_apply_of_mul_self_eq_neg_one rightMulJ_mul_self, one_add_two_smul_mul_self_apply, sqK _ hz] at hΦ
  have e : cosAddSinMul a rightMulJ (cosAddSinMul b tripletHalfRotation (cosAddSinMul c bifundamentalComplexStructure x)) + (2 : ℝ) • -cosAddSinMul a rightMulJ (cosAddSinMul b tripletHalfRotation (cosAddSinMul c bifundamentalComplexStructure x)) =
      -cosAddSinMul a rightMulJ (cosAddSinMul b tripletHalfRotation (cosAddSinMul c bifundamentalComplexStructure x)) := by module
  rw [e, map_neg, rightMulJ_cosAddSinMul, neg_cosAddSinMul_apply] at hΦ
  exact eq_zero_of_cosAddSinMul_three_apply_eq_self rightMulJ tripletHalfRotation bifundamentalComplexStructure commute_rightMulJ_tripletHalfRotation commute_rightMulJ_bifundamentalComplexStructure commute_tripletHalfRotation_bifundamentalComplexStructure S hRjS hKlS hCRS (fun z _ => rightMulJ_apply_apply z) sqK sqC x hxS _ b c hΦ
    (by simpa using hR1 1 1 (Or.inl rfl) (Or.inl rfl))
    (by simpa [sub_eq_add_neg] using hR1 1 (-1) (Or.inl rfl) (Or.inr rfl))
    (by simpa [sub_eq_add_neg] using hR1 (-1) 1 (Or.inr rfl) (Or.inl rfl))
    (by simpa [sub_eq_add_neg] using hR1 (-1) (-1) (Or.inr rfl) (Or.inr rfl))

theorem eq_zero_of_fixed_rightMulJ_exp (a b c d : ℝ) (w : MatterSpace)
    (h : rightMulJ ((1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation)) (NormedSpace.exp (a • rightMulJ + b • tripletHalfRotation + c • bifundamentalComplexStructure + d • secondBlockComplexStructure) w)) = w)
    (hX : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Real.cos (a + Real.pi / 2 + ε * d) ≠ 1)
    (hR0 : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Real.cos (a + Real.pi / 2 + ε * c) ≠ 1)
    (hR1 : ∀ ε ε' : ℝ, ε = 1 ∨ ε = -1 → ε' = 1 ∨ ε' = -1 →
      Real.cos (a + Real.pi / 2 + Real.pi + ε * b + ε' * c) ≠ 1) : w = 0 := by
  have hΦw : exponentialProductOperator a b c d w = w := by rw [exponentialProductOperator, ← exp_smul_add_eq_mul_exp]; exact h
  have fix : ∀ X : MatterSpace →L[ℝ] MatterSpace, Commute rightMulJ X → Commute tripletHalfRotation X → Commute bifundamentalComplexStructure X → Commute secondBlockComplexStructure X →
      ∀ v, exponentialProductOperator a b c d v = v → exponentialProductOperator a b c d (X (X v)) = X (X v) := by
    intro X h1 h2 h3 h4 v hv
    rw [apply_apply_comm_of_commute (exponentialProductOperator_commute a b c d h1 h2 h3 h4), apply_apply_comm_of_commute (exponentialProductOperator_commute a b c d h1 h2 h3 h4), hv]
  have fKl := fix tripletHalfRotation commute_rightMulJ_tripletHalfRotation (Commute.refl _) commute_tripletHalfRotation_bifundamentalComplexStructure.symm commute_tripletHalfRotation_secondBlockComplexStructure.symm
  have fCR := fix bifundamentalComplexStructure commute_rightMulJ_bifundamentalComplexStructure commute_tripletHalfRotation_bifundamentalComplexStructure (Commute.refl _) commute_bifundamentalComplexStructure_secondBlockComplexStructure.symm
  have fCX := fix secondBlockComplexStructure commute_rightMulJ_secondBlockComplexStructure commute_tripletHalfRotation_secondBlockComplexStructure commute_bifundamentalComplexStructure_secondBlockComplexStructure (Commute.refl _)
  have pX : secondBlockComplexStructure (secondBlockComplexStructure w) = 0 := by
    refine eq_zero_of_fixed_secondBlock a b c d _ (bifundamentalComplexStructure_secondBlockComplexStructure _) (tripletHalfRotation_secondBlockComplexStructure _) (by rw [secondBlockComplexStructure_apply_apply_apply]) (fCX w hΦw)
      (by simpa using hX 1 (Or.inl rfl)) (by simpa [sub_eq_add_neg] using hX (-1) (Or.inr rfl))
  have hRw : exponentialProductOperator a b c d (bifundamentalComplexStructure (bifundamentalComplexStructure w)) = bifundamentalComplexStructure (bifundamentalComplexStructure w) := fCR w hΦw
  have pR1 : tripletHalfRotation (tripletHalfRotation (bifundamentalComplexStructure (bifundamentalComplexStructure w))) = 0 := by
    refine eq_zero_of_fixed_bifundamental_tripletComplex a b c d _ (secondBlockComplexStructure_tripletHalfRotation _) (by rw [tripletHalfRotation_apply_apply_apply]) ?_ (fKl _ hRw) hR1
    simp only [← apply_apply_comm_of_commute commute_tripletHalfRotation_bifundamentalComplexStructure, bifundamentalComplexStructure_apply_apply_apply, map_neg]
  have pR0 : bifundamentalComplexStructure (bifundamentalComplexStructure w) + tripletHalfRotation (tripletHalfRotation (bifundamentalComplexStructure (bifundamentalComplexStructure w))) = 0 := by
    refine eq_zero_of_fixed_bifundamental_tripletKernel a b c d _ ?_ ?_ ?_ ?_ (by simpa using hR0 1 (Or.inl rfl))
      (by simpa [sub_eq_add_neg] using hR0 (-1) (Or.inr rfl))
    · rw [map_add, secondBlockComplexStructure_bifundamentalComplexStructure, secondBlockComplexStructure_tripletHalfRotation, add_zero]
    · rw [map_add, tripletHalfRotation_apply_apply_apply, add_neg_cancel]
    · simp only [map_add, ← apply_apply_comm_of_commute commute_tripletHalfRotation_bifundamentalComplexStructure, bifundamentalComplexStructure_apply_apply_apply, map_neg, neg_add]
    · rw [map_add, hRw, fKl _ hRw]
  rw [pR1, add_zero] at pR0
  have := complexStructure_sq_add_sq_apply w
  rw [pR0, pX, add_zero] at this
  exact neg_eq_zero.mp this.symm

end ExponentialProductFixedVectors
end MonopoleEquations
