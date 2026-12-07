import MonopoleEquations.WeightedAnalysis.FiniteIndexProductMaps
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace NormScaleBlockDiagonal
open InnerProductScale

variable {S S₁ S₂ R R₁ R₂ : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S₂] [Module ℝ S₂] [AddCommGroup R] [Module ℝ R] [AddCommGroup R₁] [Module ℝ R₁]
  [AddCommGroup R₂] [Module ℝ R₂]
variable {σ : InnerProductScale S} {σ₁ : InnerProductScale S₁} {σ₂ : InnerProductScale S₂} {τ : InnerProductScale R} {τ₁ : InnerProductScale R₁} {τ₂ : InnerProductScale R₂}
  {p₁ : S →ₗ[ℝ] S₁} {p₂ : S →ₗ[ℝ] S₂} {i₁ : S₁ →ₗ[ℝ] S} {i₂ : S₂ →ₗ[ℝ] S}
  {q₁ : R →ₗ[ℝ] R₁} {q₂ : R →ₗ[ℝ] R₂} {j₁ : R₁ →ₗ[ℝ] R} {j₂ : R₂ →ₗ[ℝ] R}
  {A : S₁ →ₗ[ℝ] R₁} {B : S₂ →ₗ[ℝ] R₂} {d : ℕ}

theorem fst_comp_blockDiagonal (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂) :
    q₁ ∘ₗ (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) = A ∘ₗ p₁ :=
  LinearMap.ext fun u => by simp [ht.proj_left_incl_left, ht.proj_left_incl_right]

theorem snd_comp_blockDiagonal (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂) :
    q₂ ∘ₗ (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) = B ∘ₗ p₂ :=
  LinearMap.ext fun u => by simp [ht.proj_right_incl_left, ht.proj_right_incl_right]

theorem blockDiagonal_comp_inl (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) :
    (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) ∘ₗ i₁ = j₁ ∘ₗ A :=
  LinearMap.ext fun u => by simp [hs.proj_left_incl_left, hs.proj_right_incl_left]

theorem fst_comp_blockDiagonal_comp_inl (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂) :
    q₁ ∘ₗ ((j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) ∘ₗ i₁) = A :=
  LinearMap.ext fun u => by simp [hs.proj_left_incl_left, hs.proj_right_incl_left, ht.proj_left_incl_left]

theorem fst_comp_inl_eq_id (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) : p₁ ∘ₗ i₁ = LinearMap.id :=
  LinearMap.ext fun u => hs.proj_left_incl_left u

variable [Fact ContinuousExtensionProperties]

theorem isBoundedLinear_blockDiagonal (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂)
    (hA : ∀ k, σ₁.IsBoundedLinear τ₁ (k + d) k A) (hB : ∀ k, σ₂.IsBoundedLinear τ₂ (k + d) k B) (k : ℕ) :
    σ.IsBoundedLinear τ (k + d) k (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) :=
  (NormScaleExtension.continuousExtension_add σ τ (isBoundedLinear_comp (isBoundedLinear_comp (hs.isOrderZeroWithAdjoint_left.adjoint_bounded (k + d)) (hA k)) (ht.isOrderZeroWithAdjoint_left.bounded k))
    (isBoundedLinear_comp (isBoundedLinear_comp (hs.isOrderZeroWithAdjoint_right.adjoint_bounded (k + d)) (hB k)) (ht.isOrderZeroWithAdjoint_right.bounded k))).1

theorem isBoundedLinear_left_of_blockDiagonal (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂)
    (hM : ∀ k, σ.IsBoundedLinear τ (k + d) k (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂)) (k : ℕ) :
    σ₁.IsBoundedLinear τ₁ (k + d) k A := by
  have := isBoundedLinear_comp (isBoundedLinear_comp (hs.isOrderZeroWithAdjoint_left.bounded (k + d)) (hM k)) (ht.isOrderZeroWithAdjoint_left.adjoint_bounded k)
  rwa [fst_comp_blockDiagonal_comp_inl hs ht] at this

variable [Fact SplittingExtendsToCompletedLevel]

theorem exists_equiv_continuousExtension_blockDiagonal_eq_prodMap (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂)
    (hA : ∀ k, σ₁.IsBoundedLinear τ₁ (k + d) k A) (hB : ∀ k, σ₂.IsBoundedLinear τ₂ (k + d) k B) (k : ℕ) :
    ∃ (eσ : σ.CompletedLevel (k + d) ≃L[ℝ] (σ₁.CompletedLevel (k + d) × σ₂.CompletedLevel (k + d))) (eτ : τ.CompletedLevel k ≃L[ℝ] (τ₁.CompletedLevel k × τ₂.CompletedLevel k)),
      (eτ : τ.CompletedLevel k →L[ℝ] τ₁.CompletedLevel k × τ₂.CompletedLevel k) ∘L σ.continuousExtension τ (k + d) k (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) =
        (σ₁.continuousExtension τ₁ (k + d) k A).prodMap (σ₂.continuousExtension τ₂ (k + d) k B) ∘L
          (eσ : σ.CompletedLevel (k + d) →L[ℝ] σ₁.CompletedLevel (k + d) × σ₂.CompletedLevel (k + d)) ∧
      (∀ x, eσ x = (σ.continuousExtension σ₁ (k + d) (k + d) p₁ x, σ.continuousExtension σ₂ (k + d) (k + d) p₂ x)) ∧
      ∀ y z, eσ.symm (y, z) = σ₁.continuousExtension σ (k + d) (k + d) i₁ y + σ₂.continuousExtension σ (k + d) (k + d) i₂ z := by
  obtain ⟨eσ, he1, he2⟩ := (Fact.out : SplittingExtendsToCompletedLevel) S σ S₁ σ₁ S₂ σ₂ (k + d) p₁ p₂ i₁ i₂
    (hs.isOrderZeroWithAdjoint_left.adjoint_bounded _) (hs.isOrderZeroWithAdjoint_right.adjoint_bounded _) (hs.isOrderZeroWithAdjoint_left.bounded _) (hs.isOrderZeroWithAdjoint_right.bounded _) hs.incl_proj_add_incl_proj hs.proj_left_incl_left hs.proj_right_incl_right hs.proj_left_incl_right hs.proj_right_incl_left
  obtain ⟨eτ, hf1, -⟩ := (Fact.out : SplittingExtendsToCompletedLevel) R τ R₁ τ₁ R₂ τ₂ k q₁ q₂ j₁ j₂
    (ht.isOrderZeroWithAdjoint_left.adjoint_bounded _) (ht.isOrderZeroWithAdjoint_right.adjoint_bounded _) (ht.isOrderZeroWithAdjoint_left.bounded _) (ht.isOrderZeroWithAdjoint_right.bounded _) ht.incl_proj_add_incl_proj ht.proj_left_incl_left ht.proj_right_incl_right ht.proj_left_incl_right ht.proj_right_incl_left
  refine ⟨eσ, eτ, ContinuousLinearMap.ext fun x => ?_, he1, he2⟩
  have hb := isBoundedLinear_blockDiagonal hs ht hA hB k
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he1, hf1,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply]
  exact Prod.ext (continuousExtension_comp_eq_of_comp_eq hb (ht.isOrderZeroWithAdjoint_left.adjoint_bounded k) (hs.isOrderZeroWithAdjoint_left.adjoint_bounded (k + d)) (hA k) (fst_comp_blockDiagonal ht) x)
    (continuousExtension_comp_eq_of_comp_eq hb (ht.isOrderZeroWithAdjoint_right.adjoint_bounded k) (hs.isOrderZeroWithAdjoint_right.adjoint_bounded (k + d)) (hB k) (snd_comp_blockDiagonal ht) x)

variable [Fact InclusionProperties] [Fact IndexCalculus]

theorem hasEllipticRegularity_blockDiagonal_and_algebraicIndex_eq_add (hσ : σ.IsAdmissible) (hτ : τ.IsAdmissible) (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂)
    (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂) (hA : HasEllipticRegularity σ₁ τ₁ d A) (hB : HasEllipticRegularity σ₂ τ₂ d B) :
    HasEllipticRegularity σ τ d (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) ∧
      algebraicIndex (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) = algebraicIndex A + algebraicIndex B := by
  have hb := isBoundedLinear_blockDiagonal hs ht hA.isBoundedLinear hB.isBoundedLinear
  have hr : ∀ k (x : σ.CompletedLevel (k + d)) (y : τ.CompletedLevel (k + 1)),
      σ.continuousExtension τ (k + d) k (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) x = τ.inclusion (k + 1) k y →
      ∃ z : σ.CompletedLevel (k + 1 + d), σ.inclusion (k + 1 + d) (k + d) z = x := by
    intro k x y h
    obtain ⟨eσ, eτ, -, he1, he2⟩ := exists_equiv_continuousExtension_blockDiagonal_eq_prodMap hs ht hA.isBoundedLinear hB.isBoundedLinear k
    have h1 : σ₁.continuousExtension τ₁ (k + d) k A (σ.continuousExtension σ₁ (k + d) (k + d) p₁ x) =
        τ₁.inclusion (k + 1) k (τ.continuousExtension τ₁ (k + 1) (k + 1) q₁ y) := by
      rw [← continuousExtension_comp_eq_of_comp_eq (hb k) (ht.isOrderZeroWithAdjoint_left.adjoint_bounded k) (hs.isOrderZeroWithAdjoint_left.adjoint_bounded (k + d)) (hA.isBoundedLinear k) (fst_comp_blockDiagonal ht) x, h,
        inclusion_continuousExtension (ht.isOrderZeroWithAdjoint_left.adjoint_bounded (k + 1)) (ht.isOrderZeroWithAdjoint_left.adjoint_bounded k) (Nat.le_succ k) y]
    have h2 : σ₂.continuousExtension τ₂ (k + d) k B (σ.continuousExtension σ₂ (k + d) (k + d) p₂ x) =
        τ₂.inclusion (k + 1) k (τ.continuousExtension τ₂ (k + 1) (k + 1) q₂ y) := by
      rw [← continuousExtension_comp_eq_of_comp_eq (hb k) (ht.isOrderZeroWithAdjoint_right.adjoint_bounded k) (hs.isOrderZeroWithAdjoint_right.adjoint_bounded (k + d)) (hB.isBoundedLinear k) (snd_comp_blockDiagonal ht) x, h,
        inclusion_continuousExtension (ht.isOrderZeroWithAdjoint_right.adjoint_bounded (k + 1)) (ht.isOrderZeroWithAdjoint_right.adjoint_bounded k) (Nat.le_succ k) y]
    obtain ⟨z₁, hz₁⟩ := hA.exists_inclusion_eq_of_extension_eq_inclusion k _ _ h1
    obtain ⟨z₂, hz₂⟩ := hB.exists_inclusion_eq_of_extension_eq_inclusion k _ _ h2
    refine ⟨σ₁.continuousExtension σ (k + 1 + d) (k + 1 + d) i₁ z₁ + σ₂.continuousExtension σ (k + 1 + d) (k + 1 + d) i₂ z₂, ?_⟩
    rw [map_add, inclusion_continuousExtension (hs.isOrderZeroWithAdjoint_left.bounded _) (hs.isOrderZeroWithAdjoint_left.bounded _) (by omega) z₁,
      inclusion_continuousExtension (hs.isOrderZeroWithAdjoint_right.bounded _) (hs.isOrderZeroWithAdjoint_right.bounded _) (by omega) z₂, hz₁, hz₂, ← he2, ← he1,
      ContinuousLinearEquiv.symm_apply_apply]
  have hf : ∀ k, IsFiniteIndex (σ.continuousExtension τ (k + d) k (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂)) ∧
      index (σ.continuousExtension τ (k + d) k (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂)) = algebraicIndex A + algebraicIndex B := by
    intro k
    obtain ⟨eσ, eτ, hc, -, -⟩ := exists_equiv_continuousExtension_blockDiagonal_eq_prodMap hs ht hA.isBoundedLinear hB.isBoundedLinear k
    obtain ⟨fA, iA⟩ := hA.isFiniteIndex_and_index_eq k
    obtain ⟨fB, iB⟩ := hB.isFiniteIndex_and_index_eq k
    obtain ⟨fP, iP⟩ := ((Fact.out : IndexCalculus) _ _ (σ₁.continuousExtension τ₁ (k + d) k A)).2.2.2.2.2 _ _
      (σ₂.continuousExtension τ₂ (k + d) k B) fA fB
    have c := isFiniteIndex_iff_of_comp_eq_comp _ _ eσ eτ hc
    exact ⟨c.1.2 fP, by rw [c.2 fP, iP, iA, iB]⟩
  have hi : algebraicIndex (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) = algebraicIndex A + algebraicIndex B := by
    rw [← (hf 0).2]
    exact (NormScaleExtension.index_continuousExtension_eq_algebraicIndex σ τ d _ hσ hτ hb hr 0 (hf 0).1.isClosed_range (hf 0).1.finiteDimensional_cokernel).symm
  exact ⟨⟨hb, fun k => ⟨(hf k).1, by rw [(hf k).2, hi]⟩, hr⟩, hi⟩

theorem hasEllipticRegularity_left_of_blockDiagonal (hσ₁ : σ₁.IsAdmissible) (hτ₁ : τ₁.IsAdmissible) (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂)
    (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂) (hM : HasEllipticRegularity σ τ d (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂)) :
    HasEllipticRegularity σ₁ τ₁ d A := by
  have hbA := isBoundedLinear_left_of_blockDiagonal hs ht hM.isBoundedLinear
  have hbB : ∀ k, σ₂.IsBoundedLinear τ₂ (k + d) k B :=
    isBoundedLinear_left_of_blockDiagonal (A := B) (B := A) (orthogonalSplitting_swap hs) (orthogonalSplitting_swap ht)
      (fun k => by rw [add_comm (j₂ ∘ₗ B ∘ₗ p₂)]; exact hM.isBoundedLinear k)
  have hr : ∀ k (x : σ₁.CompletedLevel (k + d)) (y : τ₁.CompletedLevel (k + 1)),
      σ₁.continuousExtension τ₁ (k + d) k A x = τ₁.inclusion (k + 1) k y →
      ∃ z : σ₁.CompletedLevel (k + 1 + d), σ₁.inclusion (k + 1 + d) (k + d) z = x := by
    intro k x y h
    have h1 : σ.continuousExtension τ (k + d) k (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) (σ₁.continuousExtension σ (k + d) (k + d) i₁ x) =
        τ.inclusion (k + 1) k (τ₁.continuousExtension τ (k + 1) (k + 1) j₁ y) := by
      rw [continuousExtension_comp_eq_of_comp_eq (hs.isOrderZeroWithAdjoint_left.bounded (k + d)) (hM.isBoundedLinear k) (hbA k) (ht.isOrderZeroWithAdjoint_left.bounded k) (blockDiagonal_comp_inl hs) x, h,
        inclusion_continuousExtension (ht.isOrderZeroWithAdjoint_left.bounded (k + 1)) (ht.isOrderZeroWithAdjoint_left.bounded k) (Nat.le_succ k) y]
    obtain ⟨z, hz⟩ := hM.exists_inclusion_eq_of_extension_eq_inclusion k _ _ h1
    refine ⟨σ.continuousExtension σ₁ (k + 1 + d) (k + 1 + d) p₁ z, ?_⟩
    rw [inclusion_continuousExtension (hs.isOrderZeroWithAdjoint_left.adjoint_bounded _) (hs.isOrderZeroWithAdjoint_left.adjoint_bounded _) (by omega) z, hz, ← ContinuousLinearMap.comp_apply,
      ← (NormScaleExtension.continuousExtension_comp σ₁ σ σ₁ (hs.isOrderZeroWithAdjoint_left.bounded _) (hs.isOrderZeroWithAdjoint_left.adjoint_bounded _)).2, fst_comp_inl_eq_id hs, continuousExtension_id_apply]
  refine ⟨hbA, fun k => ?_, hr⟩
  obtain ⟨eσ, eτ, hc, -, -⟩ := exists_equiv_continuousExtension_blockDiagonal_eq_prodMap hs ht hbA hbB k
  have c := isFiniteIndex_iff_of_comp_eq_comp _ _ eσ eτ hc
  have fA := isFiniteIndex_of_prodMap _ _ (c.1.1 (hM.isFiniteIndex_and_index_eq k).1)
  exact ⟨fA, NormScaleExtension.index_continuousExtension_eq_algebraicIndex σ₁ τ₁ d A hσ₁ hτ₁ hbA hr k fA.isClosed_range fA.finiteDimensional_cokernel⟩

end NormScaleBlockDiagonal
end MonopoleEquations
