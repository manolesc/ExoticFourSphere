import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaleProductEstimates
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_sub_le (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    σ.levelNorm k (u - v) ≤ σ.levelNorm k u + σ.levelNorm k v := by
  have h := fun w => (hS S σ S σ k k).1 w
  rw [← h, ← h, ← h, map_sub]; exact norm_sub_le _ _

theorem isBoundedLinear_id_of_le (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by simpa using (hS S σ S σ j k).2.2.2.2.1 u h⟩

theorem isBoundedLinear_comp_and_continuousExtension_comp (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ}
    (P : S →ₗ[ℝ] S') (R : S' →ₗ[ℝ] S'') (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.IsBoundedLinear σ'' j l (R ∘ₗ P) ∧ σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P :=
  ((hS S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR

theorem inclusion_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := ((hS S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem inclusion_continuousExtension_comm (hS : ContinuousExtensionProperties) (σ₁ : InnerProductScale S) (σ : InnerProductScale S') (i : S →ₗ[ℝ] S') (j : ℕ)
    (hi : ∀ m, σ₁.IsBoundedLinear σ m m i) (w : σ₁.CompletedLevel (j + 1)) :
    σ.inclusion (j + 1) j (σ₁.continuousExtension σ (j + 1) (j + 1) i w) = σ₁.continuousExtension σ j j i (σ₁.inclusion (j + 1) j w) := by
  have h1 := (isBoundedLinear_comp_and_continuousExtension_comp hS σ₁ σ σ i LinearMap.id (hi (j + 1)) (isBoundedLinear_id_of_le hS σ (Nat.le_succ j))).2
  have h2 := (isBoundedLinear_comp_and_continuousExtension_comp hS σ₁ σ₁ σ LinearMap.id i (isBoundedLinear_id_of_le hS σ₁ (Nat.le_succ j)) (hi j)).2
  rw [LinearMap.id_comp] at h1
  rw [LinearMap.comp_id] at h2
  exact congrArg (fun L => L w) (h1.symm.trans h2)

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem exists_toCompletedLevel_eq (hS : ContinuousExtensionProperties) (k : ℕ) (x : (InnerProductScale.ofInnerProductSpace Z).CompletedLevel k) : ∃ a, (InnerProductScale.ofInnerProductSpace Z).toCompletedLevel k a = x := by
  have hd : DenseRange ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel k) := (hS Z (InnerProductScale.ofInnerProductSpace Z) Z (InnerProductScale.ofInnerProductSpace Z) k k).2.2.1
  have hc : IsClosed (LinearMap.range ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel k) : Set ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel k)) :=
    Submodule.closed_of_finiteDimensional _
  have hx := hd x
  rw [← LinearMap.coe_range, hc.closure_eq] at hx
  exact LinearMap.mem_range.1 hx

theorem exists_prod_levelNorm_succ_le (hS : ContinuousExtensionProperties) (hP : ProdScaleLaws) (hF : InnerProductSpaceScaleLaws) (s : InnerProductScale S) (T : InnerProductScale S')
    (nab : (Z × S) →ₗ[ℝ] S') (k : ℕ) (C : ℝ)
    (hC : ∀ u, s.levelNorm (k + 1) u ≤ C * (T.levelNorm k ((nab ∘ₗ LinearMap.inr ℝ Z S) u) + s.levelNorm k u)) :
    ∃ K, ∀ g, ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd s).levelNorm (k + 1) g ≤
      K * (T.levelNorm k (nab g) + ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd s).levelNorm k g) := by
  obtain ⟨CN, hCN⟩ := ((hF Z).2.2 S' T).1 (nab ∘ₗ LinearMap.inl ℝ Z S) k k
  have hfn := (hF Z).2.1
  have hp := (hP Z (InnerProductScale.ofInnerProductSpace Z) S s).2.1
  refine ⟨1 + max C 0 * (max CN 0 + 1), fun g => ?_⟩
  obtain ⟨a, u⟩ := g
  have h1 := (hp (k + 1) (a, u)).2.2
  have h2 := (hp k (a, u)).1
  have h3 := (hp k (a, u)).2.1
  have h4 : (nab ∘ₗ LinearMap.inr ℝ Z S) u = nab (a, u) - (nab ∘ₗ LinearMap.inl ℝ Z S) a := by
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.inl_apply, ← map_sub]
    congr 1; ext <;> simp
  have h5 := levelNorm_sub_le hS T k (nab (a, u)) ((nab ∘ₗ LinearMap.inl ℝ Z S) a)
  rw [← h4] at h5
  have h6 := hCN a
  have hfa : (InnerProductScale.ofInnerProductSpace Z).levelNorm (k + 1) a = (InnerProductScale.ofInnerProductSpace Z).levelNorm k a := by rw [hfn, hfn]
  simp only at h1 h2 h3
  rw [hfa] at h1
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hCN0 : 0 ≤ max CN 0 := le_max_right _ _
  have hfa0 := levelNorm_nonneg (InnerProductScale.ofInnerProductSpace Z) k a
  have hX0 := levelNorm_nonneg T k (nab (a, u))
  have hP0 := levelNorm_nonneg T k ((nab ∘ₗ LinearMap.inr ℝ Z S) u)
  have hs0 := levelNorm_nonneg s k u
  set n := ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd s).levelNorm k (a, u)
  set X := T.levelNorm k (nab (a, u))
  have h7 : CN * (InnerProductScale.ofInnerProductSpace Z).levelNorm k a ≤ max CN 0 * n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hfa0).trans (mul_le_mul_of_nonneg_left h2 hCN0)
  have hA : T.levelNorm k ((nab ∘ₗ LinearMap.inr ℝ Z S) u) + s.levelNorm k u ≤ X + max CN 0 * n + n := by linarith
  have hB : s.levelNorm (k + 1) u ≤ max C 0 * (X + max CN 0 * n + n) :=
    (hC u).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hA hC0))
  have h8 := mul_nonneg (mul_nonneg hC0 hCN0) hX0
  nlinarith

theorem regularity_prod_of_regularity_snd (hS : ContinuousExtensionProperties) (hF : InnerProductSpaceScaleLaws) (hE : SplittingExtendsToCompletedLevel) (s : InnerProductScale S) (T : InnerProductScale S')
    (σ : InnerProductScale (Z × S))
    (hsp : InnerProductScale.OrthogonalSplitting σ (InnerProductScale.ofInnerProductSpace Z) s (LinearMap.fst ℝ Z S) (LinearMap.snd ℝ Z S)
      (LinearMap.inl ℝ Z S) (LinearMap.inr ℝ Z S))
    (nab : (Z × S) →ₗ[ℝ] S') (k : ℕ) (hB : σ.IsBoundedLinear T (k + 1) k nab)
    (hreg : ∀ (x : s.CompletedLevel (k + 1)) (y : T.CompletedLevel (k + 1)),
      s.continuousExtension T (k + 1) k (nab ∘ₗ LinearMap.inr ℝ Z S) x = T.inclusion (k + 1) k y →
      ∃ z : s.CompletedLevel (k + 2), s.inclusion (k + 2) (k + 1) z = x)
    (x : σ.CompletedLevel (k + 1)) (y : T.CompletedLevel (k + 1)) (hxy : σ.continuousExtension T (k + 1) k nab x = T.inclusion (k + 1) k y) :
    ∃ z : σ.CompletedLevel (k + 2), σ.inclusion (k + 2) (k + 1) z = x := by
  obtain ⟨e, he, hes⟩ := hE (Z × S) σ Z (InnerProductScale.ofInnerProductSpace Z) S s (k + 1) (LinearMap.fst ℝ Z S)
    (LinearMap.snd ℝ Z S) (LinearMap.inl ℝ Z S) (LinearMap.inr ℝ Z S) (hsp.isOrderZeroWithAdjoint_left.adjoint_bounded _) (hsp.isOrderZeroWithAdjoint_right.adjoint_bounded _)
    (hsp.isOrderZeroWithAdjoint_left.bounded _) (hsp.isOrderZeroWithAdjoint_right.bounded _) hsp.incl_proj_add_incl_proj hsp.proj_left_incl_left hsp.proj_right_incl_right hsp.proj_left_incl_right hsp.proj_right_incl_left
  obtain ⟨x₁, x₂, rfl⟩ : ∃ x₁ x₂, x = (InnerProductScale.ofInnerProductSpace Z).continuousExtension σ (k + 1) (k + 1) (LinearMap.inl ℝ Z S) x₁ +
      s.continuousExtension σ (k + 1) (k + 1) (LinearMap.inr ℝ Z S) x₂ := by
    refine ⟨σ.continuousExtension (InnerProductScale.ofInnerProductSpace Z) (k + 1) (k + 1) (LinearMap.fst ℝ Z S) x,
      σ.continuousExtension s (k + 1) (k + 1) (LinearMap.snd ℝ Z S) x, ?_⟩
    have := e.symm_apply_apply x
    rw [he, hes] at this
    exact this.symm
  have hNb := ((hF Z).2.2 S' T).1 (nab ∘ₗ LinearMap.inl ℝ Z S) (k + 1) (k + 1)
  have hN := (isBoundedLinear_comp_and_continuousExtension_comp hS (InnerProductScale.ofInnerProductSpace Z) σ T (LinearMap.inl ℝ Z S) nab (hsp.isOrderZeroWithAdjoint_left.bounded _) hB).2
  have hPc := (isBoundedLinear_comp_and_continuousExtension_comp hS s σ T (LinearMap.inr ℝ Z S) nab (hsp.isOrderZeroWithAdjoint_right.bounded _) hB).2
  have hN' := (isBoundedLinear_comp_and_continuousExtension_comp hS (InnerProductScale.ofInnerProductSpace Z) T T (nab ∘ₗ LinearMap.inl ℝ Z S) LinearMap.id hNb
    (isBoundedLinear_id_of_le hS T (Nat.le_succ k))).2
  rw [LinearMap.id_comp] at hN'
  have e1 : T.inclusion (k + 1) k ((InnerProductScale.ofInnerProductSpace Z).continuousExtension T (k + 1) (k + 1) (nab ∘ₗ LinearMap.inl ℝ Z S) x₁) =
      σ.continuousExtension T (k + 1) k nab ((InnerProductScale.ofInnerProductSpace Z).continuousExtension σ (k + 1) (k + 1) (LinearMap.inl ℝ Z S) x₁) := by
    have := congrArg (fun L => L x₁) (hN'.symm.trans hN)
    exact this
  have h2 : s.continuousExtension T (k + 1) k (nab ∘ₗ LinearMap.inr ℝ Z S) x₂ = T.inclusion (k + 1) k
      (y - (InnerProductScale.ofInnerProductSpace Z).continuousExtension T (k + 1) (k + 1) (nab ∘ₗ LinearMap.inl ℝ Z S) x₁) := by
    rw [map_sub, e1, ← hxy, map_add, hPc, ContinuousLinearMap.comp_apply]
    abel
  obtain ⟨z₂, hz₂⟩ := hreg x₂ _ h2
  obtain ⟨a, rfl⟩ := exists_toCompletedLevel_eq hS (k + 1) x₁
  refine ⟨(InnerProductScale.ofInnerProductSpace Z).continuousExtension σ (k + 2) (k + 2) (LinearMap.inl ℝ Z S) ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel (k + 2) a) +
    s.continuousExtension σ (k + 2) (k + 2) (LinearMap.inr ℝ Z S) z₂, ?_⟩
  rw [map_add]
  have c1 := inclusion_continuousExtension_comm hS (InnerProductScale.ofInnerProductSpace Z) σ (LinearMap.inl ℝ Z S) (k + 1) hsp.isOrderZeroWithAdjoint_left.bounded
    ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel (k + 2) a)
  have c2 := inclusion_continuousExtension_comm hS s σ (LinearMap.inr ℝ Z S) (k + 1) hsp.isOrderZeroWithAdjoint_right.bounded z₂
  rw [inclusion_toCompletedLevel hS (InnerProductScale.ofInnerProductSpace Z) (Nat.le_succ (k + 1))] at c1
  rw [hz₂] at c2
  exact congrArg₂ (· + ·) c1 c2

theorem exists_levelNorm_succ_le_of_eq_prod (hS : ContinuousExtensionProperties) (hP : ProdScaleLaws) (hF : InnerProductSpaceScaleLaws) (s : InnerProductScale S) (T : InnerProductScale S')
    (σ : InnerProductScale (Z × S)) (hσ : σ = (InnerProductScale.ofInnerProductSpace Z).orthogonalProd s)
    (nab : (Z × S) →ₗ[ℝ] S') (k : ℕ) (C : ℝ)
    (hC : ∀ u, s.levelNorm (k + 1) u ≤ C * (T.levelNorm k ((nab ∘ₗ LinearMap.inr ℝ Z S) u) + s.levelNorm k u)) :
    ∃ K, ∀ g, σ.levelNorm (k + 1) g ≤ K * (T.levelNorm k (nab g) + σ.levelNorm k g) := by
  subst hσ; exact exists_prod_levelNorm_succ_le hS hP hF s T nab k C hC

theorem orthogonalSplitting_of_eq_prod (hP : ProdScaleLaws) (s : InnerProductScale S) (σ : InnerProductScale (Z × S)) (hσ : σ = (InnerProductScale.ofInnerProductSpace Z).orthogonalProd s) :
    InnerProductScale.OrthogonalSplitting σ (InnerProductScale.ofInnerProductSpace Z) s (LinearMap.fst ℝ Z S) (LinearMap.snd ℝ Z S)
      (LinearMap.inl ℝ Z S) (LinearMap.inr ℝ Z S) := by
  subst hσ; exact (hP Z (InnerProductScale.ofInnerProductSpace Z) S s).2.2.2.1

end ScaleProductEstimates
end MonopoleEquations
