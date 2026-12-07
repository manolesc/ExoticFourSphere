import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.WeightedAnalysis.DeformationOperatorContinuity
open scoped Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAtZero

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem continuousExtension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem continuousExtension_add_smul [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P P' : S →ₗ[ℝ] S') (c : ℝ)
    (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j k P') :
    σ.continuousExtension σ' j k (P + c • P') = σ.continuousExtension σ' j k P + c • σ.continuousExtension σ' j k P' :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' c hP hP').2

theorem inclusion_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (j k : ℕ) (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem levelNorm_le_of_le [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (j k : ℕ) (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

theorem ext_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (j : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : σ.CompletedLevel j →L[ℝ] F) (h : ∀ u, f (σ.toCompletedLevel j u) = g (σ.toCompletedLevel j u)) : f = g := by
  have hd : DenseRange (σ.toCompletedLevel j) := ((Fact.out : ContinuousExtensionProperties) S σ S σ j j).2.2.1
  exact DFunLike.coe_injective (hd.equalizer f.continuous g.continuous (funext h))

theorem isBoundedLinear_of_isBoundedBilinear (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'')
    (i j k : ℕ) (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (g : S) : σ'.IsBoundedLinear σ'' j k (Q g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * σ.levelNorm i g, fun u => hC g u⟩

theorem isBoundedLinear_succ [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (j : ℕ) (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j j P) : σ.IsBoundedLinear σ' (j + 1) j P := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u => (hC u).trans ?_⟩
  have h0 : 0 ≤ σ.levelNorm j u := Real.sqrt_nonneg _
  calc C * σ.levelNorm j u ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * σ.levelNorm (j + 1) u :=
      mul_le_mul_of_nonneg_left (levelNorm_le_of_le σ (j + 1) j (by omega) u) (le_max_right _ _)
end

section
variable {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem isFiniteRankLimit_add [Fact ApproximableIsClosedIdeal] (K K' : E →L[ℝ] F) (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

theorem isFiniteRankLimit_smul [Fact ApproximableIsClosedIdeal] (c : ℝ) (K : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K h

theorem isFiniteRankLimit_sub [Fact ApproximableIsClosedIdeal] (K K' : E →L[ℝ] F) (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  have := isFiniteRankLimit_add K ((-1 : ℝ) • K') h (isFiniteRankLimit_smul (-1) K' h')
  simpa [sub_eq_add_neg] using this

theorem isFiniteRankLimit_clm_comp [Fact ApproximableIsClosedIdeal] (K : E →L[ℝ] F) (S : F →L[ℝ] W) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F W).2.2.2.2.1 K S h

theorem isFiniteRankLimit_comp_clm [Fact ApproximableIsClosedIdeal] (K : F →L[ℝ] W) (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F W).2.2.2.2.2.1 K S h

theorem conjugate_add (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (X X' : E →L[ℝ] F) :
    conjugate a b (X + X') = conjugate a b X + conjugate a b X' := by
  ext x; simp [conjugate]

theorem conjugate_smul (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (c : ℝ) (X : E →L[ℝ] F) :
    conjugate a b (c • X) = c • conjugate a b X := by
  ext x; simp [conjugate]

theorem isFiniteRankLimit_conjugate [Fact ApproximableIsClosedIdeal] (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (K : E →L[ℝ] F) (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (conjugate a b K) :=
  isFiniteRankLimit_clm_comp _ _ (isFiniteRankLimit_comp_clm K _ h)

theorem orientationActionSign_equiv_comp [Fact OrientationActionSignCalculus] (B : E →L[ℝ] W) (hB : IsFiniteIndex B) (e : W ≃L[ℝ] F)
    (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (hC : IsFiniteRankLimit (conjugate a (e.trans (b.trans e.symm)) B - B)) :
    orientationActionSign ((e : W →L[ℝ] F) ∘L B) a b = orientationActionSign B a (e.trans (b.trans e.symm)) := by
  have key := (((Fact.out : OrientationActionSignCalculus) E W B hB).2 a _ hC).2.2.1 E F (.refl ℝ E) e
  have h1 : conjugate (.refl ℝ E) e B = (e : W →L[ℝ] F) ∘L B := by
    ext1 x; rfl
  have h2 : (ContinuousLinearEquiv.refl ℝ E).symm.trans (a.trans (.refl ℝ E)) = a :=
    ContinuousLinearEquiv.ext (funext fun x => rfl)
  have h3 : e.symm.trans ((e.trans (b.trans e.symm)).trans e) = b :=
    ContinuousLinearEquiv.ext (funext fun x => by simp)
  rw [h1, h2, h3] at key
  exact key
end

end DeformationOperatorAtZero
end MonopoleEquations
