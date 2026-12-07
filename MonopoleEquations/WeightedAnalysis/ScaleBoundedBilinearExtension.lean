import MonopoleEquations.WeightedAnalysis.ScaleBoundedOperatorPaths
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaleBoundedOperators
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

section
variable [Fact ContinuousExtensionProperties]

theorem isBoundedLinear_and_contDiff_path_comp (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (d e : ℕ)
    {P : ℝ → S →ₗ[ℝ] S'} {R : ℝ → S' →ₗ[ℝ] S''}
    (hP : ∀ k, (∀ t, σ.IsBoundedLinear σ' (k + d) (k + e) (P t)) ∧
      ContDiff ℝ ∞ fun t => σ.continuousExtension σ' (k + d) (k + e) (P t))
    (hR : ∀ k, (∀ t, σ'.IsBoundedLinear σ'' (k + e) k (R t)) ∧ ContDiff ℝ ∞ fun t => σ'.continuousExtension σ'' (k + e) k (R t)) :
    ∀ k, (∀ t, σ.IsBoundedLinear σ'' (k + d) k (R t ∘ₗ P t)) ∧
      ContDiff ℝ ∞ fun t => σ.continuousExtension σ'' (k + d) k (R t ∘ₗ P t) := by
  intro k
  refine ⟨fun t => isBoundedLinear_comp σ σ' σ'' ((hP k).1 t) ((hR k).1 t), ?_⟩
  have : (fun t => σ.continuousExtension σ'' (k + d) k (R t ∘ₗ P t)) =
      fun t => σ'.continuousExtension σ'' (k + e) k (R t) ∘L σ.continuousExtension σ' (k + d) (k + e) (P t) :=
    funext fun t => (NormScaleExtension.continuousExtension_comp σ σ' σ'' ((hP k).1 t) ((hR k).1 t)).2
  rw [this]
  exact (hR k).2.clm_comp (hP k).2

theorem bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' i j
  exact (h12 S'' σ'' k).2.1 Q h u v

theorem bilinear_ext_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {i j : ℕ} {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T T' : σ.CompletedLevel i →L[ℝ] σ'.CompletedLevel j →L[ℝ] G)
    (h : ∀ u v, T (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = T' (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v)) : T = T' := by
  have h1 : ∀ u, T (σ.toCompletedLevel i u) = T' (σ.toCompletedLevel i u) := fun u => by
    have := (NormScaleExtension.denseRange_toCompletedLevel σ' j).equalizer (T (σ.toCompletedLevel i u)).continuous (T' (σ.toCompletedLevel i u)).continuous
      (funext fun v => h u v)
    exact ContinuousLinearMap.ext fun y => congrFun this y
  have := (NormScaleExtension.denseRange_toCompletedLevel σ i).equalizer T.continuous T'.continuous (funext h1)
  exact ContinuousLinearMap.ext fun x => congrFun this x

theorem bilinearExtension_add (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    {Q Q' : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (h' : σ.IsBoundedBilinear σ' σ'' i j k Q')
    (hs : σ.IsBoundedBilinear σ' σ'' i j k (Q + Q')) :
    σ.bilinearExtension σ' σ'' i j k (Q + Q') = σ.bilinearExtension σ' σ'' i j k Q + σ.bilinearExtension σ' σ'' i j k Q' :=
  bilinear_ext_toCompletedLevel σ σ' _ _ fun u v => by simp [bilinearExtension_toCompletedLevel σ σ' σ'' hs, bilinearExtension_toCompletedLevel σ σ' σ'' h, bilinearExtension_toCompletedLevel σ σ' σ'' h']

variable [Fact BoundedBilinearLaws]

theorem isTameBilinear_add (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {Q Q' : S →ₗ[ℝ] S' →ₗ[ℝ] S''}
    (h : σ.IsTameBilinear σ' σ'' Q) (h' : σ.IsTameBilinear σ' σ'' Q') : σ.IsTameBilinear σ' σ'' (Q + Q') := by
  have := (((Fact.out : BoundedBilinearLaws) S σ S' σ' S'' σ'').2 Q).2 h
  simpa using this.2.2.2.1 Q' 1 h'

theorem isSmoothBilinearPath_add (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {Q Q' : ℝ → S →ₗ[ℝ] S' →ₗ[ℝ] S''}
    (h : σ.IsSmoothBilinearPath σ' σ'' Q) (h' : σ.IsSmoothBilinearPath σ' σ'' Q') : σ.IsSmoothBilinearPath σ' σ'' fun t => Q t + Q' t := by
  refine ⟨fun t => isTameBilinear_add σ σ' σ'' (h.1 t) (h'.1 t), fun m j hm hj => ?_⟩
  have : (fun t => σ.bilinearExtension σ' σ'' m j j (Q t + Q' t)) =
      fun t => σ.bilinearExtension σ' σ'' m j j (Q t) + σ.bilinearExtension σ' σ'' m j j (Q' t) :=
    funext fun t => bilinearExtension_add σ σ' σ'' (h.1 t m j hm hj).1 (h'.1 t m j hm hj).1
      ((isTameBilinear_add σ σ' σ'' (h.1 t) (h'.1 t)) m j hm hj).1
  rw [this]
  exact (h.2 m j hm hj).add (h'.2 m j hm hj)

end
end ScaleBoundedOperators
end MonopoleEquations
