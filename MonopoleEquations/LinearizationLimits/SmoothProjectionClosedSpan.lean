import MonopoleEquations.LinearizationLimits.CompletedLevelDensity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothOrthogonalProjection
variable {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S)

def closedSpan (A : Set S) : Submodule ℝ (σ.CompletedLevel 0) := (Submodule.span ℝ (σ.toCompletedLevel 0 '' A)).topologicalClosure

instance instHasOrthogonalProjectionClosedSpan (A : Set S) : (closedSpan σ A).HasOrthogonalProjection := by
  unfold closedSpan; infer_instance

theorem isClosed_closedSpan (A : Set S) : IsClosed (closedSpan σ A : Set (σ.CompletedLevel 0)) :=
  Submodule.isClosed_topologicalClosure _

theorem toCompletedLevel_mem_closedSpan (A : Set S) (a : S) (ha : a ∈ A) : σ.toCompletedLevel 0 a ∈ closedSpan σ A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem continuousExtension_mem_closedSpan (hE : ContinuousExtensionProperties) (A : Set S) (K : S →ₗ[ℝ] S) (hK : σ.IsBoundedLinear σ 0 0 K)
    (h : ∀ a ∈ A, σ.toCompletedLevel 0 (K a) ∈ closedSpan σ A) : ∀ x ∈ closedSpan σ A, σ.continuousExtension σ 0 0 K x ∈ closedSpan σ A :=
  mem_of_mem_topologicalClosure_span _ _ (isClosed_closedSpan σ A) _ (by
    rintro _ ⟨a, ha, rfl⟩
    rw [continuousExtension_toCompletedLevel σ hE 0 0 K hK]
    exact h a ha)

theorem inner_continuousExtension_eq_of_adjoint (hE : ContinuousExtensionProperties) (K Ks : S →ₗ[ℝ] S) (hK : σ.IsBoundedLinear σ 0 0 K) (hKs : σ.IsBoundedLinear σ 0 0 Ks)
    (hadj : ∀ u v, σ.innerForm 0 (K u) v = σ.innerForm 0 u (Ks v)) (x y : σ.CompletedLevel 0) :
    ⟪σ.continuousExtension σ 0 0 K x, y⟫ = ⟪x, σ.continuousExtension σ 0 0 Ks y⟫ :=
  inner_adjoint_of_denseRange (denseRange_toCompletedLevel σ hE 0) _ _ (fun a b => by
    rw [continuousExtension_toCompletedLevel σ hE 0 0 K hK, continuousExtension_toCompletedLevel σ hE 0 0 Ks hKs, inner_toCompletedLevel σ hE, inner_toCompletedLevel σ hE, hadj]) x y

theorem starProjection_continuousExtension_comm (hE : ContinuousExtensionProperties) (A : Set S) (K Ks : S →ₗ[ℝ] S) (hK : σ.IsBoundedLinear σ 0 0 K)
    (hKs : σ.IsBoundedLinear σ 0 0 Ks) (hadj : ∀ u v, σ.innerForm 0 (K u) v = σ.innerForm 0 u (Ks v))
    (h1 : ∀ a ∈ A, σ.toCompletedLevel 0 (K a) ∈ closedSpan σ A) (h2 : ∀ a ∈ A, σ.toCompletedLevel 0 (Ks a) ∈ closedSpan σ A) (x : σ.CompletedLevel 0) :
    (closedSpan σ A).starProjection (σ.continuousExtension σ 0 0 K x) = σ.continuousExtension σ 0 0 K ((closedSpan σ A).starProjection x) :=
  starProjection_comm_of_adjoint _ _ _ (inner_continuousExtension_eq_of_adjoint σ hE K Ks hK hKs hadj) (continuousExtension_mem_closedSpan σ hE A Ks hKs h2)
    (continuousExtension_mem_closedSpan σ hE A K hK h1) x

theorem continuousExtension_inclusion_eq_inclusion_succ (hE : ContinuousExtensionProperties) (T : S →ₗ[ℝ] S) (hb : ∀ k, σ.IsBoundedLinear σ k (k + 1) T) (m : ℕ) (z : σ.CompletedLevel m) :
    σ.continuousExtension σ 0 0 T (σ.inclusion m 0 z) = σ.inclusion (m + 1) 0 (σ.continuousExtension σ m (m + 1) T z) := by
  have e1 := continuousExtension_comp σ hE m 0 0 LinearMap.id T (isBoundedLinear_id σ hE m 0 (Nat.zero_le _))
    (isBoundedLinear_zero_zero_of_zero_one σ hE T (hb 0))
  have e2 := continuousExtension_comp σ hE m (m + 1) 0 T LinearMap.id (hb m) (isBoundedLinear_id σ hE (m + 1) 0 (Nat.zero_le _))
  rw [LinearMap.comp_id] at e1
  rw [LinearMap.id_comp] at e2
  have := DFunLike.congr_fun (e1.symm.trans e2) z
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at this
  exact this

theorem exists_toCompletedLevel_eq_starProjection (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (A : Set S) (T : S →ₗ[ℝ] S) (hG : σ.IsAdmissible)
    (hT : Function.Bijective T) (hs : ∀ u v, σ.innerForm 0 (T u) v = σ.innerForm 0 u (T v))
    (hb : ∀ k, σ.IsBoundedLinear σ k (k + 1) T) (hA : ∀ a ∈ A, T a ∈ A) (u : S) :
    ∃ s, σ.toCompletedLevel 0 s = (closedSpan σ A).starProjection (σ.toCompletedLevel 0 u) := by
  have hT0 := isBoundedLinear_zero_zero_of_zero_one σ hE T (hb 0)
  have hTA : ∀ a ∈ A, σ.toCompletedLevel 0 (T a) ∈ closedSpan σ A := fun a ha => toCompletedLevel_mem_closedSpan σ A _ (hA a ha)
  have hc := starProjection_continuousExtension_comm σ hE A T T hT0 hT0 hs hTA hTA
  have key : ∀ m (u : S), ∃ y : σ.CompletedLevel m, σ.inclusion m 0 y = (closedSpan σ A).starProjection (σ.toCompletedLevel 0 u) := by
    intro m
    induction m with
    | zero => intro u; exact ⟨_, by rw [inclusion_self σ hE 0]; rfl⟩
    | succ m ih =>
      intro u
      obtain ⟨v, rfl⟩ := hT.2 u
      obtain ⟨y, hy⟩ := ih v
      refine ⟨σ.continuousExtension σ m (m + 1) T y, ?_⟩
      rw [← continuousExtension_inclusion_eq_inclusion_succ σ hE T hb m y, hy, ← hc, continuousExtension_toCompletedLevel σ hE 0 0 T hT0]
  exact (hI S σ).2.2.1 hG.hasInjectiveInclusion hG.isCompleteAllLevels 0 _ (fun m _ => key m u)

def smoothProjection (hE : ContinuousExtensionProperties) (A : Set S) (h : ∀ u, ∃ s, σ.toCompletedLevel 0 s = (closedSpan σ A).starProjection (σ.toCompletedLevel 0 u)) :
    S →ₗ[ℝ] S where
  toFun u := (h u).choose
  map_add' u v := toCompletedLevel_injective σ hE 0 (by
    rw [(h (u + v)).choose_spec, map_add (σ.toCompletedLevel 0) (h u).choose (h v).choose, (h u).choose_spec,
      (h v).choose_spec, map_add, map_add])
  map_smul' c u := toCompletedLevel_injective σ hE 0 (by
    rw [(h (c • u)).choose_spec, RingHom.id_apply, map_smul (σ.toCompletedLevel 0) c (h u).choose, (h u).choose_spec,
      map_smul, map_smul])

theorem toCompletedLevel_smoothProjection (hE : ContinuousExtensionProperties) (A : Set S)
    (h : ∀ u, ∃ s, σ.toCompletedLevel 0 s = (closedSpan σ A).starProjection (σ.toCompletedLevel 0 u)) (u : S) :
    σ.toCompletedLevel 0 (smoothProjection σ hE A h u) = (closedSpan σ A).starProjection (σ.toCompletedLevel 0 u) := (h u).choose_spec

end SmoothOrthogonalProjection
end MonopoleEquations
