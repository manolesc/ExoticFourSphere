import MonopoleEquations.LinearizationLimits.OrthogonalProjectionEllipticHypotheses
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothOrthogonalProjection

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem starProjection_comm_of_adjoint (E : Submodule ℝ H) [E.HasOrthogonalProjection] (K L : H →L[ℝ] H)
    (hadj : ∀ x y, ⟪K x, y⟫ = ⟪x, L y⟫) (hL : ∀ x ∈ E, L x ∈ E) (hK : ∀ x ∈ E, K x ∈ E) (x : H) :
    E.starProjection (K x) = K (E.starProjection x) := by
  have h1 : K (x - E.starProjection x) ∈ Eᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, hadj, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal x) _ (hL u hu)
  have h2 : E.starProjection (K (x - E.starProjection x)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff E).2 h1
  have h3 : E.starProjection (K (E.starProjection x)) = K (E.starProjection x) :=
    Submodule.starProjection_eq_self_iff.2 (hK _ (Submodule.starProjection_apply_mem _ _))
  rw [map_sub, map_sub, h3, sub_eq_zero] at h2
  exact h2

theorem eq_zero_of_inner_denseRange {α : Type*} {f : α → H} (hd : DenseRange f) (w : H)
    (h : ∀ s, ⟪w, f s⟫ = 0) : w = 0 := by
  have : ⟪w, w⟫ = 0 :=
    hd.induction_on (p := fun b => ⟪w, b⟫ = 0) w
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) h
  exact inner_self_eq_zero.1 this

theorem inner_adjoint_of_denseRange {α : Type*} {f : α → H} (hd : DenseRange f) (K L : H →L[ℝ] H)
    (h : ∀ a b, ⟪K (f a), f b⟫ = ⟪f a, L (f b)⟫) (x y : H) : ⟪K x, y⟫ = ⟪x, L y⟫ := by
  refine hd.induction_on₂ (p := fun x y => ⟪K x, y⟫ = ⟪x, L y⟫) ?_ h x y
  exact isClosed_eq ((K.continuous.comp continuous_fst).inner continuous_snd)
    (continuous_fst.inner (L.continuous.comp continuous_snd))

theorem mem_of_mem_topologicalClosure_span (s : Set H) (E : Submodule ℝ H) (hE : IsClosed (E : Set H)) (K : H →L[ℝ] H)
    (h : ∀ x ∈ s, K x ∈ E) : ∀ x ∈ (Submodule.span ℝ s).topologicalClosure, K x ∈ E := by
  intro x hx
  have hle : (Submodule.span ℝ s).topologicalClosure ≤ E.comap (K : H →ₗ[ℝ] H) := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]; intro y hy; exact h y hy
    · exact hE.preimage K.continuous
  exact hle hx
end

section
variable {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S)

theorem inner_toCompletedLevel (hE : ContinuousExtensionProperties) (k : ℕ) (u v : S) : ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v :=
  (hE S σ S σ 0 k).2.1 u v
theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := (hE S σ S σ 0 k).2.2.1
theorem toCompletedLevel_injective (hE : ContinuousExtensionProperties) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) := (hE S σ S σ 0 k).2.2.2.1
theorem levelNorm_mono (hE : ContinuousExtensionProperties) (j k : ℕ) (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  (hE S σ S σ j k).2.2.2.2.1 u h
theorem inclusion_self (hE : ContinuousExtensionProperties) (k : ℕ) : σ.inclusion k k = 1 := (hE S σ S σ k k).2.2.2.2.2.2.1
theorem continuousExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (j k : ℕ) (P : S →ₗ[ℝ] S) (hP : σ.IsBoundedLinear σ j k P) (u : S) :
    σ.continuousExtension σ j k P (σ.toCompletedLevel j u) = σ.toCompletedLevel k (P u) := (hE S σ S σ j k).2.2.2.2.2.2.2.1 P hP u
theorem continuousExtension_comp (hE : ContinuousExtensionProperties) (j k l : ℕ) (P R : S →ₗ[ℝ] S) (hP : σ.IsBoundedLinear σ j k P)
    (hR : σ.IsBoundedLinear σ k l R) : σ.continuousExtension σ j l (R ∘ₗ P) = σ.continuousExtension σ k l R ∘L σ.continuousExtension σ j k P :=
  ((hE S σ S σ j k).2.2.2.2.2.2.2.2.2.2.2 S σ l).1 P R hP hR |>.2
theorem isBoundedLinear_id (hE : ContinuousExtensionProperties) (j k : ℕ) (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by simpa using levelNorm_mono σ hE j k h u⟩
theorem isBoundedLinear_zero_zero_of_zero_one (hE : ContinuousExtensionProperties) (K : S →ₗ[ℝ] S) (hK : σ.IsBoundedLinear σ 0 1 K) : σ.IsBoundedLinear σ 0 0 K := by
  obtain ⟨C, hC⟩ := hK
  exact ⟨C, fun u => (levelNorm_mono σ hE 1 0 (Nat.zero_le 1) (K u)).trans (hC u)⟩
end

end SmoothOrthogonalProjection
end MonopoleEquations
