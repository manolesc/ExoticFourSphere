import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace EllipticPerturbationEstimates
open InnerProductScale
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_add_le [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    σ.levelNorm k (u + v) ≤ σ.levelNorm k u + σ.levelNorm k v := by
  have h := ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1
  rw [← h, ← h, ← h, map_add]
  exact norm_add_le _ _

theorem levelNorm_sub_le [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    σ.levelNorm k (u - v) ≤ σ.levelNorm k u + σ.levelNorm k v := by
  have h := ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1
  rw [← h, ← h, ← h, map_sub]
  exact norm_sub_le _ _

theorem levelNorm_mono [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

theorem isBoundedLinear_add [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (k : ℕ) {P K : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' (k + 1) k P) (hK : σ.IsBoundedLinear σ' k k K) : σ.IsBoundedLinear σ' (k + 1) k (P + K) := by
  obtain ⟨C₁, h₁⟩ := hP
  obtain ⟨C₂, h₂⟩ := hK
  refine ⟨C₁ + |C₂|, fun u => ?_⟩
  have hm := levelNorm_mono σ (Nat.le_succ k) u
  have hn := levelNorm_nonneg σ k u
  have h3 : C₂ * σ.levelNorm k u ≤ |C₂| * σ.levelNorm (k + 1) u :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₂) hn).trans
      (mul_le_mul_of_nonneg_left hm (abs_nonneg C₂))
  calc σ'.levelNorm k ((P + K) u) ≤ σ'.levelNorm k (P u) + σ'.levelNorm k (K u) := levelNorm_add_le σ' k _ _
    _ ≤ C₁ * σ.levelNorm (k + 1) u + |C₂| * σ.levelNorm (k + 1) u := add_le_add (h₁ u) ((h₂ u).trans h3)
    _ = (C₁ + |C₂|) * σ.levelNorm (k + 1) u := by ring

theorem exists_levelNorm_le_add_of_estimate [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (k : ℕ) {P K : S →ₗ[ℝ] S'}
    (hP : ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u))
    (hK : σ.IsBoundedLinear σ' k k K) :
    ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k ((P + K) u) + σ.levelNorm k u) := by
  obtain ⟨C, hC⟩ := hP
  obtain ⟨D, hD⟩ := hK
  refine ⟨|C| * (1 + |D|), fun u => ?_⟩
  have hA := levelNorm_nonneg σ' k ((P + K) u)
  have hB := levelNorm_nonneg σ k u
  have hX := levelNorm_nonneg σ' k (P u)
  have h1 : σ'.levelNorm k (P u) ≤ σ'.levelNorm k ((P + K) u) + σ'.levelNorm k (K u) := by
    have : P u = (P + K) u - K u := by simp
    calc σ'.levelNorm k (P u) = σ'.levelNorm k ((P + K) u - K u) := by rw [← this]
      _ ≤ _ := levelNorm_sub_le σ' k _ _
  have h2 : σ'.levelNorm k (K u) ≤ |D| * σ.levelNorm k u :=
    (hD u).trans (mul_le_mul_of_nonneg_right (le_abs_self D) hB)
  have hD0 := abs_nonneg D
  have h3 : σ'.levelNorm k (P u) + σ.levelNorm k u ≤
      (1 + |D|) * (σ'.levelNorm k ((P + K) u) + σ.levelNorm k u) := by nlinarith [mul_nonneg hD0 hA]
  calc σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u) := hC u
    _ ≤ |C| * (σ'.levelNorm k (P u) + σ.levelNorm k u) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg hX hB)
    _ ≤ |C| * ((1 + |D|) * (σ'.levelNorm k ((P + K) u) + σ.levelNorm k u)) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
    _ = _ := by ring

theorem inner_continuousExtension_eq_inner_adjoint [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K : S →ₗ[ℝ] S'} {Ks : S' →ₗ[ℝ] S}
    (hK : IsOrderZeroWithAdjoint σ σ' K Ks) (k : ℕ) (w : σ.CompletedLevel k) (v : S') :
    ⟪σ.inclusion k 0 w, σ.toCompletedLevel 0 (Ks v)⟫ = ⟪σ'.inclusion k 0 (σ.continuousExtension σ' k k K w), σ'.toCompletedLevel 0 v⟫ := by
  have e := (Fact.out : ContinuousExtensionProperties) S σ S' σ' k k
  have e0 := (Fact.out : ContinuousExtensionProperties) S σ S' σ' k 0
  have e0' := (Fact.out : ContinuousExtensionProperties) S' σ' S σ k 0
  have i0 := (Fact.out : ContinuousExtensionProperties) S σ S' σ' 0 0
  have i0' := (Fact.out : ContinuousExtensionProperties) S' σ' S σ 0 0
  refine e.2.2.1.induction_on (p := fun w =>
    ⟪σ.inclusion k 0 w, σ.toCompletedLevel 0 (Ks v)⟫ = ⟪σ'.inclusion k 0 (σ.continuousExtension σ' k k K w), σ'.toCompletedLevel 0 v⟫) w
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => ?_)
  rw [e.2.2.2.2.2.2.2.1 K (hK.bounded k) u, (e0.2.2.2.2.2.1 (Nat.zero_le k)).1 u,
    (e0'.2.2.2.2.2.1 (Nat.zero_le k)).1 (K u), i0.2.1, i0'.2.1]
  exact (hK.inner_apply_eq_inner_adjoint u v).symm

theorem hasWeakRegularity_add [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K : S →ₗ[ℝ] S'} {Ps Ks : S' →ₗ[ℝ] S}
    (hP : σ.HasWeakRegularity σ' Ps) (hK : IsOrderZeroWithAdjoint σ σ' K Ks) : σ.HasWeakRegularity σ' (Ps + Ks) := by
  intro k w h hw
  refine hP k w (h - σ.continuousExtension σ' k k K w) fun v => ?_
  have h1 := hw v
  have h2 := inner_continuousExtension_eq_inner_adjoint σ σ' hK k w v
  rw [LinearMap.add_apply, map_add, inner_add_right] at h1
  rw [map_sub, inner_sub_left]
  linarith

theorem isOrderZeroWithAdjoint_symm {σ : InnerProductScale S} {σ' : InnerProductScale S'} {K : S →ₗ[ℝ] S'} {Ks : S' →ₗ[ℝ] S}
    (hK : IsOrderZeroWithAdjoint σ σ' K Ks) : IsOrderZeroWithAdjoint σ' σ Ks K where
  inner_apply_eq_inner_adjoint u v := by rw [σ.inner_symm, σ'.inner_symm 0 u, hK.inner_apply_eq_inner_adjoint]
  bounded := hK.adjoint_bounded
  adjoint_bounded := hK.bounded

theorem isOverdeterminedElliptic_add [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') {P K : S →ₗ[ℝ] S'}
    {Ps Ks : S' →ₗ[ℝ] S} (hK : IsOrderZeroWithAdjoint σ σ' K Ks) (hP : IsOverdeterminedElliptic σ σ' P Ps) :
    IsOverdeterminedElliptic σ σ' (P + K) (Ps + Ks) where
  inner_apply_eq_inner_adjoint u v := by
    simp only [LinearMap.add_apply, map_add, hP.inner_apply_eq_inner_adjoint, hK.inner_apply_eq_inner_adjoint]
  bounded_succ k := isBoundedLinear_add σ σ' k (hP.bounded_succ k) (hK.bounded k)
  adjoint_bounded_succ k := isBoundedLinear_add σ' σ k (hP.adjoint_bounded_succ k) (hK.adjoint_bounded k)
  norm_succ_le k := exists_levelNorm_le_add_of_estimate σ σ' k (hP.norm_succ_le k) (hK.bounded k)
  weak_regularity := hasWeakRegularity_add σ σ' hP.weak_regularity hK

end EllipticPerturbationEstimates

theorem ellipticOrderZeroPerturbation_holds [Fact ContinuousExtensionProperties] : EllipticOrderZeroPerturbation := by
  intro S _ _ σ S' _ _ σ' P K Ps Ks _ _ hK
  refine ⟨EllipticPerturbationEstimates.isOverdeterminedElliptic_add σ σ' hK, fun h => ⟨EllipticPerturbationEstimates.isOverdeterminedElliptic_add σ σ' hK h.overdetermined_elliptic, ?_⟩⟩
  exact EllipticPerturbationEstimates.isOverdeterminedElliptic_add σ' σ (EllipticPerturbationEstimates.isOrderZeroWithAdjoint_symm hK) h.adjoint_overdetermined_elliptic

instance instFactEllipticOrderZeroPerturbation [Fact ContinuousExtensionProperties] : Fact EllipticOrderZeroPerturbation := ⟨ellipticOrderZeroPerturbation_holds⟩

end MonopoleEquations
