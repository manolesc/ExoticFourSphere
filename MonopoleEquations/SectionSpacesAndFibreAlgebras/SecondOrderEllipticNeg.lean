import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SecondOrderEllipticRegularity
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem ker_neg (P : S →ₗ[ℝ] S') : LinearMap.ker (-P) = LinearMap.ker P := by
  ext x; simp

theorem range_neg (P : S →ₗ[ℝ] S') : LinearMap.range (-P) = LinearMap.range P :=
  LinearMap.range_neg P

theorem algebraicIndex_neg (P : S →ₗ[ℝ] S') : InnerProductScale.algebraicIndex (-P) = InnerProductScale.algebraicIndex P := by
  unfold InnerProductScale.algebraicIndex; rw [ker_neg, range_neg]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem continuousLinearMap_ker_neg (A : E →L[ℝ] F) : (-A).ker = A.ker := by
  ext x; simp [LinearMap.mem_ker]

theorem continuousLinearMap_range_neg (A : E →L[ℝ] F) : (-A).range = A.range := by
  ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.neg_apply]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
  · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩

theorem hasFiniteIndex_neg_and_index_neg {A : E →L[ℝ] F} (h : IsFiniteIndex A) : IsFiniteIndex (-A) ∧ index (-A) = index A := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [continuousLinearMap_ker_neg]; exact h.finiteDimensional_ker
  · rw [continuousLinearMap_range_neg]; exact h.isClosed_range
  · rw [continuousLinearMap_range_neg]; exact h.finiteDimensional_cokernel
  · unfold index; rw [continuousLinearMap_ker_neg, continuousLinearMap_range_neg]
end

theorem levelNorm_neg (σ : InnerProductScale S) (k : ℕ) (v : S) : σ.levelNorm k (-v) = σ.levelNorm k v := by
  simp [InnerProductScale.levelNorm]

theorem continuousExtension_toCompletedLevel [h : Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (h.out S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem isBoundedLinear_and_continuousExtension_eq [h : Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k) (hT : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) :
    σ.IsBoundedLinear σ' j k P ∧ σ.continuousExtension σ' j k P = T :=
  (h.out S σ S' σ' j k).2.2.2.2.2.2.2.2.2.1 P T hT

theorem isBoundedLinear_comp [h : Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {j k l : ℕ}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.IsBoundedLinear σ'' j l (R ∘ₗ P) :=
  (((h.out S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).1

theorem isBoundedLinear_neg {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P) :
    σ.IsBoundedLinear σ' j k (-P) := by
  obtain ⟨C, hC⟩ := hP
  exact ⟨C, fun u => by rw [LinearMap.neg_apply, levelNorm_neg]; exact hC u⟩

theorem isBoundedLinear_succ_id (σ : InnerProductScale S) (k : ℕ) : σ.IsBoundedLinear σ (k + 1) k LinearMap.id :=
  ⟨1, fun u => by
    rw [one_mul, LinearMap.id_apply]; exact Real.sqrt_le_sqrt (σ.inner_self_le_succ k u)⟩

theorem isBoundedLinear_succ_left [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {k : ℕ} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' k k P) : σ.IsBoundedLinear σ' (k + 1) k P := by
  simpa using isBoundedLinear_comp (isBoundedLinear_succ_id σ k) hP

theorem continuousExtension_neg [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) : σ.continuousExtension σ' j k (-P) = -σ.continuousExtension σ' j k P :=
  (isBoundedLinear_and_continuousExtension_eq (-σ.continuousExtension σ' j k P) fun u => by
    rw [ContinuousLinearMap.neg_apply, continuousExtension_toCompletedLevel hb, LinearMap.neg_apply, map_neg]).2

theorem hasEllipticRegularity_neg [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {d : ℕ} {P : S →ₗ[ℝ] S'}
    (h : InnerProductScale.HasEllipticRegularity σ σ' d P) : InnerProductScale.HasEllipticRegularity σ σ' d (-P) where
  isBoundedLinear k := isBoundedLinear_neg (h.isBoundedLinear k)
  isFiniteIndex_and_index_eq k := by
    rw [continuousExtension_neg (h.isBoundedLinear k), algebraicIndex_neg, ← (h.isFiniteIndex_and_index_eq k).2]
    exact hasFiniteIndex_neg_and_index_neg (h.isFiniteIndex_and_index_eq k).1
  exists_inclusion_eq_of_extension_eq_inclusion k x y hxy := by
    rw [continuousExtension_neg (h.isBoundedLinear k), ContinuousLinearMap.neg_apply, neg_eq_iff_eq_neg, ← map_neg] at hxy
    exact h.exists_inclusion_eq_of_extension_eq_inclusion k x (-y) hxy

theorem inner_comp_eq_inner_neg_adjoint_comp {SL SW SX SY : Type} [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW]
    [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    (τL : InnerProductScale SL) (τW : InnerProductScale SW) (τX : InnerProductScale SX) (τY : InnerProductScale SY) (iL : SL →ₗ[ℝ] SW)
    (pL : SW →ₗ[ℝ] SL) (iY : SY →ₗ[ℝ] SW) (pY : SW →ₗ[ℝ] SY) (T : SX →ₗ[ℝ] SW) (Ts : SW →ₗ[ℝ] SX)
    (DF : SX →ₗ[ℝ] SY) (d : SL →ₗ[ℝ] SX)
    (ipL : ∀ ξ w, τW.innerForm 0 (iL ξ) w = τL.innerForm 0 ξ (pL w)) (ipY : ∀ w y, τW.innerForm 0 w (iY y) = τY.innerForm 0 (pY w) y)
    (hadj : ∀ u v, τW.innerForm 0 (T u) v = τX.innerForm 0 u (Ts v)) (hDF : ∀ v, pY (T v) = DF v)
    (hd : ∀ ξ, Ts (iL ξ) = -(d ξ)) (ξ : SL) (y : SY) :
    τY.innerForm 0 (DF (d ξ)) y = τL.innerForm 0 ξ (-(pL (T (Ts (iY y))))) := by
  have k1 : τL.innerForm 0 ξ (pL (T (Ts (iY y)))) = τY.innerForm 0 (pY (T (Ts (iL ξ)))) y := by
    rw [← ipL, τW.inner_symm 0 (iL ξ), hadj, τX.inner_symm 0 (Ts (iY y)), ← hadj, ipY]
  rw [map_neg, k1, hDF, hd, map_neg, LinearMap.map_neg₂, neg_neg]

theorem ker_neg_eq_ker_of_ker_eq_ker_neg (Q : S →ₗ[ℝ] S) (A d : S →ₗ[ℝ] S') (hQ : LinearMap.ker Q = LinearMap.ker A)
    (hA : A = -d) : LinearMap.ker (-Q) = LinearMap.ker d := by
  rw [ker_neg, hQ, hA, ker_neg]

end SecondOrderEllipticRegularity
end MonopoleEquations
