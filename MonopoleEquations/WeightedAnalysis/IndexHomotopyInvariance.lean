import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
open Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace AlgebraicIndexInvariance
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem algebraicIndex_add_eq_of_forall_mem_segment [Fact ContinuousExtensionProperties] [Fact IndexStability] (σ : InnerProductScale S) (σ' : InnerProductScale S') (T B : S →ₗ[ℝ] S')
    (hB : σ.IsOrderOne σ' B) (h : ∀ s ∈ Icc (0 : ℝ) 1, HasEllipticRegularity σ σ' 1 (T + s • B)) :
    algebraicIndex (T + B) = algebraicIndex T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hadd, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' (0 + 1) 0
  have h0 : HasEllipticRegularity σ σ' 1 (T + (0 : ℝ) • B) := h 0 (by simp)
  have h1 : HasEllipticRegularity σ σ' 1 (T + (1 : ℝ) • B) := h 1 (by simp)
  have hT : σ.IsBoundedLinear σ' (0 + 1) 0 T := by
    have := h0.isBoundedLinear 0
    simpa using this
  have hR : ∀ s : ℝ, σ.continuousExtension σ' (0 + 1) 0 (T + s • B) =
      σ.continuousExtension σ' (0 + 1) 0 T + s • σ.continuousExtension σ' (0 + 1) 0 B := fun s => (hadd T B s hT (hB 0)).2
  have hc : ContinuousOn (fun s : ℝ => σ.continuousExtension σ' (0 + 1) 0 (T + s • B)) (Icc 0 1) := by
    simp only [hR]
    fun_prop
  have key := ((Fact.out : IndexStability) (σ.CompletedLevel (0 + 1)) (σ'.CompletedLevel 0) _ (h0.isFiniteIndex_and_index_eq 0).1).2.2
    (fun s : ℝ => σ.continuousExtension σ' (0 + 1) 0 (T + s • B)) hc (fun s hs => ((h s hs).isFiniteIndex_and_index_eq 0).1)
  have e1 := (h1.isFiniteIndex_and_index_eq 0).2
  have e0 := (h0.isFiniteIndex_and_index_eq 0).2
  rw [e1, e0] at key
  simpa using key

theorem algebraicIndex_eq_zero_of_injective_kernel_maps [Fact EllipticRangeKernelDecomposition] (σ : InnerProductScale S) (σ' : InnerProductScale S') (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible)
    (P K' : S →ₗ[ℝ] S') (Ps K : S' →ₗ[ℝ] S) (hE : IsElliptic σ σ' P Ps) (hK : Function.Injective K)
    (hK' : Function.Injective K') (h₁ : ∀ v, Ps v = 0 → P (K v) = 0)
    (h₂ : ∀ u, P u = 0 → Ps (K' u) = 0) : algebraicIndex P = 0 := by
  obtain ⟨-, hfin, -, hind⟩ := (Fact.out : EllipticRangeKernelDecomposition) S σ S' σ' P Ps hσ hσ' hE
  obtain ⟨-, hfin', -, -⟩ := (Fact.out : EllipticRangeKernelDecomposition) S' σ' S σ Ps P hσ' hσ ⟨hE.adjoint_overdetermined_elliptic, hE.overdetermined_elliptic⟩
  have a : Module.finrank ℝ (LinearMap.ker Ps) ≤ Module.finrank ℝ (LinearMap.ker P) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := K.restrict (p := LinearMap.ker Ps) (q := LinearMap.ker P) fun v hv => h₁ v hv)
      fun x y hxy => Subtype.ext (hK (congrArg Subtype.val hxy))
  have b : Module.finrank ℝ (LinearMap.ker P) ≤ Module.finrank ℝ (LinearMap.ker Ps) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := K'.restrict (p := LinearMap.ker P) (q := LinearMap.ker Ps) fun u hu => h₂ u hu)
      fun x y hxy => Subtype.ext (hK' (congrArg Subtype.val hxy))
  rw [hind, le_antisymm a b, sub_self]
end AlgebraicIndexInvariance

theorem indexHomotopyAndSymmetry_holds [Fact ContinuousExtensionProperties] [Fact IndexStability] [Fact EllipticRangeKernelDecomposition] : IndexHomotopyAndSymmetry := by
  intro S _ _ σ S' _ _ σ' hσ hσ'
  exact ⟨fun T B hB h => AlgebraicIndexInvariance.algebraicIndex_add_eq_of_forall_mem_segment σ σ' T B hB h,
    fun P K' Ps K hE hK hK' h₁ h₂ => AlgebraicIndexInvariance.algebraicIndex_eq_zero_of_injective_kernel_maps σ σ' hσ hσ' P K' Ps K hE hK hK' h₁ h₂⟩

instance instFactIndexHomotopyAndSymmetry [Fact ContinuousExtensionProperties] [Fact IndexStability] [Fact EllipticRangeKernelDecomposition] :
    Fact IndexHomotopyAndSymmetry := ⟨indexHomotopyAndSymmetry_holds⟩
end MonopoleEquations
