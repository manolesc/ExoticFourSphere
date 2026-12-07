import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
noncomputable section
namespace MonopoleEquations
namespace OrderOneOperatorIndex
open InnerProductScale

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem isElliptic_symm {σ : InnerProductScale S} {σ' : InnerProductScale S'} {T : S →ₗ[ℝ] S'} {Ts : S' →ₗ[ℝ] S}
    (h : IsElliptic σ σ' T Ts) : IsElliptic σ' σ Ts T := ⟨h.adjoint_overdetermined_elliptic, h.overdetermined_elliptic⟩

theorem adjoint_symm {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} {Ps : S' →ₗ[ℝ] S}
    (h : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v)) : ∀ v u, σ.innerForm 0 (Ps v) u = σ'.innerForm 0 v (P u) := by
  intro v u
  rw [σ.inner_symm, ← h, σ'.inner_symm]

theorem finrank_ker_adjoint_le {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} {Ps : S' →ₗ[ℝ] S}
    (hadj : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v))
    (hfd : FiniteDimensional ℝ (S' ⧸ LinearMap.range P)) :
    Module.finrank ℝ (LinearMap.ker Ps) ≤ Module.finrank ℝ (S' ⧸ LinearMap.range P) := by
  apply LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.range P).mkQ ∘ₗ (LinearMap.ker Ps).subtype)
  intro v w hvw
  have hv : (v : S') - w ∈ LinearMap.range P := by
    have := hvw
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.subtype_apply] at this
    exact (Submodule.Quotient.eq _).1 this
  obtain ⟨u, hu⟩ := hv
  have hk : Ps ((v : S') - w) = 0 := by
    rw [map_sub, LinearMap.mem_ker.1 v.2, LinearMap.mem_ker.1 w.2, sub_zero]
  have h0 : σ'.innerForm 0 ((v : S') - w) ((v : S') - w) = 0 := by
    calc σ'.innerForm 0 ((v : S') - w) ((v : S') - w) = σ'.innerForm 0 (P u) ((v : S') - w) := by rw [hu]
      _ = σ.innerForm 0 u (Ps ((v : S') - w)) := hadj _ _
      _ = 0 := by rw [hk, map_zero]
  exact Subtype.ext (sub_eq_zero.1 (σ'.eq_zero_of_inner_self_eq_zero _ h0))

theorem algebraicIndex_le {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} {Ps : S' →ₗ[ℝ] S}
    (hadj : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v))
    (hfd : FiniteDimensional ℝ (S' ⧸ LinearMap.range P)) :
    algebraicIndex P ≤ (Module.finrank ℝ (LinearMap.ker P) : ℤ) - Module.finrank ℝ (LinearMap.ker Ps) := by
  have := finrank_ker_adjoint_le hadj hfd
  unfold algebraicIndex
  omega
end

theorem adjoint_compressedComp {S W W' M L : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] [AddCommGroup M] [Module ℝ M] [AddCommGroup L] [Module ℝ L]
    {σ : InnerProductScale S} {σW : InnerProductScale W} {σW' : InnerProductScale W'} {σM : InnerProductScale M} {σL : InnerProductScale L}
    {T : S →ₗ[ℝ] W} {Ts : W →ₗ[ℝ] S} {T' : W' →ₗ[ℝ] S} {Ts' : S →ₗ[ℝ] W'}
    {iM : M →ₗ[ℝ] W} {pM : W →ₗ[ℝ] M} {jL : L →ₗ[ℝ] W'} {qL : W' →ₗ[ℝ] L}
    (hT : HasEllipticEstimate σ σW T Ts) (hT' : HasEllipticEstimate σW' σ T' Ts') (hM : IsOrderZeroWithAdjoint σM σW iM pM) (hL : IsOrderZeroWithAdjoint σL σW' jL qL) :
    ∀ u v, σM.innerForm 0 ((pM ∘ₗ T ∘ₗ T' ∘ₗ jL) u) v = σL.innerForm 0 u ((qL ∘ₗ Ts' ∘ₗ Ts ∘ₗ iM) v) := by
  intro u v
  simp only [LinearMap.comp_apply]
  rw [σM.inner_symm, ← hM.inner_apply_eq_inner_adjoint, σW.inner_symm, hT.inner_apply_eq_inner_adjoint, hT'.inner_apply_eq_inner_adjoint, hL.inner_apply_eq_inner_adjoint]

end OrderOneOperatorIndex
end MonopoleEquations
