import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticLiftFiniteKernel
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace EllipticRegularityFiniteKernel
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact KerFiniteRangeClosedOfEstimate] [Fact ApproximableIsClosedIdeal] (σ : InnerProductScale S) (σ' : InnerProductScale S')
  {P : S →ₗ[ℝ] S'} {Ps : S' →ₗ[ℝ] S}

theorem eq_zero_of_mem_range_of_mem_ker_adjoint (hP : IsElliptic σ σ' P Ps) {u : S} {s : S'} (hs : Ps s = 0) (hu : P u = s) : s = 0 := by
  apply σ'.eq_zero_of_inner_self_eq_zero
  rw [← hu]
  nth_rewrite 2 [hu]
  rw [hP.overdetermined_elliptic.inner_apply_eq_inner_adjoint, hs, map_zero]

theorem exists_eq_continuousExtension_add_ker_adjoint_zero (hP : IsElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (w : σ'.CompletedLevel 0) :
    ∃ x : σ.CompletedLevel (0 + 1), ∃ s, Ps s = 0 ∧ w = σ.continuousExtension σ' (0 + 1) 0 P x + σ'.toCompletedLevel 0 s := by
  set A : σ.CompletedLevel (0 + 1) →L[ℝ] σ'.CompletedLevel 0 := σ.continuousExtension σ' (0 + 1) 0 P with hA
  set R : Submodule ℝ (σ'.CompletedLevel 0) := LinearMap.range (A : σ.CompletedLevel (0 + 1) →ₗ[ℝ] σ'.CompletedLevel 0) with hR
  have hcl : IsClosed (R : Set (σ'.CompletedLevel 0)) := (finiteDimensional_ker_and_isClosed_range σ σ' hP.overdetermined_elliptic hσ 0).2
  have : CompleteSpace R := hcl.completeSpace_coe
  have hc : IsCompl R Rᗮ := Submodule.isCompl_orthogonal R
  obtain ⟨y, ⟨x, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := w))
  have hPv : ∀ v : S, ⟪z, σ'.toCompletedLevel 0 (P v)⟫ = 0 := fun v => by
    rw [real_inner_comm]
    refine (Submodule.mem_orthogonal R z).1 hz _ ⟨σ.toCompletedLevel (0 + 1) v, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, hA]
    exact continuousExtension_toCompletedLevel σ σ' (hP.overdetermined_elliptic.bounded_succ 0) v
  obtain ⟨y1, hy1⟩ := hP.adjoint_overdetermined_elliptic.weak_regularity 0 z 0 fun v => by
    rw [inclusion_self_apply, hPv, map_zero, inner_zero_left]
  have hB : σ'.continuousExtension σ (0 + 1) 0 Ps y1 = 0 := by
    apply eq_zero_of_inner_toCompletedLevel_eq_zero σ
    intro v
    have := inner_continuousExtension_eq_inner_adjoint σ' σ hP.adjoint_overdetermined_elliptic.toHasEllipticEstimate 0 y1 v
    rw [inclusion_self_apply] at this
    rw [this, hy1, hPv]
  obtain ⟨s, hs1, hs2⟩ := exists_solution_of_continuousExtension_eq_zero σ' σ hP.adjoint_overdetermined_elliptic hσ' hσ 0 y1 hB
  refine ⟨x, s, hs2, ?_⟩
  rw [← hyz, ← hy1, ← hs1, inclusion_toCompletedLevel σ' (Nat.zero_le _)]
  rfl

theorem exists_eq_continuousExtension_add_ker_adjoint (hP : IsElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (k : ℕ) (f : σ'.CompletedLevel k) :
    ∃ x : σ.CompletedLevel (k + 1), ∃ s, Ps s = 0 ∧ f = σ.continuousExtension σ' (k + 1) k P x + σ'.toCompletedLevel k s := by
  obtain ⟨x0, s, hs, hw⟩ := exists_eq_continuousExtension_add_ker_adjoint_zero σ σ' hP hσ hσ' (σ'.inclusion k 0 f)
  obtain ⟨z, -, hz⟩ := exists_lift_with_continuousExtension_eq_of_le σ σ' hP.overdetermined_elliptic hσ'.hasInjectiveInclusion (Nat.zero_le k) x0 (f - σ'.toCompletedLevel k s) (by
    rw [map_sub, inclusion_toCompletedLevel σ' (Nat.zero_le k), hw]; abel)
  exact ⟨z, s, hs, by rw [hz]; abel⟩

theorem isCompl_range_continuousExtension_map_ker (hP : IsElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (k : ℕ) :
    IsCompl (LinearMap.range (σ.continuousExtension σ' (k + 1) k P : σ.CompletedLevel (k + 1) →ₗ[ℝ] σ'.CompletedLevel k))
      (Submodule.map (σ'.toCompletedLevel k) (LinearMap.ker Ps)) := by
  refine IsCompl.of_eq ?_ ?_
  · refine (Submodule.disjoint_def.2 fun y hy1 hy2 => ?_).eq_bot
    obtain ⟨x, rfl⟩ := hy1
    obtain ⟨s, hs, hsy⟩ := hy2
    obtain ⟨u, -, hu⟩ := exists_solution_of_continuousExtension_eq σ σ' hP.overdetermined_elliptic hσ hσ' k x s hsy.symm
    rw [← hsy, eq_zero_of_mem_range_of_mem_ker_adjoint σ σ' hP (LinearMap.mem_ker.1 hs) hu, map_zero]
  · refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨x, s, hs, hf⟩ := exists_eq_continuousExtension_add_ker_adjoint σ σ' hP hσ hσ' k f
    exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨s, LinearMap.mem_ker.2 hs, rfl⟩, hf.symm⟩

theorem isCompl_range_ker_adjoint (hP : IsElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) :
    IsCompl (LinearMap.range P) (LinearMap.ker Ps) := by
  refine IsCompl.of_eq ?_ ?_
  · refine (Submodule.disjoint_def.2 fun y hy1 hy2 => ?_).eq_bot
    obtain ⟨u, rfl⟩ := hy1
    exact eq_zero_of_mem_range_of_mem_ker_adjoint σ σ' hP (LinearMap.mem_ker.1 hy2) rfl
  · refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨x, s, hs, hf⟩ := exists_eq_continuousExtension_add_ker_adjoint_zero σ σ' hP hσ hσ' (σ'.toCompletedLevel 0 f)
    obtain ⟨u, -, hu⟩ := exists_solution_of_continuousExtension_eq σ σ' hP.overdetermined_elliptic hσ hσ' 0 x (f - s) (by
      rw [map_sub, hf]; abel)
    exact Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, _, LinearMap.mem_ker.2 hs, by rw [hu]; abel⟩

end EllipticRegularityFiniteKernel
end MonopoleEquations
