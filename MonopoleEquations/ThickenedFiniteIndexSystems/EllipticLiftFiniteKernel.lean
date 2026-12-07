import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedLevelInclusion
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace EllipticRegularityFiniteKernel
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S')
  {P : S →ₗ[ℝ] S'} {Ps : S' →ₗ[ℝ] S}

theorem exists_lift_of_continuousExtension_eq_inclusion (hP : IsOverdeterminedElliptic σ σ' P Ps) (k : ℕ) (x : σ.CompletedLevel (k + 1)) (y : σ'.CompletedLevel (k + 1))
    (h : σ.continuousExtension σ' (k + 1) k P x = σ'.inclusion (k + 1) k y) :
    ∃ z : σ.CompletedLevel (k + 1 + 1), σ.inclusion (k + 1 + 1) (k + 1) z = x :=
  hP.weak_regularity (k + 1) x y fun v => by
    rw [← inner_continuousExtension_eq_inner_adjoint σ σ' hP.toHasEllipticEstimate k x v, h, inclusion_inclusion σ' (Nat.zero_le k) (Nat.le_succ k)]

theorem exists_lift_succ_with_continuousExtension_eq (hP : IsOverdeterminedElliptic σ σ' P Ps) (hσ' : σ'.HasInjectiveInclusion) (k : ℕ) (x : σ.CompletedLevel (k + 1)) (y : σ'.CompletedLevel (k + 1))
    (h : σ.continuousExtension σ' (k + 1) k P x = σ'.inclusion (k + 1) k y) :
    ∃ z : σ.CompletedLevel (k + 1 + 1), σ.inclusion (k + 1 + 1) (k + 1) z = x ∧
      σ.continuousExtension σ' (k + 1 + 1) (k + 1) P z = y := by
  obtain ⟨z, hz⟩ := exists_lift_of_continuousExtension_eq_inclusion σ σ' hP k x y h
  refine ⟨z, hz, inclusion_injective σ' hσ' (Nat.le_succ k) ?_⟩
  rw [inclusion_continuousExtension σ σ' (Nat.le_succ _) (Nat.le_succ k) (hP.bounded_succ _) (hP.bounded_succ _), hz, h]

theorem exists_lift_with_continuousExtension_eq_of_le (hP : IsOverdeterminedElliptic σ σ' P Ps) (hσ' : σ'.HasInjectiveInclusion) {j M : ℕ} (hjM : j ≤ M) (x : σ.CompletedLevel (j + 1))
    (g : σ'.CompletedLevel M) (h : σ.continuousExtension σ' (j + 1) j P x = σ'.inclusion M j g) :
    ∃ z : σ.CompletedLevel (M + 1), σ.inclusion (M + 1) (j + 1) z = x ∧ σ.continuousExtension σ' (M + 1) M P z = g := by
  suffices H : ∀ m, j ≤ m → m ≤ M → ∃ z : σ.CompletedLevel (m + 1), σ.inclusion (m + 1) (j + 1) z = x ∧
      σ.continuousExtension σ' (m + 1) m P z = σ'.inclusion M m g by
    obtain ⟨z, h1, h2⟩ := H M hjM le_rfl
    exact ⟨z, h1, by rw [h2, inclusion_self_apply]⟩
  intro m hjm
  induction m, hjm using Nat.le_induction with
  | base => intro _; exact ⟨x, inclusion_self_apply σ _ x, h⟩
  | succ m hjm ih =>
    intro hm1
    obtain ⟨z, hz1, hz2⟩ := ih (by omega)
    rw [← inclusion_inclusion σ' (Nat.le_succ m) hm1 g] at hz2
    obtain ⟨z', h1, h2⟩ := exists_lift_succ_with_continuousExtension_eq σ σ' hP hσ' m z _ hz2
    refine ⟨z', ?_, h2⟩
    rw [← inclusion_inclusion σ (by omega : j + 1 ≤ m + 1) (Nat.le_succ _) z', h1, hz1]

theorem exists_solution_of_continuousExtension_eq (hP : IsOverdeterminedElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (k : ℕ) (x : σ.CompletedLevel (k + 1))
    (f : S') (h : σ.continuousExtension σ' (k + 1) k P x = σ'.toCompletedLevel k f) : ∃ u, σ.toCompletedLevel (k + 1) u = x ∧ P u = f := by
  obtain ⟨s, hs⟩ := exists_toCompletedLevel_eq_of_forall_lift σ hσ (k + 1) x fun m hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨z, hz, -⟩ := exists_lift_with_continuousExtension_eq_of_le σ σ' hP hσ'.hasInjectiveInclusion (by omega : k ≤ m') x (σ'.toCompletedLevel m' f)
      (by rw [inclusion_toCompletedLevel σ' (by omega : k ≤ m')]; exact h)
    exact ⟨z, hz⟩
  refine ⟨s, hs, toCompletedLevel_injective σ' k ?_⟩
  rw [← continuousExtension_toCompletedLevel σ σ' (hP.bounded_succ k), hs, h]

theorem exists_norm_le_continuousExtension_add_inclusion (hP : IsOverdeterminedElliptic σ σ' P Ps) (k : ℕ) : ∃ C : ℝ, ∀ x : σ.CompletedLevel (k + 1),
    ‖x‖ ≤ C * (‖σ.continuousExtension σ' (k + 1) k P x‖ + ‖σ.inclusion (k + 1) k x‖) := by
  obtain ⟨C, hC⟩ := hP.norm_succ_le k
  refine ⟨C, fun x => (denseRange_toCompletedLevel σ (k + 1)).induction_on x
    (isClosed_le continuous_norm (continuous_const.mul ((continuous_norm.comp
      (σ.continuousExtension σ' (k + 1) k P).continuous).add (continuous_norm.comp
      (σ.inclusion (k + 1) k).continuous)))) fun u => ?_⟩
  rw [continuousExtension_toCompletedLevel σ σ' (hP.bounded_succ k), inclusion_toCompletedLevel σ (Nat.le_succ k), norm_toCompletedLevel, norm_toCompletedLevel, norm_toCompletedLevel]
  exact hC u

theorem finiteDimensional_ker_and_isClosed_range [Fact KerFiniteRangeClosedOfEstimate] [Fact ApproximableIsClosedIdeal] (hP : IsOverdeterminedElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (k : ℕ) :
    FiniteDimensional ℝ (LinearMap.ker (σ.continuousExtension σ' (k + 1) k P : σ.CompletedLevel (k + 1) →ₗ[ℝ] σ'.CompletedLevel k)) ∧
      IsClosed (LinearMap.range (σ.continuousExtension σ' (k + 1) k P : σ.CompletedLevel (k + 1) →ₗ[ℝ] σ'.CompletedLevel k) : Set (σ'.CompletedLevel k)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_continuousExtension_add_inclusion σ σ' hP k
  have hK : IsCompactOperator (σ.inclusion (k + 1) k) :=
    ((Fact.out : ApproximableIsClosedIdeal) (σ.CompletedLevel (k + 1)) (σ.CompletedLevel k) (σ.CompletedLevel k)).2.2.2.2.2.2.2.1 _
      (isFiniteRankLimit_inclusion σ hσ.hasCompactEmbedding (Nat.lt_succ_self k))
  exact (Fact.out : KerFiniteRangeClosedOfEstimate) (σ.CompletedLevel (k + 1)) (σ'.CompletedLevel k) (σ.CompletedLevel k) _ _ C hK hC

theorem exists_solution_of_continuousExtension_eq_zero (hP : IsOverdeterminedElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (k : ℕ) (x : σ.CompletedLevel (k + 1))
    (hx : σ.continuousExtension σ' (k + 1) k P x = 0) : ∃ u, σ.toCompletedLevel (k + 1) u = x ∧ P u = 0 :=
  exists_solution_of_continuousExtension_eq σ σ' hP hσ hσ' k x 0 (by rw [hx, map_zero])

theorem finiteDimensional_ker [Fact KerFiniteRangeClosedOfEstimate] [Fact ApproximableIsClosedIdeal] (hP : IsOverdeterminedElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) :
    FiniteDimensional ℝ (LinearMap.ker P) := by
  have := (finiteDimensional_ker_and_isClosed_range σ σ' hP hσ 0).1
  let A : σ.CompletedLevel (0 + 1) →ₗ[ℝ] σ'.CompletedLevel 0 := (σ.continuousExtension σ' (0 + 1) 0 P : σ.CompletedLevel (0 + 1) →ₗ[ℝ] σ'.CompletedLevel 0)
  let f : LinearMap.ker P →ₗ[ℝ] LinearMap.ker A :=
    LinearMap.codRestrict (LinearMap.ker A) ((σ.toCompletedLevel (0 + 1)).comp (LinearMap.ker P).subtype)
      fun u => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, A,
          ContinuousLinearMap.coe_coe]
        rw [continuousExtension_toCompletedLevel σ σ' (hP.bounded_succ 0), LinearMap.mem_ker.1 u.2, map_zero]
  exact Module.Finite.of_injective f fun a b hab => by
    have := congrArg Subtype.val hab
    simp only [f, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype] at this
    exact Subtype.ext (toCompletedLevel_injective σ _ this)

end EllipticRegularityFiniteKernel
end MonopoleEquations
