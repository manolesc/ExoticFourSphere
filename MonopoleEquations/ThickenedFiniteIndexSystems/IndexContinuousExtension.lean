import MonopoleEquations.ThickenedFiniteIndexSystems.NormScaleInclusionInjective
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleExtension
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties]
variable (σ : InnerProductScale S) (σ' : InnerProductScale S') (e : ℕ) (Q : S →ₗ[ℝ] S')

theorem index_continuousExtension_eq_algebraicIndex (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (hb : ∀ k, σ.IsBoundedLinear σ' (k + e) k Q)
    (hr : ∀ k (x : σ.CompletedLevel (k + e)) (y : σ'.CompletedLevel (k + 1)), σ.continuousExtension σ' (k + e) k Q x = σ'.inclusion (k + 1) k y →
      ∃ z : σ.CompletedLevel (k + 1 + e), σ.inclusion (k + 1 + e) (k + e) z = x)
    (k : ℕ) (hcl : IsClosed ((σ.continuousExtension σ' (k + e) k Q).range : Set (σ'.CompletedLevel k)))
    (hfin : FiniteDimensional ℝ (σ'.CompletedLevel k ⧸ (σ.continuousExtension σ' (k + e) k Q).range)) :
    index (σ.continuousExtension σ' (k + e) k Q) = algebraicIndex Q := by
  set T := σ.continuousExtension σ' (k + e) k Q with hT
  unfold index algebraicIndex
  have hker : (LinearMap.ker Q).map (σ.toCompletedLevel (k + e)) = T.ker := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      show T (σ.toCompletedLevel (k + e) u) = 0
      rw [hT, continuousExtension_toCompletedLevel σ σ' (hb k), LinearMap.mem_ker.1 hu, map_zero]
    · intro hx
      have hx' : T x = 0 := hx
      obtain ⟨u, hu, hQ⟩ := exists_smooth_preimage_of_continuousExtension_eq σ σ' e Q hσ hσ' hb hr k x 0 (by rw [← hT, hx', map_zero])
      exact ⟨u, LinearMap.mem_ker.2 hQ, hu⟩
  have h1 : Module.finrank ℝ (LinearMap.ker Q) = Module.finrank ℝ T.ker := by
    rw [← hker]
    exact (Submodule.equivMapOfInjective _ (toCompletedLevel_injective σ (k + e)) _).finrank_eq
  let φ : S' →ₗ[ℝ] σ'.CompletedLevel k ⧸ T.range := T.range.mkQ ∘ₗ σ'.toCompletedLevel k
  have hφk : LinearMap.ker φ = LinearMap.range Q := by
    ext f
    constructor
    · intro hf
      have : σ'.toCompletedLevel k f ∈ T.range := (Submodule.Quotient.mk_eq_zero _).1 hf
      obtain ⟨x, hx⟩ := this
      obtain ⟨u, -, hQ⟩ := exists_smooth_preimage_of_continuousExtension_eq σ σ' e Q hσ hσ' hb hr k x f hx
      exact ⟨u, hQ⟩
    · rintro ⟨u, rfl⟩
      show T.range.mkQ (σ'.toCompletedLevel k (Q u)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← continuousExtension_toCompletedLevel σ σ' (hb k) u]
      exact ⟨_, rfl⟩
  have hφs : Function.Surjective φ := by
    have htop : T.range ⊔ LinearMap.range (σ'.toCompletedLevel k) = ⊤ := by
      have := hfin
      have hc := Submodule.isClosed_mono_of_finiteDimensional_quotient
        (t := T.range ⊔ LinearMap.range (σ'.toCompletedLevel k)) hcl le_sup_left
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ closure (Set.range (σ'.toCompletedLevel k)) := by
        rw [(denseRange_toCompletedLevel σ' k).closure_range]; trivial
      exact hc.closure_subset
        (closure_mono (fun z hz => Submodule.mem_sup_right (LinearMap.mem_range.2 hz)) hy)
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    have hy : y ∈ T.range ⊔ LinearMap.range (σ'.toCompletedLevel k) := by rw [htop]; trivial
    obtain ⟨a, ha, b, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨f, ?_⟩
    show T.range.mkQ (σ'.toCompletedLevel k f) = T.range.mkQ (a + σ'.toCompletedLevel k f)
    have ha0 : T.range.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).2 ha
    rw [map_add, ha0, zero_add]
  have h2 : Module.finrank ℝ (S' ⧸ LinearMap.range Q) = Module.finrank ℝ (σ'.CompletedLevel k ⧸ T.range) := by
    rw [← hφk]
    exact (φ.quotKerEquivOfSurjective hφs).finrank_eq
  rw [h1, h2]

end NormScaleExtension
end MonopoleEquations
