import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularityCompletedLevels
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleEllipticRegularity
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  {σ : InnerProductScale S} {σ' : InnerProductScale S'} {d : ℕ} {P : S →ₗ[ℝ] S'}

theorem finiteDimensional_ker (he : ContinuousExtensionProperties) (h : HasEllipticRegularity σ σ' d P) : FiniteDimensional ℝ (LinearMap.ker P) := by
  have := (h.isFiniteIndex_and_index_eq 0).1.finiteDimensional_ker
  let E := σ.continuousExtension σ' (0 + d) 0 P
  let φ : LinearMap.ker P →ₗ[ℝ] E.ker :=
    LinearMap.codRestrict E.ker ((σ.toCompletedLevel (0 + d)).comp (LinearMap.ker P).subtype) (fun u => by
      have hu : P u = 0 := u.2
      simp [E, LinearMap.mem_ker, continuousExtension_toCompletedLevel he (h.isBoundedLinear 0), hu])
  have hφ : Function.Injective φ := fun u v huv => by
    apply Subtype.ext
    apply toCompletedLevel_injective he σ (0 + d)
    exact congrArg Subtype.val huv
  exact Module.Finite.of_injective φ hφ

theorem finiteDimensional_quotient_range (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (h : HasEllipticRegularity σ σ' d P) :
    FiniteDimensional ℝ (S' ⧸ LinearMap.range P) := by
  have := (h.isFiniteIndex_and_index_eq 0).1.finiteDimensional_cokernel
  let E := σ.continuousExtension σ' (0 + d) 0 P
  let ψ : S' →ₗ[ℝ] σ'.CompletedLevel 0 ⧸ E.range := E.range.mkQ ∘ₗ σ'.toCompletedLevel 0
  have hk : LinearMap.ker ψ = LinearMap.range P := by
    ext f
    simp only [ψ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨u, -, hu⟩ := exists_toCompletedLevel_eq_of_continuousExtension_eq he hi hσ hσ' h 0 x f hx
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      exact ⟨σ.toCompletedLevel (0 + d) u, continuousExtension_toCompletedLevel he (h.isBoundedLinear 0) u⟩
  exact ((Submodule.quotEquivOfEq _ _ hk.symm).trans (LinearMap.quotKerEquivRange ψ)).symm.finiteDimensional

theorem injective_continuousExtension_iff (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (h : HasEllipticRegularity σ σ' d P)
    (k : ℕ) : Function.Injective (σ.continuousExtension σ' (k + d) k P) ↔ Function.Injective P := by
  constructor
  · intro hE u v huv
    apply toCompletedLevel_injective he σ (k + d)
    apply hE
    rw [continuousExtension_toCompletedLevel he (h.isBoundedLinear k), continuousExtension_toCompletedLevel he (h.isBoundedLinear k), huv]
  · intro hP x y hxy
    have h0 : σ.continuousExtension σ' (k + d) k P (x - y) = σ'.toCompletedLevel k 0 := by rw [map_sub, hxy, sub_self, map_zero]
    obtain ⟨u, hu, hPu⟩ := exists_toCompletedLevel_eq_of_continuousExtension_eq he hi hσ hσ' h k (x - y) 0 h0
    have hu0 : u = 0 := hP (by rw [hPu, map_zero])
    rw [hu0, map_zero] at hu
    exact sub_eq_zero.mp hu.symm

theorem surjective_continuousExtension_iff (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (h : HasEllipticRegularity σ σ' d P)
    (k : ℕ) : Function.Surjective (σ.continuousExtension σ' (k + d) k P) ↔ Function.Surjective P := by
  constructor
  · intro hE f
    obtain ⟨x, hx⟩ := hE (σ'.toCompletedLevel k f)
    obtain ⟨u, -, hu⟩ := exists_toCompletedLevel_eq_of_continuousExtension_eq he hi hσ hσ' h k x f hx
    exact ⟨u, hu⟩
  · intro hP
    have hcl : IsClosed (Set.range (σ.continuousExtension σ' (k + d) k P)) := by
      have := (h.isFiniteIndex_and_index_eq k).1.isClosed_range
      rw [LinearMap.coe_range] at this
      exact this
    have hd : DenseRange (σ.continuousExtension σ' (k + d) k P) := (denseRange_toCompletedLevel he σ' k).mono (by
      rintro y ⟨f, rfl⟩
      obtain ⟨u, rfl⟩ := hP f
      exact ⟨σ.toCompletedLevel (k + d) u, continuousExtension_toCompletedLevel he (h.isBoundedLinear k) u⟩)
    have huniv : Set.range (σ.continuousExtension σ' (k + d) k P) = Set.univ := by
      rw [← hcl.closure_eq]; exact hd.closure_range
    intro y
    have : y ∈ Set.range (σ.continuousExtension σ' (k + d) k P) := huniv ▸ Set.mem_univ y
    exact this

theorem isInvertible_continuousExtension_iff (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (h : HasEllipticRegularity σ σ' d P)
    (k : ℕ) : (σ.continuousExtension σ' (k + d) k P).IsInvertible ↔ Function.Bijective P := by
  constructor
  · rintro ⟨e, he'⟩
    have hb : Function.Bijective (σ.continuousExtension σ' (k + d) k P) := by rw [← he']; exact e.bijective
    exact ⟨(injective_continuousExtension_iff he hi hσ hσ' h k).1 hb.1, (surjective_continuousExtension_iff he hi hσ hσ' h k).1 hb.2⟩
  · rintro ⟨hI, hS⟩
    have hE := (injective_continuousExtension_iff he hi hσ hσ' h k).2 hI
    have hS' := (surjective_continuousExtension_iff he hi hσ hσ' h k).2 hS
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hE)
      (LinearMap.range_eq_top.mpr hS'), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end NormScaleEllipticRegularity
end MonopoleEquations
