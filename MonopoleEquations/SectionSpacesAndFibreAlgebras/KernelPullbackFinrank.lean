import Mathlib

noncomputable section
namespace MonopoleEquations.ThickenedKernelDimension
open Module

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S'] {N : ℕ}

abbrev RealCoordSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

def pullbackSubmodule (T : S →ₗ[ℝ] S') (V : RealCoordSpace N →ₗ[ℝ] S') : Submodule ℝ (S × RealCoordSpace N) :=
  LinearMap.ker (T ∘ₗ LinearMap.fst ℝ S (RealCoordSpace N) - V ∘ₗ LinearMap.snd ℝ S (RealCoordSpace N))

variable {T : S →ₗ[ℝ] S'} {V : RealCoordSpace N →ₗ[ℝ] S'}

theorem mem_pullbackSubmodule {z : S × RealCoordSpace N} : z ∈ pullbackSubmodule T V ↔ T z.1 = V z.2 := by
  simp [pullbackSubmodule, sub_eq_zero]

def pullbackSnd (T : S →ₗ[ℝ] S') (V : RealCoordSpace N →ₗ[ℝ] S') : pullbackSubmodule T V →ₗ[ℝ] RealCoordSpace N :=
  LinearMap.snd ℝ S (RealCoordSpace N) ∘ₗ (pullbackSubmodule T V).subtype

def kerToPullback (T : S →ₗ[ℝ] S') (V : RealCoordSpace N →ₗ[ℝ] S') : LinearMap.ker T →ₗ[ℝ] pullbackSubmodule T V :=
  (LinearMap.inl ℝ S (RealCoordSpace N) ∘ₗ (LinearMap.ker T).subtype).codRestrict (pullbackSubmodule T V) (fun α => by
    rw [mem_pullbackSubmodule]; simpa using α.2)

theorem kerToPullback_injective : Function.Injective (kerToPullback T V) := by
  intro a b h
  apply Subtype.ext
  have := congrArg (fun z : pullbackSubmodule T V => z.1.1) h
  simpa [kerToPullback] using this

theorem range_kerToPullback : LinearMap.range (kerToPullback T V) = LinearMap.ker (pullbackSnd T V) := by
  ext z; constructor
  · rintro ⟨α, rfl⟩; simp [pullbackSnd, kerToPullback]
  · intro hz
    have h2 : z.1.2 = 0 := by simpa [pullbackSnd] using hz
    have h1 : T z.1.1 = 0 := by rw [mem_pullbackSubmodule.1 z.2, h2, map_zero]
    refine ⟨⟨z.1.1, h1⟩, ?_⟩
    apply Subtype.ext
    ext <;> simp [kerToPullback, h2]

theorem range_pullbackSnd : LinearMap.range (pullbackSnd T V) = LinearMap.ker ((LinearMap.range T).mkQ ∘ₗ V) := by
  ext γ; constructor
  · rintro ⟨z, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨z.1.1, mem_pullbackSubmodule.1 z.2⟩
  · intro h
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h
    obtain ⟨α, hα⟩ := h
    exact ⟨⟨(α, γ), mem_pullbackSubmodule.2 hα⟩, rfl⟩

theorem finrank_pullbackSubmodule [FiniteDimensional ℝ (LinearMap.ker T)] (hs : ∀ y, ∃ α γ, T α + V γ = y) :
    FiniteDimensional ℝ (pullbackSubmodule T V) ∧ FiniteDimensional ℝ (S' ⧸ LinearMap.range T) ∧
    (finrank ℝ (pullbackSubmodule T V) : ℤ) =
      (finrank ℝ (LinearMap.ker T) : ℤ) + N - finrank ℝ (S' ⧸ LinearMap.range T) ∧
    finrank ℝ (pullbackSubmodule T V) = finrank ℝ (LinearMap.ker T) +
      finrank ℝ (LinearMap.ker ((LinearMap.range T).mkQ ∘ₗ V)) := by
  have hg : Function.Surjective ((LinearMap.range T).mkQ ∘ₗ V) := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨α, γ, rfl⟩ := hs y
    refine ⟨γ, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    exact ⟨-α, by simp⟩
  have hQ : FiniteDimensional ℝ (S' ⧸ LinearMap.range T) := Module.Finite.of_surjective _ hg
  have hrn := LinearMap.finrank_range_add_finrank_ker ((LinearMap.range T).mkQ ∘ₗ V)
  rw [LinearMap.range_eq_top.2 hg, finrank_top, finrank_euclideanSpace_fin] at hrn
  have hker : finrank ℝ (LinearMap.ker (pullbackSnd T V)) = finrank ℝ (LinearMap.ker T) := by
    rw [← range_kerToPullback]; exact LinearMap.finrank_range_of_inj kerToPullback_injective
  have hk : FiniteDimensional ℝ (LinearMap.ker (pullbackSnd T V)) := by
    have := LinearMap.finiteDimensional_range (kerToPullback T V)
    exact range_kerToPullback (T := T) (V := V) ▸ this
  have : FiniteDimensional ℝ (pullbackSubmodule T V) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, ← LinearMap.rank_range_add_rank_ker (pullbackSnd T V)]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (pullbackSnd T V)
  rw [range_pullbackSnd, hker] at hrn2
  refine ⟨inferInstance, hQ, ?_, by omega⟩
  omega

end MonopoleEquations.ThickenedKernelDimension
