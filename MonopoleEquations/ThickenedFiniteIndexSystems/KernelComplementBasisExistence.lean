import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasis
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace KernelComplementBasis
open ContinuousLinearMap

variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

variable {D : X →L[ℝ] Y} {δ : X →L[ℝ] L'} {d : L →L[ℝ] X} {r : ℕ}

lemma exists_isAdmissibleProjection (hlap : (δ ∘L d).IsInvertible) {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v) :
    ∃ P, IsAdmissibleProjection d v P := by
  set w : RealCoordinateSpace r →L[ℝ] X := kerProjection δ d ∘L v with hwdef
  have hw : Function.Injective w := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : v a + d (-((δ ∘L d).inverse (δ (v a)))) = 0 := by
      simp only [w, comp_apply, kerProjection_apply] at ha
      rw [map_neg, ← sub_eq_add_neg]; exact ha
    exact (hv.eq_zero_of_add_eq_zero this).1
  let S := LinearMap.range (w : RealCoordinateSpace r →ₗ[ℝ] X)
  haveI : FiniteDimensional ℝ S := LinearMap.finiteDimensional_range _
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  let e := LinearEquiv.ofInjective (w : RealCoordinateSpace r →ₗ[ℝ] X) hw
  let Q : X →L[ℝ] RealCoordinateSpace r := (LinearMap.toContinuousLinearMap (e.symm : S →ₗ[ℝ] RealCoordinateSpace r)) ∘L p
  have hQ : ∀ a, Q (w a) = a := by
    intro a
    have hea : ((e a : S) : X) = w a := LinearEquiv.ofInjective_apply _ a
    have h1 : p (w a) = e a := by rw [← hea]; exact hp (e a)
    simp [Q, h1]
  refine ⟨Q ∘L kerProjection δ d, ?_, ?_⟩
  · ext1 a
    exact hQ a
  · ext1 ξ
    simp [kerProjection_apply_map_eq_zero hlap]

lemma exists_isKernelComplementBasis (hDd : D ∘L d = 0) (hlap : (δ ∘L d).IsInvertible)
    [FiniteDimensional ℝ (D.prod δ).ker] (hr : Module.finrank ℝ (D.prod δ).ker = r) :
    ∃ v : RealCoordinateSpace r →L[ℝ] X, IsKernelComplementBasis D d v := by
  let K := (D.prod δ).ker
  let e : RealCoordinateSpace r ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, hr])
  have hk : ∀ k : K, D k = 0 ∧ δ k = 0 := fun k => by
    have := k.2
    rw [LinearMap.mem_ker] at this
    simpa [Prod.mk_eq_zero] using this
  refine ⟨K.subtypeL ∘L LinearMap.toContinuousLinearMap (e : RealCoordinateSpace r →ₗ[ℝ] K), ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, ξ⟩ h
    rw [coprod_apply] at h
    simp only [comp_apply, Submodule.subtypeL_apply, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe] at h
    have hδ : δ (d ξ) = 0 := by
      have := congrArg δ h
      rw [map_add, (hk (e a)).2, zero_add, map_zero] at this
      exact this
    have hξ : ξ = 0 := by
      rw [← inverse_apply_apply hlap ξ]
      simp [hδ]
    subst hξ
    rw [map_zero, add_zero] at h
    have : e a = 0 := Subtype.ext h
    simp only [LinearEquiv.map_eq_zero_iff] at this
    simp [this]
  · ext u
    constructor
    · rintro ⟨⟨a, ξ⟩, rfl⟩
      change D ((e a : X) + d ξ) = 0
      rw [map_add, apply_apply_eq_zero_of_comp_eq_zero hDd, add_zero]
      exact (hk _).1
    · intro hu
      have hu' : D u = 0 := hu
      have hmem : kerProjection δ d u ∈ K := by
        rw [LinearMap.mem_ker]
        simp [apply_kerProjection_eq_of_comp_eq_zero hDd, hu', apply_kerProjection_eq_zero hlap]
      refine ⟨(e.symm ⟨kerProjection δ d u, hmem⟩, (δ ∘L d).inverse (δ u)), ?_⟩
      change ((e (e.symm ⟨kerProjection δ d u, hmem⟩) : K) : X) + d ((δ ∘L d).inverse (δ u)) = u
      rw [LinearEquiv.apply_symm_apply]
      show kerProjection δ d u + _ = u
      rw [kerProjection_apply]
      abel

lemma isKernelComplementBasis_comp_add_comp {v : RealCoordinateSpace r →L[ℝ] X} (hDd : D ∘L d = 0) (hv : IsKernelComplementBasis D d v) (A B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r)
    (hAB : ∀ a, A (B a) = a) (hBA : ∀ a, B (A a) = a) (η : RealCoordinateSpace r →L[ℝ] L) :
    IsKernelComplementBasis D d (v ∘L A + d ∘L η) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, ξ⟩ h
    rw [coprod_apply] at h
    simp only [add_apply, comp_apply] at h
    have h' : v (A a) + d (η a + ξ) = 0 := by rw [map_add, ← add_assoc]; exact h
    obtain ⟨h1, h2⟩ := hv.eq_zero_of_add_eq_zero h'
    have ha : a = 0 := by rw [← hBA a, h1, map_zero]
    subst ha
    simp only [map_zero, zero_add] at h2
    simp [h2]
  · ext u
    constructor
    · rintro ⟨⟨a, ξ⟩, rfl⟩
      show D _ = 0
      simp [coprod_apply, hv.apply_basis_eq_zero, apply_apply_eq_zero_of_comp_eq_zero hDd]
    · intro hu
      obtain ⟨a, ξ, rfl⟩ := hv.exists_eq_add_of_apply_eq_zero hu
      refine ⟨(B a, ξ - η (B a)), ?_⟩
      change (v (A (B a)) + d (η (B a))) + d (ξ - η (B a)) = v a + d ξ
      rw [hAB, map_sub]
      abel

lemma isAdmissibleProjection_comp_add_comp {v : RealCoordinateSpace r →L[ℝ] X} {P : X →L[ℝ] RealCoordinateSpace r} (hP : IsAdmissibleProjection d v P) (A B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r)
    (hBA : ∀ a, B (A a) = a) (η : RealCoordinateSpace r →L[ℝ] L) :
    IsAdmissibleProjection d (v ∘L A + d ∘L η) (B ∘L P) := by
  constructor
  · ext1 a
    simp [hP.apply_basis_eq, hP.apply_orbit_eq_zero, hBA]
  · ext1 ξ
    simp [hP.apply_orbit_eq_zero]

lemma isKernelComplementBasis_equiv_comp {v : RealCoordinateSpace r →L[ℝ] X} {D' : X →L[ℝ] Y} {d' : L →L[ℝ] X} (e : X ≃L[ℝ] X) (b : Y ≃L[ℝ] Y)
    (hD' : ∀ u, D' u = b (D (e.symm u))) (hd' : d'.range = ((e : X →L[ℝ] X) ∘L d).range)
    (hd'inj : Function.Injective d') (hDd : D ∘L d = 0) (hv : IsKernelComplementBasis D d v) :
    IsKernelComplementBasis D' d' ((e : X →L[ℝ] X) ∘L v) := by
  have h1 : ∀ ξ, ∃ ζ, d' ξ = e (d ζ) := fun ξ => by
    have : d' ξ ∈ d'.range := ⟨ξ, rfl⟩
    rw [hd'] at this
    obtain ⟨ζ, hζ⟩ := this
    exact ⟨ζ, hζ.symm⟩
  have h2 : ∀ ζ, ∃ ξ, e (d ζ) = d' ξ := fun ζ => by
    have : e (d ζ) ∈ ((e : X →L[ℝ] X) ∘L d).range := ⟨ζ, rfl⟩
    rw [← hd'] at this
    obtain ⟨ξ, hξ⟩ := this
    exact ⟨ξ, hξ.symm⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, ξ⟩ h
    rw [coprod_apply] at h
    obtain ⟨ζ, hζ⟩ := h1 ξ
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, hζ] at h
    rw [← map_add, ContinuousLinearEquiv.map_eq_zero_iff] at h
    obtain ⟨ha, hz⟩ := hv.eq_zero_of_add_eq_zero h
    subst ha hz
    rw [map_zero, map_zero] at hζ
    have : ξ = 0 := hd'inj (by rw [hζ, map_zero])
    simp [this]
  · ext u
    constructor
    · rintro ⟨⟨a, ξ⟩, rfl⟩
      show D' _ = 0
      obtain ⟨ζ, hζ⟩ := h1 ξ
      simp [coprod_apply, hζ, hD', hv.apply_basis_eq_zero, apply_apply_eq_zero_of_comp_eq_zero hDd]
    · intro hu
      have hu' : D (e.symm u) = 0 := by
        have : D' u = 0 := hu
        rw [hD'] at this
        simpa using this
      obtain ⟨a, ζ, hz⟩ := hv.exists_eq_add_of_apply_eq_zero hu'
      obtain ⟨ξ, hξ⟩ := h2 ζ
      refine ⟨(a, ξ), ?_⟩
      change e (v a) + d' ξ = u
      rw [← hξ, ← map_add, ← hz, ContinuousLinearEquiv.apply_symm_apply]

lemma isAdmissibleProjection_equiv_comp {v : RealCoordinateSpace r →L[ℝ] X} {d' : L →L[ℝ] X} {P : X →L[ℝ] RealCoordinateSpace r} (e : X ≃L[ℝ] X)
    (hd' : d'.range = ((e : X →L[ℝ] X) ∘L d).range) (hP : IsAdmissibleProjection d v P) :
    IsAdmissibleProjection d' ((e : X →L[ℝ] X) ∘L v) (P ∘L (e.symm : X →L[ℝ] X)) := by
  constructor
  · ext1 a
    simp [hP.apply_basis_eq]
  · ext1 ξ
    have : d' ξ ∈ d'.range := ⟨ξ, rfl⟩
    rw [hd'] at this
    obtain ⟨ζ, hζ⟩ := this
    simp [← hζ, hP.apply_orbit_eq_zero]

end KernelComplementBasis
end MonopoleEquations
