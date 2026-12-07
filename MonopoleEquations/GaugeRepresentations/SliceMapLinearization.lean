import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.SmoothLocalRightInverse
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SliceMap

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev orbitNormalSpace (P : QuaternionicRepresentation r s V) (v₀ : V) : Submodule ℝ V :=
  (LinearMap.range (P.infinitesimalAction.flip v₀ : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] V))ᗮ

theorem mem_orbitNormalSpace_iff (P : QuaternionicRepresentation r s V) (v₀ φ : V) : φ ∈ orbitNormalSpace P v₀ ↔ φ ∈ P.slice v₀ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h ξ; exact h _ ⟨ξ, rfl⟩
  · rintro h u ⟨ξ, rfl⟩; exact h ξ

def sliceLinearization (P : QuaternionicRepresentation r s V) (v₀ : V) : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀ →L[ℝ] V :=
  (P.infinitesimalAction.flip v₀).coprod (orbitNormalSpace P v₀).subtypeL

theorem sliceLinearization_apply (P : QuaternionicRepresentation r s V) (v₀ : V) (x : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀) :
    sliceLinearization P v₀ x = P.infinitesimalAction x.1 v₀ + (x.2 : V) := rfl

theorem sliceLinearization_bijective (P : QuaternionicRepresentation r s V) (v₀ : V) (hinj : ∀ ξ, P.infinitesimalAction ξ v₀ = 0 → ξ = 0) :
    Function.Bijective (sliceLinearization P v₀) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨ξ, ψ⟩ h
    rw [sliceLinearization_apply] at h
    have hψ : (ψ : V) = -(P.infinitesimalAction ξ v₀) := eq_neg_of_add_eq_zero_right h
    have hin : ⟪P.infinitesimalAction ξ v₀, (ψ : V)⟫ = 0 := ψ.2 _ ⟨ξ, rfl⟩
    rw [hψ, inner_neg_right, neg_eq_zero, inner_self_eq_zero] at hin
    have hξ := hinj ξ hin
    have hψ0 : ψ = 0 := by ext; rw [hψ, hin]; simp
    simp [hξ, hψ0]
  · intro v
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      (LinearMap.range (P.infinitesimalAction.flip v₀ : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] V)).exists_add_mem_mem_orthogonal v
    obtain ⟨ξ, rfl⟩ := hy
    exact ⟨(ξ, ⟨z, hz⟩), rfl⟩

def sliceLinearizationEquiv (P : QuaternionicRepresentation r s V) (v₀ : V) (hinj : ∀ ξ, P.infinitesimalAction ξ v₀ = 0 → ξ = 0) :
    (InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀) ≃L[ℝ] V :=
  (LinearEquiv.ofBijective (sliceLinearization P v₀ : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀ →ₗ[ℝ] V)
    (sliceLinearization_bijective P v₀ hinj)).toContinuousLinearEquiv

theorem coe_sliceLinearizationEquiv (P : QuaternionicRepresentation r s V) (v₀ : V) (hinj : ∀ ξ, P.infinitesimalAction ξ v₀ = 0 → ξ = 0) :
    (sliceLinearizationEquiv P v₀ hinj : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀ →L[ℝ] V) = sliceLinearization P v₀ :=
  ContinuousLinearMap.ext fun _ => rfl

def sliceMap (P : QuaternionicRepresentation r s V) (v₀ : V) (x : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀) : V :=
  P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart x.1) (v₀ + (x.2 : V))

theorem sliceMap_zero (P : QuaternionicRepresentation r s V) (v₀ : V) (hP : P.IsQuaternionicUnitary) (hc0 : InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s) = 1) :
    sliceMap P v₀ 0 = v₀ := by
  simp [sliceMap, hc0, hP.groupAction_one]

theorem contDiff_sliceMap (P : QuaternionicRepresentation r s V) (v₀ : V) (hP : P.IsQuaternionicUnitary)
    (hcs : ContDiff ℝ ∞ (InfinitesimalGaugeAlgebra.unitaryChart : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s)) : ContDiff ℝ ∞ (sliceMap P v₀) := by
  have h1 : ContDiff ℝ ∞ fun x : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀ => P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart x.1) :=
    (hP.contDiff_groupAction.comp hcs).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀ => v₀ + (x.2 : V) :=
    contDiff_const.add ((orbitNormalSpace P v₀).subtypeL.contDiff.comp contDiff_snd)
  exact h1.clm_apply h2

theorem hasFDerivAt_sliceMap (P : QuaternionicRepresentation r s V) (v₀ : V) (hP : P.IsQuaternionicUnitary) (hc0 : InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s) = 1)
    (hcd : HasFDerivAt (InfinitesimalGaugeAlgebra.unitaryChart : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) InfinitesimalGaugeAlgebra.toGaugeAlgebra 0) :
    HasFDerivAt (sliceMap P v₀) (sliceLinearization P v₀) 0 := by
  have hact := QuaternionicActionDerivative.hasFDerivAt_groupAction hP (InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s))
  have h1 := HasFDerivAt.comp (0 : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀)
      (hact.comp (0 : InfinitesimalGaugeAlgebra r s) hcd : HasFDerivAt (P.groupAction ∘ InfinitesimalGaugeAlgebra.unitaryChart) _ ((0 : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀).1))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := InfinitesimalGaugeAlgebra r s) (F := orbitNormalSpace P v₀) (p := 0))
  have h2 := (ContinuousLinearMap.hasFDerivAt (x := (0 : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀))
    ((orbitNormalSpace P v₀).subtypeL ∘L ContinuousLinearMap.snd ℝ _ _)).const_add v₀
  refine (h1.clm_apply h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  show P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s)) (x.2 : V) +
      fderiv ℝ P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart 0) (InfinitesimalGaugeAlgebra.toGaugeAlgebra x.1) (v₀ + ((0 : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀).2 : V)) =
    P.infinitesimalAction x.1 v₀ + (x.2 : V)
  rw [hc0, hP.groupAction_one, Prod.snd_zero, Submodule.coe_zero, add_zero, ContinuousLinearMap.one_apply,
    add_comm]
  rfl

end SliceMap
end MonopoleEquations
