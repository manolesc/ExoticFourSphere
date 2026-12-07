import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureDeterminant

theorem det_nonneg_of_commute_complexStructure {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J A : V →ₗ[ℝ] V) (hJ : J * J = -1) (hA : A * J = J * A) : 0 ≤ LinearMap.det A := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨J, hJ⟩
  have hφ : ∀ z, φ z = algebraMap ℝ _ z.re + z.im • J := fun z => Complex.liftAux_apply J hJ z
  letI : Module ℂ V := Module.compHom V φ.toRingHom
  haveI : IsScalarTower ℝ ℂ V := ⟨fun r z v => by
    show φ (r • z) v = r • φ z v
    rw [map_smul]; rfl⟩
  have hc : ∀ z, A * φ z = φ z * A := by
    intro z
    rw [hφ, mul_add, add_mul, (Algebra.commutes _ A).symm, mul_smul_comm, smul_mul_assoc, hA]
  let Ac : V →ₗ[ℂ] V :=
    { toFun := A
      map_add' := A.map_add
      map_smul' := fun z v => by
        show A (φ z v) = φ z (A v)
        exact congrArg (fun f : Module.End ℝ V => f v) (hc z) }
  have hres : Ac.restrictScalars ℝ = A := LinearMap.ext fun _ => rfl
  haveI : Module.Free ℂ V := Module.Free.of_divisionRing ℂ V
  rw [← hres, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

theorem det_pos_of_commute_complexStructure_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (J A : V →ₗ[ℝ] V) (hJ : J * J = -1) (hA : A * J = J * A) (hi : Function.Injective A) :
    0 < LinearMap.det A := by
  have hu : IsUnit A :=
    (Module.End.isUnit_iff A).2 ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hne : LinearMap.det A ≠ 0 := ((LinearMap.isUnit_iff_isUnit_det A).1 hu).ne_zero
  exact lt_of_le_of_ne (det_nonneg_of_commute_complexStructure J A hJ hA) (Ne.symm hne)

end ComplexStructureDeterminant
end MonopoleEquations
