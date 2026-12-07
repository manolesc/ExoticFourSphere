import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.FirstRepOrbitMapNormBound
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace QuaternionicOrbitMapInverse
open FirstRepOrbitMapInjectivity

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem quaternionicOrbitMap_bijective : Function.Bijective (bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne) := QuaternionicRepresentationFacts.firstRepBasePointOrbitMapBijective 1 (Or.inl rfl)

def orbitMapEquiv : (Fin 4 → InfinitesimalGaugeAlgebra 2 2) ≃ₗ[ℝ] RepresentationSpace := LinearEquiv.ofBijective (bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne).toLinearMap quaternionicOrbitMap_bijective

def orbitMapInverse : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2) :=
  LinearMap.toContinuousLinearMap (orbitMapEquiv.symm : RepresentationSpace →ₗ[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2))

theorem orbitMapInverse_apply (φ : RepresentationSpace) : orbitMapInverse φ = orbitMapEquiv.symm φ := rfl

theorem orbitMapInverse_quaternionicOrbitMap (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) : orbitMapInverse (bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne ξ) = ξ := by
  rw [orbitMapInverse_apply]
  exact orbitMapEquiv.symm_apply_apply ξ

theorem quaternionicOrbitMap_orbitMapInverse (φ : RepresentationSpace) : bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne (orbitMapInverse φ) = φ := by
  rw [orbitMapInverse_apply]
  exact orbitMapEquiv.apply_symm_apply φ

theorem orbitMapInverse_eq_of_quaternionicOrbitMap_eq {φ : RepresentationSpace} {ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2} (h : bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne ξ = φ) : orbitMapInverse φ = ξ := by
  rw [← h, orbitMapInverse_quaternionicOrbitMap]

theorem quaternionicOrbitMap_eq_sum (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne ξ = ∑ m, bifundamentalDoubletFirstRep.quaternionMul (quaternionBasis m) (bifundamentalDoubletFirstRep.infinitesimalAction (ξ m) firstRepBasePointAtOne) := by
  simp [QuaternionicRepresentation.quaternionicOrbitMap]

theorem quaternionBasis_zero : quaternionBasis 0 = 1 := by ext <;> simp [quaternionBasis]

def singleRealPart (ξ : InfinitesimalGaugeAlgebra 2 2) : Fin 4 → InfinitesimalGaugeAlgebra 2 2 := ![ξ, 0, 0, 0]

theorem quaternionicOrbitMap_singleRealPart (ξ : InfinitesimalGaugeAlgebra 2 2) : bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne (singleRealPart ξ) = bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne := by
  rw [quaternionicOrbitMap_eq_sum, Fin.sum_univ_four]
  simp [singleRealPart, quaternionBasis_zero, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem quaternionOfCoords_singleRealPart (ξ : InfinitesimalGaugeAlgebra 2 2) (α : GaugeAlgebraBasisIndex 2 2) : quaternionOfCoords (singleRealPart ξ) α = quaternionMk (ξ α) 0 0 0 := by
  ext <;> simp [singleRealPart]

def orbitPairing (ξ ζ : InfinitesimalGaugeAlgebra 2 2) : ℝ :=
  3 * ξ (.inl (0, 0)) * ζ (.inl (0, 0))
    - 2 * (ξ (.inl (0, 0)) * ζ (.inl (1, 0)) + ξ (.inl (1, 0)) * ζ (.inl (0, 0)))
    + 3 * (ξ (.inl (0, 1)) * ζ (.inl (0, 1)) + ξ (.inl (0, 2)) * ζ (.inl (0, 2)))
    + 4 * ξ (.inl (1, 0)) * ζ (.inl (1, 0))
    + 6 * (ξ (.inl (1, 1)) * ζ (.inl (1, 1)) + ξ (.inl (1, 2)) * ζ (.inl (1, 2)))
    + 2 * ξ (.inr 0) * ζ (.inr 0) + ξ (.inr 1) * ζ (.inr 1)

def orbitComplexStructureForm (ξ ζ : InfinitesimalGaugeAlgebra 2 2) : ℝ :=
  -(ξ (.inl (0, 1)) * ζ (.inl (0, 2))) + ξ (.inl (0, 2)) * ζ (.inl (0, 1))
    - 2 * (ξ (.inl (1, 1)) * ζ (.inl (1, 2))) + 2 * (ξ (.inl (1, 2)) * ζ (.inl (1, 1)))

theorem inner_infinitesimalAction_quaternionMul (p : ℍ) (ξ ζ : InfinitesimalGaugeAlgebra 2 2) :
    ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne, bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.infinitesimalAction ζ firstRepBasePointAtOne)⟫ = p.re * orbitPairing ξ ζ + p.imI * orbitComplexStructureForm ξ ζ := by
  rw [← quaternionicOrbitMap_singleRealPart ξ, ← quaternionicOrbitMap_singleRealPart ζ, QuaternionInnerProductSpace.inner_eq_sum]
  have lq : ∀ v : RepresentationSpace, ∀ j, bifundamentalDoubletFirstRep.quaternionMul p v j = p * v j := fun _ _ => rfl
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, lq]
  unfold firstRepBasePointAtOne
  simp only [quaternionicOrbitMap_firstRepBasePoint_inr_zero, quaternionicOrbitMap_firstRepBasePoint_inr_one, quaternionicOrbitMap_firstRepBasePoint_inl_zero_zero, quaternionicOrbitMap_firstRepBasePoint_inl_zero_one, quaternionicOrbitMap_firstRepBasePoint_inl_zero_two, quaternionicOrbitMap_firstRepBasePoint_inl_one_zero, quaternionicOrbitMap_firstRepBasePoint_inl_one_one, quaternionicOrbitMap_firstRepBasePoint_inl_one_two, quaternionOfCoords_singleRealPart]
  have hc := div_sqrt_two_mul_self_of_isSign (σ := 1) (Or.inl rfl)
  unfold orbitPairing orbitComplexStructureForm
  generalize (1 : ℝ) / √2 = c at hc ⊢
  have h2 : c ^ 2 = 1 / 2 := by rw [sq]; exact hc
  simp only [quaternion_inner_eq_coords]
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring_nf
  rw [h2]
  ring

end QuaternionicOrbitMapInverse
end MonopoleEquations
