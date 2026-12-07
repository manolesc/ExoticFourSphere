import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
import MonopoleEquations.APrioriEstimates.ConformalStructureData
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations

def firstRepCouplings : GaugeFactor 2 2 → ℝ := doubletCouplings 1 3
def diagonalImagUnit : InfinitesimalGaugeAlgebra 2 2 := InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0))
def firstRepBasePointAtOne : RepresentationSpace := firstRepBasePoint 1
def seedOrbit : Set RepresentationSpace := {v | ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), v = bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne}
def normalSlice : Set RepresentationSpace := {φ | ∀ ξ, ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne, φ⟫ = 0}
def distSeedOrbit (v : RepresentationSpace) : ℝ := infDist v seedOrbit

structure OrbitTubularNeighborhood (δ₀ : ℝ) (n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2) : Prop where
  radius_pos_and_le : 0 < δ₀ ∧ δ₀ ≤ 1 / 10
  contDiff : ContDiff ℝ ∞ n
  hasCompactSupport : HasCompactSupport n
  norm_le_two : ∀ v, ‖n v‖ ≤ 2
  eq_zero_of_two_mul_le_distSeedOrbit : ∀ v, 2 * δ₀ ≤ distSeedOrbit v → n v = 0
  apply_groupAction : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, n (bifundamentalDoubletFirstRep.groupAction g v) = InfinitesimalGaugeAlgebra.adjointAction g (n v)
  apply_quaternionMul : ∀ p : ℍ, ‖p‖ = 1 → NormalizesImagI p → ∀ v, n (bifundamentalDoubletFirstRep.quaternionMul p v) = conjImMatrix p 0 0 • n v
  apply_bifundamentalSumConj : ∀ v, n (bifundamentalSumConj v) = InfinitesimalGaugeAlgebra.conjFactorDifferential 0 (n v)
  distSeedOrbit_invariant : ∀ v, (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), distSeedOrbit (bifundamentalDoubletFirstRep.groupAction g v) = distSeedOrbit v) ∧ distSeedOrbit (bifundamentalSumConj v) = distSeedOrbit v ∧
    ∀ p : ℍ, ‖p‖ = 1 → NormalizesImagI p → distSeedOrbit (bifundamentalDoubletFirstRep.quaternionMul p v) = distSeedOrbit v
  diagonal_fixes_seed_and_slice : ∀ p : ℍ, ‖p‖ = 1 → NormalizesImagI p → bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) firstRepBasePointAtOne) = firstRepBasePointAtOne ∧
    InfinitesimalGaugeAlgebra.adjointAction (![p, p], 1) diagonalImagUnit = conjImMatrix p 0 0 • diagonalImagUnit ∧ (conjImMatrix p 0 0 = 1 ∨ conjImMatrix p 0 0 = -1) ∧
    ∀ φ ∈ normalSlice, bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) φ) ∈ normalSlice
  apply_seed_add_of_mem_normalSlice : ∀ φ ∈ normalSlice, ‖φ‖ < δ₀ → n (firstRepBasePointAtOne + φ) = diagonalImagUnit ∧ distSeedOrbit (firstRepBasePointAtOne + φ) = ‖φ‖
  exists_smooth_local_slice_gauge : ∀ v₀, distSeedOrbit v₀ < δ₀ → ∃ (W : Set RepresentationSpace) (γ : RepresentationSpace → GaugeAmbientAlgebra 2 2), IsOpen W ∧ v₀ ∈ W ∧ ContDiffOn ℝ ∞ γ W ∧
    ∀ v ∈ W, γ v ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne‖ < δ₀
  eq_of_groupAction_seed_add_eq : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ φ ∈ normalSlice, ∀ φ' ∈ normalSlice, ‖φ‖ < δ₀ → ‖φ'‖ < δ₀ →
    bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ) = firstRepBasePointAtOne + φ' → φ' = φ ∧ bifundamentalDoubletFirstRep.groupAction g = 1 ∧ InfinitesimalGaugeAlgebra.adjointAction g = 1 ∧ ∀ h, g * h = h * g
def ExistsOrbitTubularNeighborhood : Prop := ∀ δ > 0, ∃ δ₀ n, δ₀ ≤ δ ∧ OrbitTubularNeighborhood δ₀ n

structure SeedCoordinates (η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)) (A : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2) (m : ℝ) : Prop where
  constant_pos : 0 < m
  leftInverse_quaternionicOrbitMap : ∀ ξ, η (bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne ξ) = ξ
  rightInverse_quaternionicOrbitMap : ∀ φ, bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne (η φ) = φ
  reducedConnection_seed_eq_zero : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) firstRepBasePointAtOne + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit firstRepBasePointAtOne = 0
  apply_quaternionMul_eq_sum : ∀ (p : ℍ) φ k, η (bifundamentalDoubletFirstRep.quaternionMul p φ) k = ∑ l, quaternionCoords (p * quaternionBasis l) k • η φ l
  reducedConnection_apply_eq_bracket_add_commutator : ∀ φ k, η (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) φ + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit φ) k =
    InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (η φ k) + ∑ l, quaternionCoords (imaginaryUnits 0 * quaternionBasis l - quaternionBasis l * imaginaryUnits 0) k • η φ l
  mem_normalSlice_iff : ∀ φ, φ ∈ normalSlice ↔ η φ 0 = A (η φ 1)
  reducedConnection_mem_normalSlice : ∀ φ ∈ normalSlice, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) φ + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit φ ∈ normalSlice
  map_bracket_diagonalImagUnit_comm : ∀ ξ, A (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit ξ) = InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (A ξ)
  sum_inner_polarizedMomentMap_eq_norm_sq : ∀ φ ∈ normalSlice, ∑ a : Fin 3, ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne φ, η φ a.succ⟫ = ‖φ‖ ^ 2
  sq_norm_first_le_polarizedMomentMap : ∀ φ ∈ normalSlice, ∀ y : ℝ, |y| ≤ 11 / 10 → m * ‖η φ 1‖ ^ 2 ≤
    2 * ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne φ, η φ 1⟫ + y * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings⁻¹ (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (η φ 0)), η φ 1⟫
  sq_norm_second_third_le_polarizedMomentMap : ∀ φ, m * (‖η φ 2‖ ^ 2 + ‖η φ 3‖ ^ 2) ≤
    ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ, η φ 2⟫ + ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ, η φ 3⟫
  sq_norm_le_sum_inner_polarizedMomentMap : ∀ φ ∈ normalSlice, m * ‖φ‖ ^ 2 ≤ ∑ a, ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne φ), bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne φ⟫
  apply_sum_symbol_infinitesimalAction_eq : ∀ (a : Fin 4 → InfinitesimalGaugeAlgebra 2 2) k, η (∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)) k =
    ∑ i, quaternionCoords (star (quaternionBasis i)) k • a i
  norm_le_symbol_sum_of_near_seed : ∀ (a : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) v, ‖v - firstRepBasePointAtOne‖ ≤ m →
    m * ‖a‖ ≤ ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v)‖ ∧ ∀ i, m * ‖a i‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖
def ExistsSeedCoordinates : Prop := ∃ η A m, SeedCoordinates η A m

def NearSeedOrbitOfAlmostParallel : Prop := ∀ δ > 0, ∃ η > 0, ∀ v : RepresentationSpace, doubletFirstDefect 1 3 v ≤ η → |‖v‖ ^ 2 - 3| ≤ η →
  (∀ k : Fin 3, ‖bifundamentalDoubletFirstRep.quaternionMul (unitSelfDualI k • imaginaryUnits 0) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v k)) v‖ ≤ η) → distSeedOrbit v < δ

def seedOrbitPolynomial (v : RepresentationSpace) : ℝ := doubletFirstDefect 1 3 v + (‖v‖ ^ 2 - 3) ^ 2 + (‖bifundamentalDoubletFirstRep.momentMap v 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap v 2‖ ^ 2)
def SeedOrbitPolynomialBound : Prop := (∃ K > 0, ∀ v, distSeedOrbit v ^ 2 ≤ K * seedOrbitPolynomial v) ∧ Continuous seedOrbitPolynomial ∧ (∀ v, 0 ≤ seedOrbitPolynomial v) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, seedOrbitPolynomial (bifundamentalDoubletFirstRep.groupAction g v) = seedOrbitPolynomial v) ∧
  ∀ p : ℍ, ‖p‖ = 1 → NormalizesImagI p → ∀ v, seedOrbitPolynomial (bifundamentalDoubletFirstRep.quaternionMul p v) = seedOrbitPolynomial v

end MonopoleEquations
