import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace UnitaryDeviationRemoval

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem groupAction_star_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := by
  rw [← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self hg]; rfl

theorem groupAction_groupAction_star {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction (star g) v) = v := by
  rw [← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_star_self hg]; rfl

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl

theorem groupAction_quaternionMul_comm (g : GaugeAmbientAlgebra 2 2) (p : ℍ) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul p v) = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) := by
  rw [← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul]; rfl

open Classical in
def sliceUnitary (δ₀ : ℝ) (v : RepresentationSpace) : GaugeAmbientAlgebra 2 2 :=
  if h : ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ φ ∈ normalSlice, ‖φ‖ < δ₀ ∧ v = bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ) then h.choose else 1

def orbitProjection (δ₀ : ℝ) (v : RepresentationSpace) : RepresentationSpace := bifundamentalDoubletFirstRep.groupAction (sliceUnitary δ₀ v) firstRepBasePointAtOne

variable {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2}

theorem exists_slice_decomposition_of_distSeedOrbit_lt (hT : OrbitTubularNeighborhood δ₀ n) {v : RepresentationSpace} (hv : distSeedOrbit v < δ₀) :
    ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ φ ∈ normalSlice, ‖φ‖ < δ₀ ∧ v = bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ) := by
  obtain ⟨W, γ, -, hW, -, h⟩ := hT.exists_smooth_local_slice_gauge v hv
  obtain ⟨hu, hs, hn⟩ := h v hW
  refine ⟨star (γ v), Unitary.star_mem hu, _, hs, hn, ?_⟩
  rw [add_sub_cancel, groupAction_star_groupAction hu]

theorem sliceUnitary_spec_of_exists {v : RepresentationSpace} (h : ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ φ ∈ normalSlice, ‖φ‖ < δ₀ ∧ v = bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ)) :
    sliceUnitary δ₀ v ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ ∃ φ ∈ normalSlice, ‖φ‖ < δ₀ ∧ v = bifundamentalDoubletFirstRep.groupAction (sliceUnitary δ₀ v) (firstRepBasePointAtOne + φ) := by
  have e : sliceUnitary δ₀ v = h.choose := by simp only [sliceUnitary, dif_pos h]
  rw [e]; exact h.choose_spec

theorem slice_decomposition_unique (hT : OrbitTubularNeighborhood δ₀ n) {g g' : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hg' : g' ∈ unitary (GaugeAmbientAlgebra 2 2))
    {φ φ' : RepresentationSpace} (hφ : φ ∈ normalSlice) (hφ' : φ' ∈ normalSlice) (hn : ‖φ‖ < δ₀) (hn' : ‖φ'‖ < δ₀)
    (h : bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ) = bifundamentalDoubletFirstRep.groupAction g' (firstRepBasePointAtOne + φ')) :
    φ' = φ ∧ bifundamentalDoubletFirstRep.groupAction (star g' * g) = 1 ∧ InfinitesimalGaugeAlgebra.adjointAction (star g' * g) = 1 ∧ ∀ k, star g' * g * k = k * (star g' * g) := by
  have hu : star g' * g ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ (Unitary.star_mem hg') hg
  have e : bifundamentalDoubletFirstRep.groupAction (star g' * g) (firstRepBasePointAtOne + φ) = firstRepBasePointAtOne + φ' := by
    rw [groupAction_mul_apply, h, groupAction_star_groupAction hg']
  exact hT.eq_of_groupAction_seed_add_eq _ hu φ hφ φ' hφ' hn hn' e

theorem groupAction_eq_of_groupAction_star_mul_eq_one {g g' : GaugeAmbientAlgebra 2 2} (hg' : g' ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : bifundamentalDoubletFirstRep.groupAction (star g' * g) = 1) :
    bifundamentalDoubletFirstRep.groupAction g = bifundamentalDoubletFirstRep.groupAction g' := by
  have : bifundamentalDoubletFirstRep.groupAction g = bifundamentalDoubletFirstRep.groupAction g' * bifundamentalDoubletFirstRep.groupAction (star g' * g) := by
    rw [← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, ← mul_assoc, Unitary.mul_star_self_of_mem hg', one_mul]
  rw [this, h, mul_one]

theorem adjointAction_eq_of_adjointAction_star_mul_eq_one {g g' : GaugeAmbientAlgebra 2 2} (hg' : g' ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : InfinitesimalGaugeAlgebra.adjointAction (star g' * g) = 1) :
    InfinitesimalGaugeAlgebra.adjointAction g = InfinitesimalGaugeAlgebra.adjointAction g' := by
  have : InfinitesimalGaugeAlgebra.adjointAction g = InfinitesimalGaugeAlgebra.adjointAction g' * InfinitesimalGaugeAlgebra.adjointAction (star g' * g) := by
    rw [← InfinitesimalGaugeAlgebra.adjointAction_mul, ← mul_assoc, Unitary.mul_star_self_of_mem hg', one_mul]
  rw [this, h, mul_one]

theorem orbitProjection_groupAction_add_slice (hT : OrbitTubularNeighborhood δ₀ n) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) {φ : RepresentationSpace} (hφ : φ ∈ normalSlice)
    (hn : ‖φ‖ < δ₀) : orbitProjection δ₀ (bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ)) = bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne ∧
      InfinitesimalGaugeAlgebra.adjointAction (sliceUnitary δ₀ (bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ))) = InfinitesimalGaugeAlgebra.adjointAction g ∧ sliceUnitary δ₀ (bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ)) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨hu, φ', hφ', hn', e⟩ := sliceUnitary_spec_of_exists (δ₀ := δ₀) (v := bifundamentalDoubletFirstRep.groupAction g (firstRepBasePointAtOne + φ)) ⟨g, hg, φ, hφ, hn, rfl⟩
  obtain ⟨-, h1, h2, -⟩ := slice_decomposition_unique hT hg hu hφ hφ' hn hn' e
  refine ⟨?_, (adjointAction_eq_of_adjointAction_star_mul_eq_one hu h2).symm, hu⟩
  simp only [orbitProjection]
  exact congrArg (fun L => L firstRepBasePointAtOne) (groupAction_eq_of_groupAction_star_mul_eq_one hu h1).symm

theorem sliceUnitary_spec (hT : OrbitTubularNeighborhood δ₀ n) {v : RepresentationSpace} (hv : distSeedOrbit v < δ₀) :
    sliceUnitary δ₀ v ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ ∃ φ ∈ normalSlice, ‖φ‖ < δ₀ ∧ ‖φ‖ = distSeedOrbit v ∧ v = bifundamentalDoubletFirstRep.groupAction (sliceUnitary δ₀ v) (firstRepBasePointAtOne + φ) := by
  obtain ⟨hu, φ, hφ, hn, e⟩ := sliceUnitary_spec_of_exists (exists_slice_decomposition_of_distSeedOrbit_lt hT hv)
  refine ⟨hu, φ, hφ, hn, ?_, e⟩
  rw [e, (hT.distSeedOrbit_invariant _).1 _ hu, (hT.apply_seed_add_of_mem_normalSlice φ hφ hn).2]

theorem orbitProjection_groupAction (hT : OrbitTubularNeighborhood δ₀ n) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {v : RepresentationSpace} (hv : distSeedOrbit v < δ₀) :
    orbitProjection δ₀ (bifundamentalDoubletFirstRep.groupAction h v) = bifundamentalDoubletFirstRep.groupAction h (orbitProjection δ₀ v) := by
  obtain ⟨hu, φ, hφ, hn, -, e⟩ := sliceUnitary_spec hT hv
  have hhu : h * sliceUnitary δ₀ v ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ hh hu
  conv_lhs => rw [e, ← groupAction_mul_apply]
  rw [(orbitProjection_groupAction_add_slice hT hhu hφ hn).1, groupAction_mul_apply]
  rfl

def diagonalGaugePart (p : ℍ) : GaugeAmbientAlgebra 2 2 := (![p, p], 1)

theorem star_mul_self_and_mul_star_self_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem norm_fst_eq_one_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : ‖k.1‖ = 1 := by
  have h := congrArg Prod.fst (Unitary.star_mul_self_of_mem hk)
  simp only [Prod.fst_mul, Prod.fst_star, Prod.fst_one] at h
  rw [Quaternion.star_mul_self] at h
  have h2 : Quaternion.normSq k.1 = 1 := by have := congrArg QuaternionAlgebra.re h; simpa using this
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  nlinarith [norm_nonneg k.1]

theorem diagonalGaugePart_mem_unitary {p : ℍ} (hp : ‖p‖ = 1) : diagonalGaugePart p ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨h1, h2⟩ := star_mul_self_and_mul_star_self_eq_one hp
  rw [Unitary.mem_iff]
  refine ⟨Prod.ext (funext fun i => ?_) (funext fun i => ?_), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩ <;>
    fin_cases i <;> simp [diagonalGaugePart, h1, h2]

theorem quaternionMul_groupAction_diagonalGaugePart (hT : OrbitTubularNeighborhood δ₀ n) {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) (g : GaugeAmbientAlgebra 2 2) {φ : RepresentationSpace}
    (hφ : φ ∈ normalSlice) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart p * g) (firstRepBasePointAtOne + φ)) =
      bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart p * g * star (diagonalGaugePart p)) (firstRepBasePointAtOne + bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart p) φ)) ∧
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart p) φ) ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart p) φ)‖ = ‖φ‖ := by
  obtain ⟨h1, -, -, h4⟩ := hT.diagonal_fixes_seed_and_slice p hp hN
  have hu := diagonalGaugePart_mem_unitary hp
  refine ⟨?_, h4 φ hφ, ?_⟩
  · have e1 : firstRepBasePointAtOne + bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart p) φ) = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart p) (firstRepBasePointAtOne + φ)) := by
      rw [map_add, map_add]
      exact congrArg (· + _) h1.symm
    rw [e1, groupAction_quaternionMul_comm, ← groupAction_mul_apply, mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]
  · rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, hp, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hu]

theorem distSeedOrbit_groupAction (hT : OrbitTubularNeighborhood δ₀ n) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.groupAction g v) = distSeedOrbit v :=
  (hT.distSeedOrbit_invariant v).1 g hg

theorem orbitProjection_quaternionMul (hT : OrbitTubularNeighborhood δ₀ n) {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) {v : RepresentationSpace} (hv : distSeedOrbit v < δ₀) :
    orbitProjection δ₀ (bifundamentalDoubletFirstRep.quaternionMul p v) = bifundamentalDoubletFirstRep.quaternionMul p (orbitProjection δ₀ v) := by
  obtain ⟨hu, φ, hφ, hn, -, e⟩ := sliceUnitary_spec hT hv
  have hd := diagonalGaugePart_mem_unitary hp
  set g' := star (diagonalGaugePart p) * sliceUnitary δ₀ v
  have hg' : diagonalGaugePart p * g' = sliceUnitary δ₀ v := by
    simp only [g', ← mul_assoc, Unitary.mul_star_self_of_mem hd, one_mul]
  have hg'u : g' ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ (Unitary.star_mem hd) hu
  have hmu : diagonalGaugePart p * g' * star (diagonalGaugePart p) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hd hg'u) (Unitary.star_mem hd)
  obtain ⟨m1, m2, m3⟩ := quaternionMul_groupAction_diagonalGaugePart hT hp hN g' hφ
  obtain ⟨n1, -, -⟩ := quaternionMul_groupAction_diagonalGaugePart hT hp hN g' (φ := 0) (by intro ξ; simp)
  simp only [add_zero, map_zero] at n1
  have e2 : orbitProjection δ₀ v = bifundamentalDoubletFirstRep.groupAction (sliceUnitary δ₀ v) firstRepBasePointAtOne := by
    conv_lhs => rw [e]
    exact (orbitProjection_groupAction_add_slice hT hu hφ hn).1
  conv_lhs => rw [e, ← hg', m1]
  rw [(orbitProjection_groupAction_add_slice hT hmu m2 (m3 ▸ hn)).1, e2, ← hg', n1]

end UnitaryDeviationRemoval
end MonopoleEquations
