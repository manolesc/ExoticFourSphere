import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantTubeFunction

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl

theorem groupAction_one_apply (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl

theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a); simpa using this

theorem quaternionMul_mul_apply (a b : ℍ) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.quaternionMul (a * b) v = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]; rfl

theorem quaternionMul_one_apply (v : RepresentationSpace) : bifundamentalDoubletFirstRep.quaternionMul 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl

theorem groupAction_star_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := by
  rw [← groupAction_mul_apply, Unitary.star_mul_self_of_mem hg, groupAction_one_apply]

theorem groupAction_infinitesimalAction_apply {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) = bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hg ξ); simpa using this

theorem infinitesimalAction_quaternionMul_apply (ξ : InfinitesimalGaugeAlgebra 2 2) (a : ℍ) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) := by
  have := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.infinitesimalAction_mul_quaternionMul_comm ξ a); simpa using this

theorem adjointAction_star_adjointAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    InfinitesimalGaugeAlgebra.adjointAction (star g) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = ξ := by
  rw [show InfinitesimalGaugeAlgebra.adjointAction (star g) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = (InfinitesimalGaugeAlgebra.adjointAction (star g) * InfinitesimalGaugeAlgebra.adjointAction g) ξ from rfl, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
    Unitary.star_mul_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

theorem adjointAction_adjointAction_star {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
  rw [show InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = (InfinitesimalGaugeAlgebra.adjointAction g * InfinitesimalGaugeAlgebra.adjointAction (star g)) ξ from rfl, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
    Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

theorem eq_zero_of_infinitesimalAction_basePoint_eq_zero : ∀ ξ, bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne = 0 → ξ = 0 := by
  intro ξ hξ
  have hb := (QuaternionicRepresentationFacts.firstRepBasePointOrbitMapBijective 1 (Or.inl rfl)).1
  have : bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne (fun m => if m = 0 then ξ else 0) = bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne 0 := by
    rw [map_zero]
    simp only [QuaternionicRepresentation.quaternionicOrbitMap, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.flip_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs <;> simp [hξ]
  have := congrFun (hb this) 0
  simpa using this

theorem groupAction_eq_one_of_groupAction_basePoint_eq : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne = firstRepBasePointAtOne → bifundamentalDoubletFirstRep.groupAction g = 1 :=
  QuaternionicRepresentationFacts.firstRepBasePointStabilizerTrivial 1 (Or.inl rfl)

theorem exists_isSliceOfRadius_basePoint [Fact ExistsSliceOfFreeOrbit] : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ → bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ :=
  (Fact.out : ExistsSliceOfFreeOrbit) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepBasePointAtOne bifundamentalDoubletFirstRep_isQuaternionicUnitary eq_zero_of_infinitesimalAction_basePoint_eq_zero groupAction_eq_one_of_groupAction_basePoint_eq

theorem adjointAction_eq_one_and_commute_of_groupAction_eq_one {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (h1 : bifundamentalDoubletFirstRep.groupAction g = 1) :
    InfinitesimalGaugeAlgebra.adjointAction g = 1 ∧ ∀ h, g * h = h * g := by
  obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel _ hg).1 h1
  have hc := ((QuaternionicRepresentationFacts.unitaryCentreAndAdjointKernel 2 2 _ hg).1).2 ⟨![e₁, e₂], ![(e₁ : ℂ), e₁], fun a => by
    fin_cases a <;> simpa, fun b => by fin_cases b <;> rcases h₁ with rfl | rfl <;> simp, rfl⟩
  exact ⟨(QuaternionicRepresentationFacts.unitaryCentreAndAdjointKernel 2 2 _ hg).2.2 hc, hc⟩

theorem firstRepBasePointAtOne_mem_seedOrbit : firstRepBasePointAtOne ∈ seedOrbit := ⟨1, one_mem _, by rw [groupAction_one_apply]⟩

theorem distSeedOrbit_map_le_of_isometry (T : RepresentationSpace →L[ℝ] RepresentationSpace) (hT : ∀ v, ‖T v‖ = ‖v‖) (horb : ∀ x ∈ seedOrbit, T x ∈ seedOrbit) (v : RepresentationSpace) :
    distSeedOrbit (T v) ≤ distSeedOrbit v := by
  have hi : Isometry T := AddMonoidHomClass.isometry_of_norm T hT
  have hsub : T '' seedOrbit ⊆ seedOrbit := by rintro _ ⟨x, hx, rfl⟩; exact horb x hx
  calc distSeedOrbit (T v) ≤ infDist (T v) (T '' seedOrbit) :=
        infDist_le_infDist_of_subset hsub ⟨_, firstRepBasePointAtOne, firstRepBasePointAtOne_mem_seedOrbit, rfl⟩
    _ = distSeedOrbit v := infDist_image hi

theorem groupAction_mem_seedOrbit_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ∀ x ∈ seedOrbit, bifundamentalDoubletFirstRep.groupAction g x ∈ seedOrbit := by
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨g * h, mul_mem hg hh, by rw [groupAction_mul_apply]⟩

theorem distSeedOrbit_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.groupAction g v) = distSeedOrbit v := by
  refine le_antisymm (distSeedOrbit_map_le_of_isometry _ (bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg) (groupAction_mem_seedOrbit_of_mem_unitary hg) v) ?_
  have := distSeedOrbit_map_le_of_isometry _ (bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (Unitary.star_mem hg)) (groupAction_mem_seedOrbit_of_mem_unitary (Unitary.star_mem hg)) (bifundamentalDoubletFirstRep.groupAction g v)
  rwa [groupAction_star_groupAction hg] at this

def IsSliceWitness (δ : ℝ) (v : RepresentationSpace) (g : GaugeAmbientAlgebra 2 2) : Prop :=
  g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction g v - firstRepBasePointAtOne ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.groupAction g v - firstRepBasePointAtOne‖ < δ

open Classical in
def transportedImagUnit (δ : ℝ) (v : RepresentationSpace) : InfinitesimalGaugeAlgebra 2 2 := if h : ∃ g, IsSliceWitness δ v g then InfinitesimalGaugeAlgebra.adjointAction (star h.choose) diagonalImagUnit else 0

theorem distSeedOrbit_eq_norm_of_isSliceWitness {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ) {v : RepresentationSpace} {g : GaugeAmbientAlgebra 2 2} (hw : IsSliceWitness δ v g) :
    distSeedOrbit v = ‖bifundamentalDoubletFirstRep.groupAction g v - firstRepBasePointAtOne‖ := by
  rw [← distSeedOrbit_groupAction hw.1 v]
  have := hS.infDist_orbit_eq_norm _ hw.2.1 hw.2.2
  rwa [add_sub_cancel] at this

theorem exists_isSliceWitness_iff_distSeedOrbit_lt {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ) (v : RepresentationSpace) : (∃ g, IsSliceWitness δ v g) ↔ distSeedOrbit v < δ := by
  constructor
  · rintro ⟨g, hw⟩; rw [distSeedOrbit_eq_norm_of_isSliceWitness hS hw]; exact hw.2.2
  · intro h
    obtain ⟨W, γ, -, hv, -, hγ⟩ := hS.exists_smooth_gauge_into_slice v h
    exact ⟨γ v, hγ v hv⟩

theorem transportedImagUnit_eq_of_isSliceWitness {δ : ℝ} (hS : bifundamentalDoubletFirstRep.IsSliceOfRadius firstRepBasePointAtOne δ) {v : RepresentationSpace} {g : GaugeAmbientAlgebra 2 2} (hw : IsSliceWitness δ v g) :
    transportedImagUnit δ v = InfinitesimalGaugeAlgebra.adjointAction (star g) diagonalImagUnit := by
  have hex : ∃ g, IsSliceWitness δ v g := ⟨g, hw⟩
  rw [transportedImagUnit, dif_pos hex]
  set g' := hex.choose
  have hw' : IsSliceWitness δ v g' := hex.choose_spec
  have e : bifundamentalDoubletFirstRep.groupAction (g * star g') (firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction g' v - firstRepBasePointAtOne)) = firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction g v - firstRepBasePointAtOne) := by
    rw [add_sub_cancel, add_sub_cancel, groupAction_mul_apply, groupAction_star_groupAction hw'.1]
  have hu : g * star g' ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem hw.1 (Unitary.star_mem hw'.1)
  have h1 := (hS.eq_and_groupAction_eq_one_of_mem_slice _ hu _ hw'.2.1 _ hw.2.1 hw'.2.2 hw.2.2 e).2
  have hA := (adjointAction_eq_one_and_commute_of_groupAction_eq_one hu h1).1
  have : star g' = star g * (g * star g') := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem hw.1, one_mul]
  rw [this, InfinitesimalGaugeAlgebra.adjointAction_mul, hA, mul_one]

end EquivariantTubeFunction
end MonopoleEquations
