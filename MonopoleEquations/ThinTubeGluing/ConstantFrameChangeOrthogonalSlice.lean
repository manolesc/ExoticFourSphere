import MonopoleEquations.ThinTubeGluing.QuaternionTorusExponential
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace MomentMapSlice
open PlanarFieldEquations DeckPeriodicTubeSolutions

def constantFrameChange (p : ℍ) (h : GaugeAmbientAlgebra 2 2) : MatterSpace →L[ℝ] MatterSpace := bifundamentalDoubletFirstRep.quaternionMul p * bifundamentalDoubletFirstRep.groupAction h
def orthogonalSlice (s : MatterSpace) : Set MatterSpace := {φ | ∀ ξ : GaugeAlgebra, ⟪infinitesimalRepresentation ξ s, φ⟫ = 0}
theorem seedSlice_eq_orthogonalSlice (y : Fin 4 → ℝ) (x : RealFourSpace) : seedSlice y x = orthogonalSlice (rotatingSeedOfType y x) := rfl
theorem normalSlice_eq_orthogonalSlice : normalSlice = orthogonalSlice basePointSpinor := rfl
theorem firstRepBasePointAtOne_eq_basePointSpinor : firstRepBasePointAtOne = basePointSpinor := rfl
theorem constantFrameChange_apply (p : ℍ) (h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : constantFrameChange p h v = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction h v) := rfl

theorem adjointAction_star_adjointAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction (star g) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = ξ := by
  rw [show InfinitesimalGaugeAlgebra.adjointAction (star g) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = (InfinitesimalGaugeAlgebra.adjointAction (star g) * InfinitesimalGaugeAlgebra.adjointAction g) ξ from rfl, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
    Unitary.star_mul_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
theorem adjointAction_adjointAction_star {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
  rw [show InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = (InfinitesimalGaugeAlgebra.adjointAction g * InfinitesimalGaugeAlgebra.adjointAction (star g)) ξ from rfl, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
    Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
theorem groupAction_infinitesimalAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) = bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hg ξ); simpa using this

section
variable {p : ℍ} {h : GaugeAmbientAlgebra 2 2} (hp : ‖p‖ = 1) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
include hp hh

theorem star_mul_self_eq_one : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
theorem mul_star_self_eq_one : p * star p = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem norm_constantFrameChange (v : MatterSpace) : ‖constantFrameChange p h v‖ = ‖v‖ := by
  rw [constantFrameChange_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, hp, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hh]
theorem constantFrameChange_star_constantFrameChange (v : MatterSpace) : constantFrameChange (star p) (star h) (constantFrameChange p h v) = v := by
  simp only [constantFrameChange_apply]
  rw [groupAction_quaternionMul_apply, ← quaternionMul_mul_apply, star_mul_self_eq_one hp hh, quaternionMul_one_apply, ← groupAction_mul_apply, Unitary.star_mul_self_of_mem hh,
    groupAction_one_apply]
theorem constantFrameChange_constantFrameChange_star (v : MatterSpace) : constantFrameChange p h (constantFrameChange (star p) (star h) v) = v := by
  simp only [constantFrameChange_apply]
  rw [groupAction_quaternionMul_apply, ← quaternionMul_mul_apply, mul_star_self_eq_one hp hh, quaternionMul_one_apply, ← groupAction_mul_apply, Unitary.mul_star_self_of_mem hh,
    groupAction_one_apply]
theorem gaugeAction_constantFrameChange (ξ : GaugeAlgebra) (v : MatterSpace) : infinitesimalRepresentation ξ (constantFrameChange p h v) = constantFrameChange p h (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction (star h) ξ) v) := by
  simp only [constantFrameChange_apply]
  rw [groupAction_infinitesimalAction hh, adjointAction_adjointAction_star hh, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary]
theorem inner_constantFrameChange (v w : MatterSpace) : ⟪constantFrameChange p h v, constantFrameChange p h w⟫ = ⟪v, w⟫ := by
  simp only [constantFrameChange_apply]
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_quaternionMul, hp, one_pow, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hh]
theorem constantFrameChange_mem_orthogonalSlice_iff (s φ : MatterSpace) : constantFrameChange p h φ ∈ orthogonalSlice (constantFrameChange p h s) ↔ φ ∈ orthogonalSlice s := by
  constructor
  · intro H ξ
    have := H (InfinitesimalGaugeAlgebra.adjointAction h ξ)
    rwa [gaugeAction_constantFrameChange hp hh, inner_constantFrameChange hp hh, adjointAction_star_adjointAction hh] at this
  · intro H ξ
    rw [gaugeAction_constantFrameChange hp hh, inner_constantFrameChange hp hh]; exact H _
theorem mem_orthogonalSlice_constantFrameChange_iff (s φ : MatterSpace) : φ ∈ orthogonalSlice (constantFrameChange p h s) ↔ constantFrameChange (star p) (star h) φ ∈ orthogonalSlice s := by
  conv_lhs => rw [← constantFrameChange_constantFrameChange_star hp hh φ]
  exact constantFrameChange_mem_orthogonalSlice_iff hp hh _ _
end

def canonicalQuaternionFrame (x : RealFourSpace) : ℍ := quaternionExpJ (-(Complex.arg (planeComplexCoord x) / 2) / 2)
def canonicalTorusFrame (y : Fin 4 → ℝ) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 := torusFrameChange y (Complex.arg (planeComplexCoord x))
theorem rotatingSeed_eq_constantFrameChange (y : Fin 4 → ℝ) (x : RealFourSpace) : rotatingSeedOfType y x = constantFrameChange (canonicalQuaternionFrame x) (canonicalTorusFrame y x) basePointSpinor := rfl
theorem positiveAction_branchedFrameChange (y : Fin 4 → ℝ) (x : RealFourSpace) : bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) = constantFrameChange (canonicalQuaternionFrame x) (canonicalTorusFrame y x) := rfl
theorem norm_canonicalQuaternionFrame (x : RealFourSpace) : ‖canonicalQuaternionFrame x‖ = 1 := norm_quaternionExpJ _
theorem canonicalTorusFrame_mem_unitary (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (x : RealFourSpace) : canonicalTorusFrame y x ∈ unitary (GaugeAmbientAlgebra 2 2) := torusExp_mem_unitary hA _ _

theorem isUnitaryGauge_iff (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (δ : ℝ) (x : RealFourSpace) (v : MatterSpace) :
    IsUnitaryGaugeOfType y δ x v ↔ v - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖v - rotatingSeedOfType y x‖ < δ := by
  have hp := norm_canonicalQuaternionFrame x
  have hh := canonicalTorusFrame_mem_unitary hA y x
  rw [seedSlice_eq_orthogonalSlice, rotatingSeed_eq_constantFrameChange]
  constructor
  · rintro ⟨φ, hφ, hn, rfl⟩
    rw [positiveAction_branchedFrameChange, firstRepBasePointAtOne_eq_basePointSpinor, map_add, add_sub_cancel_left]
    exact ⟨(constantFrameChange_mem_orthogonalSlice_iff hp hh _ _).2 hφ, by rwa [norm_constantFrameChange hp hh]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨constantFrameChange (star (canonicalQuaternionFrame x)) (star (canonicalTorusFrame y x)) (v - constantFrameChange (canonicalQuaternionFrame x) (canonicalTorusFrame y x) basePointSpinor), (mem_orthogonalSlice_constantFrameChange_iff hp hh _ _).1 h1,
      ?_, ?_⟩
    · rw [norm_constantFrameChange (by rw [norm_star, hp]) (Unitary.star_mem hh)]; exact h2
    · rw [positiveAction_branchedFrameChange, firstRepBasePointAtOne_eq_basePointSpinor, map_add, constantFrameChange_constantFrameChange_star hp hh]; abel

theorem mem_ineffectiveKernel_of_isUnitaryGauge (hA : FrameChangeActionProperties) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (y : Fin 4 → ℝ) {δ : ℝ} (hδ : δ ≤ δ₀)
    (x : RealFourSpace) (v : MatterSpace) (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (h1 : IsUnitaryGaugeOfType y δ x v)
    (h2 : IsUnitaryGaugeOfType y δ x (bifundamentalDoubletFirstRep.groupAction g v)) : g ∈ ineffectiveKernel := by
  have hp := norm_canonicalQuaternionFrame x
  have hh := canonicalTorusFrame_mem_unitary hA y x
  obtain ⟨φ, hφ, hn, hv⟩ := h1
  obtain ⟨φ', hφ', hn', hv'⟩ := h2
  rw [positiveAction_branchedFrameChange] at hv hv'
  set h := canonicalTorusFrame y x
  set p := canonicalQuaternionFrame x
  have hg' : star h * g * h ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hh) hg) hh
  have key : bifundamentalDoubletFirstRep.groupAction (star h * g * h) (firstRepBasePointAtOne + φ) = firstRepBasePointAtOne + φ' := by
    have e1 := congrArg (constantFrameChange (star p) (star h)) hv'
    rw [constantFrameChange_star_constantFrameChange hp hh] at e1
    rw [← e1, hv]
    simp only [constantFrameChange_apply]
    rw [groupAction_quaternionMul_apply, groupAction_quaternionMul_apply, ← quaternionMul_mul_apply, star_mul_self_eq_one hp hh, quaternionMul_one_apply, ← groupAction_mul_apply, ← groupAction_mul_apply, mul_assoc]
  have hk := (hT.eq_of_groupAction_seed_add_eq _ hg' φ hφ φ' hφ' (lt_of_lt_of_le hn hδ) (lt_of_lt_of_le hn' hδ) key).2.1
  refine ⟨hg, ?_⟩
  have : g = h * (star h * g * h) * star h := by
    simp only [← mul_assoc]
    rw [Unitary.mul_star_self_of_mem hh, one_mul, mul_assoc, Unitary.mul_star_self_of_mem hh, mul_one]
  rw [this, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, hk, mul_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_star_self hh]

end MomentMapSlice
end MonopoleEquations
