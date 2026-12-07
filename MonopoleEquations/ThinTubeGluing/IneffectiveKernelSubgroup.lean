import MonopoleEquations.ThinTubeGluing.OrbitProjectionInFrame
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.ThinTubeGluing.ContDiffUniformEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval

theorem ineffectiveKernel_structure [Fact CoverCoordinateDeckProperties] : ineffectiveKernel.Finite ∧ 1 ∈ ineffectiveKernel ∧ ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧
    InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧ (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧
    (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y :=
  (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem mem_unitary_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : γ ∈ unitary (GaugeAmbientAlgebra 2 2) := h.1
theorem groupAction_eq_self_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction γ v = v := by rw [h.2]; rfl
theorem one_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] : (1 : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel := ineffectiveKernel_structure.2.1
theorem star_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : star γ ∈ ineffectiveKernel := (ineffectiveKernel_structure.2.2 γ h).1
theorem mul_comm_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (g : GaugeAmbientAlgebra 2 2) : γ * g = g * γ :=
  (ineffectiveKernel_structure.2.2 γ h).2.1 g
theorem mul_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) : γ * γ' ∈ ineffectiveKernel :=
  ((ineffectiveKernel_structure.2.2 γ h).2.2.2.2.1 γ' h').1
theorem eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two [Fact CoverCoordinateDeckProperties] {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) (hd : ‖γ - γ'‖ < 2) : γ = γ' :=
  ((ineffectiveKernel_structure.2.2 γ h).2.2.2.2.1 γ' h').2 hd
theorem adjointAction_eq_one_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : InfinitesimalGaugeAlgebra.adjointAction γ = 1 := (ineffectiveKernel_structure.2.2 γ h).2.2.1

def IneffectiveKernelSubtype : Type := {γ : GaugeAmbientAlgebra 2 2 // γ ∈ ineffectiveKernel}

instance instGroupIneffectiveKernelSubtype [Fact CoverCoordinateDeckProperties] : Group IneffectiveKernelSubtype where
  mul a b := ⟨a.1 * b.1, mul_mem_ineffectiveKernel a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, one_mem_ineffectiveKernel⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv a := ⟨star a.1, star_mem_ineffectiveKernel a.2⟩
  inv_mul_cancel a := Subtype.ext (Unitary.star_mul_self_of_mem (mem_unitary_of_mem_ineffectiveKernel a.2))

theorem IneffectiveKernelSubtype.mul_val [Fact CoverCoordinateDeckProperties] (a b : IneffectiveKernelSubtype) : (a * b).1 = a.1 * b.1 := rfl
theorem IneffectiveKernelSubtype.one_val [Fact CoverCoordinateDeckProperties] : (1 : IneffectiveKernelSubtype).1 = 1 := rfl
theorem IneffectiveKernelSubtype.inv_val [Fact CoverCoordinateDeckProperties] (a : IneffectiveKernelSubtype) : (a⁻¹).1 = star a.1 := rfl

theorem eq_of_continuous_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → GaugeAmbientAlgebra 2 2}
    (hf : Continuous f) (hG : ∀ p, f p ∈ ineffectiveKernel) (p q : X) : f p = f q := by
  have hl : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have : ∀ᶠ y in 𝓝 x, f y ∈ ball (f x) 2 := hf.continuousAt (ball_mem_nhds _ (by norm_num))
    filter_upwards [this] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    exact eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two (hG y) (hG x) hy
  exact hl.apply_eq_of_preconnectedSpace p q

theorem bifundamentalDoubletFirstRep_groupAction_one (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl
theorem quaternionExpJ_add (a b : ℝ) : quaternionExpJ (a + b) = quaternionExpJ a * quaternionExpJ b := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add] <;> ring
theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ]
theorem star_quaternionExpJ (a : ℝ) : star (quaternionExpJ a) = quaternionExpJ (-a) := by
  ext <;> simp [quaternionExpJ]
theorem star_quaternionExpJ_mul_self (a : ℝ) : star (quaternionExpJ a) * quaternionExpJ a = 1 := by
  rw [star_quaternionExpJ, ← quaternionExpJ_add, neg_add_cancel, quaternionExpJ_zero]

theorem torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.1 y θ

theorem norm_quaternionExpJ (a : ℝ) : ‖quaternionExpJ a‖ = 1 := by
  have h := star_quaternionExpJ_mul_self a
  have h2 : Quaternion.normSq (quaternionExpJ a) = 1 := by
    rw [Quaternion.star_mul_self] at h; have := congrArg QuaternionAlgebra.re h; simpa using this
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  nlinarith [norm_nonneg (quaternionExpJ a)]

section
variable {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2}

theorem orbitProjectionInFrame_eq_rotatingSeed_of_isUnitaryGauge [Fact FrameChangeActionProperties] (hT : OrbitTubularNeighborhood δ₀ n) {y : Fin 4 → ℝ} {x : RealFourSpace} {v : MatterSpace} {δ : ℝ} (hδ : δ ≤ δ₀)
    (hv : IsUnitaryGaugeOfType y δ x v) : orbitProjectionInFrame δ₀ x v = rotatingSeedOfType y x := by
  obtain ⟨φ, hφ, hn, rfl⟩ := hv
  have hk : branchedFrameChange y (planeComplexCoord x) ∈ unitary (SpinGaugeMonoid 2 2) :=
    (Fact.out : FrameChangeActionProperties).2.2.2.2.1 _ _ (torusExp_mem_unitary _ _)
  have hN : NormalizesImagI (star (spinFrameChange (planeComplexCoord x)).1 * (branchedFrameChange y (planeComplexCoord x)).1) := by
    have : star (spinFrameChange (planeComplexCoord x)).1 * (branchedFrameChange y (planeComplexCoord x)).1 = 1 := star_quaternionExpJ_mul_self _
    rw [this]; exact Or.inl ⟨by simp, by simp⟩
  have hn' : ‖φ‖ < δ₀ := hn.trans_le hδ
  have hv : distSeedOrbit (firstRepBasePointAtOne + φ) < δ₀ := by rw [(hT.apply_seed_add_of_mem_normalSlice φ hφ hn').2]; exact hn'
  rw [orbitProjectionInFrame_positiveAction hT x hk hN hv]
  have e := (orbitProjection_groupAction_add_slice hT (one_mem (unitary (GaugeAmbientAlgebra 2 2))) hφ hn').1
  simp only [bifundamentalDoubletFirstRep_groupAction_one] at e
  rw [e]; rfl

end

end UnitarizingGaugeMap
end MonopoleEquations
