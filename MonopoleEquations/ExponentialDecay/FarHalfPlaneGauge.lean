import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
import MonopoleEquations.RadialAndCylinderGauges.LocalSliceData
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace FarHalfPlaneGauge
open PlanarFieldEquations SliceGaugeCoveringLift

def openHalfPlane (R : ℝ) (w : ℂ) : Set ℂ := {z | R < ⟪w, z⟫}

theorem isOpen_openHalfPlane (R : ℝ) (w : ℂ) : IsOpen (openHalfPlane R w) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

theorem convex_openHalfPlane (R : ℝ) (w : ℂ) : Convex ℝ (openHalfPlane R w) :=
  convex_halfSpace_gt (f := fun z : ℂ => ⟪w, z⟫)
    ⟨fun _ _ => inner_add_right _ _ _, fun _ _ => real_inner_smul_right _ _ _⟩ R

theorem lt_norm_of_mem_openHalfPlane {R : ℝ} {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ} (hz : z ∈ openHalfPlane R w) : R < ‖z‖ :=
  lt_of_lt_of_le hz ((real_inner_le_norm w z).trans (by rw [hw, one_mul]))

theorem openHalfPlane_subset_openExterior {R : ℝ} {w : ℂ} (hw : ‖w‖ = 1) : openHalfPlane R w ⊆ openExterior R := fun _ hz => lt_norm_of_mem_openHalfPlane hw hz

theorem openHalfPlane_subset_of_le {R L : ℝ} (h : R ≤ L) (w : ℂ) : openHalfPlane L w ⊆ openHalfPlane R w := fun _ hz => lt_of_le_of_lt h hz

theorem smul_mem_openHalfPlane {R t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (ht : R < t) : t • w ∈ openHalfPlane R w := by
  show R < ⟪w, t • w⟫
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw]; simpa using ht

theorem openHalfPlane_nonempty {R : ℝ} {w : ℂ} (hw : ‖w‖ = 1) : (openHalfPlane R w).Nonempty :=
  ⟨(R + 1) • w, smul_mem_openHalfPlane hw (by linarith)⟩

def direction (z : ℂ) : ℂ := (‖z‖⁻¹ : ℝ) • z

theorem norm_direction {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

theorem mem_openHalfPlane_direction {R : ℝ} {z : ℂ} (hR : 0 ≤ R) (hz : R < ‖z‖) : z ∈ openHalfPlane R (direction z) := by
  show R < ⟪direction z, z⟫
  have h0 : 0 < ‖z‖ := lt_of_le_of_lt hR hz
  rw [direction, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ h0.ne',
    one_mul]
  exact hz

theorem exists_mem_openHalfPlane_inter_of_mem {R : ℝ} (L : ℝ) (hR : 0 < R) {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) {z : ℂ}
    (hz : z ∈ openHalfPlane R w) (hz' : z ∈ openHalfPlane R w') : ∃ y, y ∈ openHalfPlane L w ∧ y ∈ openHalfPlane L w' := by
  have h1 : R < ⟪w, z⟫ := hz
  have h2 : R < ⟪w', z⟫ := hz'
  have hu : 0 < ⟪w + w', z⟫ := by rw [inner_add_left]; linarith
  have hu0 : w + w' ≠ 0 := by
    rintro h; rw [h, inner_zero_left] at hu; exact lt_irrefl _ hu
  have hn : ‖w + w'‖ ^ 2 = 2 * (1 + ⟪w, w'⟫) := by
    rw [norm_add_sq_real, hw, hw']; ring
  have ha : 0 < 1 + ⟪w, w'⟫ := by
    have : 0 < ‖w + w'‖ ^ 2 := by positivity
    linarith
  have e1 : ⟪w, w + w'⟫ = 1 + ⟪w, w'⟫ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hw]; ring
  have e2 : ⟪w', w + w'⟫ = 1 + ⟪w, w'⟫ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hw', real_inner_comm]; ring
  refine ⟨((|L| + 1) / (1 + ⟪w, w'⟫)) • (w + w'), ?_, ?_⟩ <;>
  · show L < ⟪_, _⟫
    rw [real_inner_smul_right]
    first | rw [e1] | rw [e2]
    rw [div_mul_cancel₀ _ ha.ne']
    linarith [le_abs_self L]

theorem eq_of_mem_unitaryActionKernel_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S) {f : ℂ → GaugeAmbientAlgebra 2 2} (hf : ContinuousOn f S)
    (hG : ∀ z ∈ S, f z ∈ unitaryActionKernel) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : f x = f y :=
  hS.constant_of_mapsTo unitaryActionKernel_finite.isDiscrete hf hG hx hy

theorem star_mem_unitaryActionKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ unitaryActionKernel) : star γ ∈ unitaryActionKernel := by
  refine ⟨Unitary.star_mem h.1, ?_⟩
  have e := bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul (star γ) γ
  rw [Unitary.star_mul_self_of_mem h.1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, h.2, mul_one] at e
  exact e.symm

theorem eq_of_mul_star_eq_one {a b : GaugeAmbientAlgebra 2 2} (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : a * star b = 1) : a = b := by
  calc a = a * (star b * b) := by rw [Unitary.star_mul_self_of_mem hb, mul_one]
    _ = (a * star b) * b := by rw [mul_assoc]
    _ = b := by rw [h, one_mul]

theorem groupAction_quaternionMul (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a); simpa using this

theorem positiveAction_negationLift (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift v = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v) := rfl

theorem norm_quaternionMul_groupAction {n : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction n v)‖ = ‖v‖ := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_imaginaryUnits, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hn]

theorem inner_quaternionMul_groupAction {n : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (v w : MatterSpace) :
    ⟪bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction n v), bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction n w)⟫ = ⟪v, w⟫ := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_quaternionMul, norm_imaginaryUnits, one_pow, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hn]

theorem inSlice_positiveAction_negationLift [Fact FrameChangeActionProperties] {M : ℝ} {v : MatterSpace} (h : InSlice M v) : InSlice M (bifundamentalDoubletFirstRep.positiveAction negationLift v) := by
  obtain ⟨-, -, -, -, -, -, -, -, hn, -, -, -, -, -, -, -, -, hfix, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hsub : bifundamentalDoubletFirstRep.positiveAction negationLift v - basePointSpinor = bifundamentalDoubletFirstRep.positiveAction negationLift (v - basePointSpinor) := by rw [map_sub, hfix]
  refine ⟨?_, fun ξ => ?_⟩
  · rw [hsub, positiveAction_negationLift, norm_quaternionMul_groupAction hn]; exact h.1
  · have hr : infinitesimalRepresentation ξ basePointSpinor = bifundamentalDoubletFirstRep.positiveAction negationLift (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) basePointSpinor) := by
      have e1 : bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) basePointSpinor) = bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor) := by
        have := congrArg (fun F => F basePointSpinor) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hn (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ))
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [this, show InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) = (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge * InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge)) ξ from rfl,
          ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hn, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
      conv_lhs => rw [← hfix]
      rw [positiveAction_negationLift, positiveAction_negationLift, e1, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary]
    rw [hsub, hr, positiveAction_negationLift, positiveAction_negationLift, inner_quaternionMul_groupAction hn]; exact h.2 _

end FarHalfPlaneGauge
end MonopoleEquations
