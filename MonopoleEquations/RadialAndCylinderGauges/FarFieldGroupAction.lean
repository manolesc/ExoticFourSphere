import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderFarField
open PlanarFieldEquations

theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := by
  rfl

theorem positiveAction_one_one_eq_groupAction (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  simp [QuaternionicRepresentation.positiveAction, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]

theorem nearBasePointOrbit_groupAction {δ : ℝ} {v : MatterSpace} {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : NearBasePointOrbit δ v) :
    NearBasePointOrbit δ (bifundamentalDoubletFirstRep.groupAction g v) := by
  obtain ⟨g', hg', hl⟩ := h
  refine ⟨g * g', Submonoid.mul_mem _ hg hg', ?_⟩
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul, ContinuousLinearMap.mul_apply, ← map_sub, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_groupAction hg]
  exact hl

theorem nearBasePointOrbit_of_groupAction {δ : ℝ} {v : MatterSpace} {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h : NearBasePointOrbit δ (bifundamentalDoubletFirstRep.groupAction g v)) : NearBasePointOrbit δ v := by
  have := nearBasePointOrbit_groupAction (Unitary.star_mem hg) h
  rwa [← ContinuousLinearMap.mul_apply, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_star_mul_self hg, ContinuousLinearMap.one_apply] at this

theorem norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  have h1 : Quaternion.normSq (quaternionExpJ α) = 1 := by
    rw [Quaternion.normSq_def']; simp [quaternionExpJ]
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg (quaternionExpJ α)]

theorem exp_neg_pi_mul_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem groupAction_star_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (x : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g x) = x := by
  rw [← ContinuousLinearMap.mul_apply, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_star_mul_self hg, ContinuousLinearMap.one_apply]

theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (x : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a x) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g x) := by
  have := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L x) (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_commute_quaternionMul g a)
  simpa using this

theorem groupAction_mul_apply (g g' : GaugeAmbientAlgebra 2 2) (x : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * g') x = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction g' x) := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul]; rfl

theorem inSlice_mono {a b : ℝ} {v : MatterSpace} (h : InSlice a v) (hab : a ≤ b) : InSlice b v := ⟨h.1.trans hab, h.2⟩

theorem norm_imaginaryUnits_one : ‖imaginaryUnits 1‖ = 1 := by
  have h1 : Quaternion.normSq (imaginaryUnits 1) = 1 := by
    rw [Quaternion.normSq_def']; simp [imaginaryUnits]
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg (imaginaryUnits 1)]

theorem positiveAction_negationLift_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift v = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v) := rfl

theorem inSlice_positiveAction_negationLift [Fact FrameChangeActionProperties] {ε : ℝ} {v : MatterSpace} (h : InSlice ε v) : InSlice ε (bifundamentalDoubletFirstRep.positiveAction negationLift v) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -, -, -, -, -, -, -, -, hz0, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hV := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hsub : bifundamentalDoubletFirstRep.positiveAction negationLift v - basePointSpinor = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (v - basePointSpinor)) := by
    conv_lhs => rw [← hz0]
    rw [positiveAction_negationLift_apply, positiveAction_negationLift_apply, ← map_sub, ← map_sub]
  refine ⟨?_, fun ξ => ?_⟩
  · rw [hsub, hV.norm_quaternionMul, norm_imaginaryUnits_one, one_mul, hV.norm_groupAction hnG]; exact h.1
  · have e1 : infinitesimalRepresentation ξ (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor) = bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) basePointSpinor) := by
      have := congrArg (fun L => L (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor)) (hV.groupAction_mul_infinitesimalAction (Unitary.star_mem hnG) ξ)
      simp only [ContinuousLinearMap.mul_apply] at this
      have e2 : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor) = basePointSpinor := by
        rw [← ContinuousLinearMap.mul_apply, hV.groupAction_star_mul_self hnG, ContinuousLinearMap.one_apply]
      rw [e2] at this
      rw [← this]
      have h5 := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L (infinitesimalRepresentation ξ (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor))) (hV.groupAction_mul_star_self hnG)
      simpa using h5.symm
    have e3 : infinitesimalRepresentation ξ basePointSpinor = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) basePointSpinor)) := by
      conv_lhs => rw [← hz0]
      rw [positiveAction_negationLift_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply hV, e1]
    rw [hsub, e3, hV.inner_quaternionMul_quaternionMul, norm_imaginaryUnits_one, hV.inner_groupAction_groupAction hnG, h.2]; simp

theorem imaginaryUnitGauge_conj_eq [Fact FrameChangeActionProperties] [Fact ActionKernelProperties] (X : GaugeAmbientAlgebra 2 2) : imaginaryUnitGauge * X * star imaginaryUnitGauge * star imaginaryUnitGauge = star imaginaryUnitGauge * X := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -⟩ := (Fact.out : FrameChangeActionProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc, -⟩ := (Fact.out : ActionKernelProperties)
  have h1 : star imaginaryUnitGauge * imaginaryUnitGauge = 1 := Unitary.star_mul_self_of_mem hnG
  have h2 : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := Unitary.mul_star_self_of_mem hnG
  calc imaginaryUnitGauge * X * star imaginaryUnitGauge * star imaginaryUnitGauge = (star imaginaryUnitGauge * imaginaryUnitGauge) * (imaginaryUnitGauge * X) * star imaginaryUnitGauge * star imaginaryUnitGauge := by rw [h1, one_mul]
    _ = star imaginaryUnitGauge * (imaginaryUnitGauge * imaginaryUnitGauge * X) * (star imaginaryUnitGauge * star imaginaryUnitGauge) := by simp only [mul_assoc]
    _ = star imaginaryUnitGauge * (X * (imaginaryUnitGauge * imaginaryUnitGauge)) * (star imaginaryUnitGauge * star imaginaryUnitGauge) := by rw [hc X]
    _ = star imaginaryUnitGauge * X * (imaginaryUnitGauge * (imaginaryUnitGauge * star imaginaryUnitGauge) * star imaginaryUnitGauge) := by simp only [mul_assoc]
    _ = star imaginaryUnitGauge * X := by rw [h2, mul_one, h2, mul_one]

end CylinderFarField
end MonopoleEquations
