import MonopoleEquations.ThinTubeGluing.WeightedDecayAwayFromOrigin
import MonopoleEquations.ThinTubeGluing.LinearUnitarizer
import MonopoleEquations.ThinTubeGluing.QuaternionTorusExponential
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffGaugeExtension
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem firstRepBasePointAtOne_eq_basePointSpinor : firstRepBasePointAtOne = basePointSpinor := rfl

def basePoint : RealFourSpace := complexEmbedding 1

theorem complexCoord_basePoint : planeComplexCoord basePoint = 1 := by
  apply Complex.ext <;> simp [basePoint, planeComplexCoord, complexEmbedding]

theorem rotatingSeed_basePoint (y : Fin 4 → ℝ) : rotatingSeedOfType y basePoint = firstRepBasePointAtOne := by
  rw [MomentMapSlice.rotatingSeed_eq_apply_arg_complexCoord, complexCoord_basePoint, Complex.arg_one]
  simp only [MomentMapSlice.rotatingSeed, MomentMapSlice.torusFrameChange, MomentMapSlice.torusExp_zero, zero_div, neg_zero, MomentMapSlice.quaternionExpJ_zero,
    MomentMapSlice.groupAction_one_apply, MomentMapSlice.quaternionMul_one_apply]
  rfl

theorem seedSlice_basePoint (y : Fin 4 → ℝ) : seedSlice y basePoint = normalSlice := by
  ext φ; simp only [seedSlice, normalSlice, rotatingSeed_basePoint]

theorem negationLift_mem_unitary [Fact FrameChangeActionProperties] : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  have hA := (Fact.out : FrameChangeActionProperties)
  rw [hA.2.2.2.2.2.2.1]
  exact hA.2.2.2.2.1 _ _ (MomentMapSlice.imaginaryUnitGauge_mem_unitary hA)

theorem positiveAction_negationLift_firstRepBasePointAtOne [Fact FrameChangeActionProperties] : bifundamentalDoubletFirstRep.positiveAction negationLift firstRepBasePointAtOne = firstRepBasePointAtOne := MomentMapSlice.positiveAction_negationLift_basePointSpinor (Fact.out : FrameChangeActionProperties)

theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl

theorem groupAction_conj_positiveAction_negationLift [Fact FrameChangeActionProperties] (M : GaugeAmbientAlgebra 2 2) (u : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * M * star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.positiveAction negationLift u) = bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction M u) := by
  have hn := MomentMapSlice.imaginaryUnitGauge_mem_unitary (Fact.out : FrameChangeActionProperties)
  rw [LinearUnitarizer.positiveAction_apply, LinearUnitarizer.positiveAction_apply, show negationLift.2.2 = imaginaryUnitGauge from rfl, MomentMapSlice.groupAction_quaternionMul_apply,
    ← MomentMapSlice.groupAction_mul_apply, mul_assoc (imaginaryUnitGauge * M), Unitary.star_mul_self_of_mem hn, mul_one, MomentMapSlice.groupAction_mul_apply]

def radialRetraction (δ : ℝ) (w : MatterSpace) : MatterSpace :=
  Real.smoothTransition (((δ / 2) ^ 2 - ‖w‖ ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2)) • w

theorem contDiff_radialRetraction (δ : ℝ) : ContDiff ℝ ∞ (radialRetraction δ) := by
  have h1 : ContDiff ℝ ∞ (fun w : MatterSpace => ((δ / 2) ^ 2 - ‖w‖ ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2)) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _
  exact (Real.smoothTransition.contDiff.comp h1).smul contDiff_id

theorem norm_radialRetraction_lt {δ : ℝ} (hδ : 0 < δ) (w : MatterSpace) : ‖radialRetraction δ w‖ < δ := by
  unfold radialRetraction
  have hd : 0 < (δ / 2) ^ 2 - (δ / 4) ^ 2 := by nlinarith
  by_cases hw : ‖w‖ ≤ δ / 2
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)
      _ < δ := by linarith
  · replace hw := not_le.1 hw
    have : ((δ / 2) ^ 2 - ‖w‖ ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hd.le
      nlinarith
    rw [Real.smoothTransition.zero_of_nonpos this, zero_smul, norm_zero]; exact hδ

theorem radialRetraction_eq_self_of_norm_le {δ : ℝ} (hδ : 0 < δ) {w : MatterSpace} (hw : ‖w‖ ≤ δ / 4) : radialRetraction δ w = w := by
  unfold radialRetraction
  have hd : 0 < (δ / 2) ^ 2 - (δ / 4) ^ 2 := by nlinarith
  have : 1 ≤ ((δ / 2) ^ 2 - ‖w‖ ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2) := by
    rw [le_div_iff₀ hd]
    have := norm_nonneg w
    nlinarith
  rw [Real.smoothTransition.one_of_one_le this, one_smul]

theorem radialRetraction_positiveAction_negationLift [Fact FrameChangeActionProperties] (δ : ℝ) (w : MatterSpace) : radialRetraction δ (bifundamentalDoubletFirstRep.positiveAction negationLift w) = bifundamentalDoubletFirstRep.positiveAction negationLift (radialRetraction δ w) := by
  unfold radialRetraction
  rw [LinearUnitarizer.norm_positiveAction bifundamentalDoubletFirstRep_isQuaternionicUnitary negationLift_mem_unitary, map_smul]

structure SliceUnitariserData (Z : MatterSpace → GaugeAlgebra) (δ K : ℝ) : Prop where
  pos : 0 < δ ∧ 0 < K
  contDiff : ContDiff ℝ ∞ Z
  map_zero : Z 0 = 0
  map_act_eq_ad : ∀ w, Z (bifundamentalDoubletFirstRep.positiveAction negationLift w) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (Z w)
  act_sub_mem_slice_and_norm_le : ∀ w, ‖w‖ ≤ δ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Z w)) (firstRepBasePointAtOne + w) - firstRepBasePointAtOne ∈ normalSlice ∧
    ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Z w)) (firstRepBasePointAtOne + w) - firstRepBasePointAtOne‖ ≤ K * ‖w‖

theorem exists_sliceUnitariserData [Fact RotatingSeedSliceProperties] [Fact NormalizedOneAddIsGaugeChart] [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) :
    ∃ (Z : MatterSpace → GaugeAlgebra) (δ K : ℝ), SliceUnitariserData Z δ K := by
  obtain ⟨δ₁, hδ₁, K, hK, hU⟩ := (Fact.out : RotatingSeedSliceProperties)
  obtain ⟨-, -, -, -, -, -, Xi, Ze, -, hZe, hP⟩ := hU y hy
  have hn := MomentMapSlice.imaginaryUnitGauge_mem_unitary (Fact.out : FrameChangeActionProperties)
  have hP0 : ∀ w : MatterSpace, ‖w‖ < δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (basePoint, w))) (firstRepBasePointAtOne + w) - firstRepBasePointAtOne ∈ normalSlice ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (basePoint, w))) (firstRepBasePointAtOne + w) - firstRepBasePointAtOne‖ ≤ K * ‖w‖ ∧ ‖Ze (basePoint, w)‖ ≤ K * ‖w‖ ∧
      ∀ η : GaugeAlgebra, ‖η‖ ≤ K * δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (firstRepBasePointAtOne + w) - firstRepBasePointAtOne ∈ normalSlice → η = Ze (basePoint, w) := by
    intro w hw
    have := hP basePoint w (by rw [complexCoord_basePoint]; exact one_ne_zero) hw
    rw [rotatingSeed_basePoint, seedSlice_basePoint] at this
    exact this.2
  refine ⟨fun w => Ze (basePoint, radialRetraction δ₁ w), δ₁ / 4, K, ⟨by positivity, hK⟩, ?_, ?_, ?_, ?_⟩
  · exact hZe.comp_contDiff (contDiff_const.prodMk (contDiff_radialRetraction δ₁))
      (fun w => ⟨by show planeComplexCoord basePoint ≠ 0; rw [complexCoord_basePoint]; exact one_ne_zero, mem_ball_zero_iff.2 (norm_radialRetraction_lt hδ₁ w)⟩)
  · have h0 : radialRetraction δ₁ 0 = 0 := by simp [radialRetraction]
    have := (hP0 0 (by rw [norm_zero]; exact hδ₁)).2.2.1
    simp only [norm_zero, mul_zero] at this
    simp only [h0]; exact norm_le_zero_iff.1 this
  · intro w
    show Ze (basePoint, radialRetraction δ₁ (bifundamentalDoubletFirstRep.positiveAction negationLift w)) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (Ze (basePoint, radialRetraction δ₁ w))
    rw [radialRetraction_positiveAction_negationLift]
    set v := radialRetraction δ₁ w
    have hv : ‖v‖ < δ₁ := norm_radialRetraction_lt hδ₁ w
    have hv' : ‖bifundamentalDoubletFirstRep.positiveAction negationLift v‖ < δ₁ := by rw [LinearUnitarizer.norm_positiveAction bifundamentalDoubletFirstRep_isQuaternionicUnitary negationLift_mem_unitary]; exact hv
    obtain ⟨hs, -, hb, -⟩ := hP0 v hv
    refine ((hP0 _ hv').2.2.2 (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (Ze (basePoint, v))) ?_ ?_).symm
    · rw [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hn]
      exact hb.trans (mul_le_mul_of_nonneg_left hv.le hK.le)
    · rw [(Fact.out : NormalizedOneAddIsGaugeChart).2.2.2.2 imaginaryUnitGauge hn, show firstRepBasePointAtOne + bifundamentalDoubletFirstRep.positiveAction negationLift v = bifundamentalDoubletFirstRep.positiveAction negationLift (firstRepBasePointAtOne + v) by
        rw [map_add, positiveAction_negationLift_firstRepBasePointAtOne], groupAction_conj_positiveAction_negationLift]
      rw [show bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (basePoint, v))) (firstRepBasePointAtOne + v)) - firstRepBasePointAtOne =
        bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (basePoint, v))) (firstRepBasePointAtOne + v) - firstRepBasePointAtOne) by rw [map_sub, positiveAction_negationLift_firstRepBasePointAtOne]]
      have h2 := (LinearUnitarizer.isSlice_positiveAction_iff bifundamentalDoubletFirstRep_isQuaternionicUnitary negationLift_mem_unitary firstRepBasePointAtOne _).2 hs
      rw [positiveAction_negationLift_firstRepBasePointAtOne] at h2
      exact h2
  · intro w hw
    have hw' : ‖w‖ < δ₁ := by linarith
    simp only [radialRetraction_eq_self_of_norm_le hδ₁ hw]
    exact ⟨(hP0 w hw').1, (hP0 w hw').2.1⟩

end CutoffGaugeExtension
end MonopoleEquations
