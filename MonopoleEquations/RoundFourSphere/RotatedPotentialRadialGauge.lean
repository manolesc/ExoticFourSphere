import MonopoleEquations.RoundFourSphere.RotationOneParameterFlow
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeRotation
variable {r s : ℕ}

variable {v : TwoChartConnection r s}
variable [Fact SegmentTransportProperties] [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal]

theorem fieldStrength_pullbackSimilarity_eq [Fact SimilarityPullbackLaws] [Fact TwoFormDecomposition] (hv : v.IsSmoothAntiSelfDual) {q : ℍ} (hq1 : ‖q‖ = 1)
    (hinv : ∀ y, y ≠ 0 → antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) (leftRightMulCLM q 1 y) = antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y)
    {y : RealFourSpace} (hy : y ≠ 0) : fieldStrength Frame.flat (pullbackSimilarity (radialGaugePotentialPullback v) 0 q) y = fieldStrength Frame.flat (radialGaugePotentialPullback v) y := by
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have hz : leftRightMulCLM q 1 y ≠ 0 := leftRightMulCLM_one_apply_ne_zero hq1 hy
  have hmem : quaternionAffineMap 0 q y ∈ ({0}ᶜ : Set RealFourSpace) := by
    show quaternionAffineMap 0 q y ≠ 0
    rw [quaternionAffineMap, zero_add]; exact hz
  obtain ⟨hM, hP⟩ := ((Fact.out : SimilarityPullbackLaws) r s (radialGaugePotentialPullback v) 0 q).2.2.2.1 {0}ᶜ hU (contDiffOn_radialGaugePotentialPullback hv) |>.2.1 y hmem
  have FA := (Fact.out : TwoFormDecomposition)
  have e1 := (FA.eq_selfDual_add_antiSelfDual_of_skew (fieldStrength Frame.flat (pullbackSimilarity (radialGaugePotentialPullback v) 0 q) y)
    (fun i j => QuaternionInversion.fieldStrength_swap _ _ _ i j)).1
  have e2 := (FA.eq_selfDual_add_antiSelfDual_of_skew (fieldStrength Frame.flat (radialGaugePotentialPullback v) y) (fun i j => QuaternionInversion.fieldStrength_swap _ _ _ i j)).1
  rw [e1, e2]
  change selfDualToTwoTensor _ (selfDualFieldStrength Frame.flat (pullbackSimilarity (radialGaugePotentialPullback v) 0 q) y) + antiSelfDualInclusion _ (antiSelfDualFieldStrength Frame.flat (pullbackSimilarity (radialGaugePotentialPullback v) 0 q) y) =
    selfDualToTwoTensor _ (selfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y) + antiSelfDualInclusion _ (antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y)
  rw [hM, hP, quaternionAffineMap, zero_add, hq1, one_pow, one_smul, hinv y hy, selfDualFieldStrength_radialGaugePotentialPullback hv hy, selfDualFieldStrength_radialGaugePotentialPullback hv hz, map_zero]

theorem contDiff_rotatedPotential (hv : v.IsSmoothAntiSelfDual) (q : ℍ) : ContDiff ℝ ∞ (rotatedPotential v q) := by
  have h := ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat univ univ (leftRightMulCLM 1 q) (fun _ => leftRightMulCLM 1 q)
    (radialGaugePotential v) (flat_isSmoothOn isOpen_univ) (flat_isSmoothOn isOpen_univ) (leftRightMulCLM 1 q).contDiff.contDiffOn
    (mapsTo_univ _ _) (fun x _ => by rw [(leftRightMulCLM 1 q).fderiv]; exact comp_flat _ _ _)
    (contDiff_radialGaugePotential hv).contDiffOn).1
  exact contDiffOn_univ.1 h

theorem contract_radialGaugePotential (hv : v.IsSmoothAntiSelfDual) (w : RealFourSpace) : contract w (radialGaugePotential v w) = 0 :=
  ((Fact.out : RadialGaugeExistsUnique) r s v.potentialAtInfinity hv.contDiff_potentialAtInfinity).2.1 w

theorem contract_rotatedPotential (hv : v.IsSmoothAntiSelfDual) (q : ℍ) (w : RealFourSpace) : contract w (rotatedPotential v q w) = 0 := by
  have key : ∀ j, ∑ m, w m * matrixEntry (leftRightMulCLM 1 q) j m = leftRightMulCLM 1 q w j := by
    intro j
    conv_rhs => rw [CurvaturePullback.eq_sum_smul_single w]
    simp [map_sum, map_smul, matrixEntry]
  calc contract w (rotatedPotential v q w) = ∑ j, (∑ m, w m * matrixEntry (leftRightMulCLM 1 q) j m) • radialGaugePotential v (leftRightMulCLM 1 q w) j := by
        simp only [contract, rotatedPotential, pullbackPotential, QuaternionInversion.cotangentTensorMap_id_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = contract (leftRightMulCLM 1 q w) (radialGaugePotential v (leftRightMulCLM 1 q w)) := by simp only [key, contract]
    _ = 0 := contract_radialGaugePotential hv _

theorem fieldStrength_eq_of_fieldStrength_pullback_eq [Fact FieldStrengthPullbackNaturality] {B B' : GaugePotential r s} (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (h : ∀ y, y ≠ 0 → fieldStrength Frame.flat (pullbackPotential B quaternionNegInv (fderiv ℝ quaternionNegInv)) y =
      fieldStrength Frame.flat (pullbackPotential B' quaternionNegInv (fderiv ℝ quaternionNegInv)) y) {w : RealFourSpace} (hw : w ≠ 0) :
    fieldStrength Frame.flat B w = fieldStrength Frame.flat B' w := by
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have dbl : ∀ {C : GaugePotential r s}, ContDiff ℝ ∞ C →
      EqOn (pullbackPotential (pullbackPotential C quaternionNegInv (fderiv ℝ quaternionNegInv)) quaternionNegInv (fderiv ℝ quaternionNegInv)) C {0}ᶜ := fun hC y hy =>
    ((Fact.out : NegInvPullbackIsConformal) r s _ univ isOpen_univ hC.contDiffOn).2.2.2.1 y ⟨trivial, hy⟩
  have pc : ∀ {C : GaugePotential r s}, ContDiff ℝ ∞ C → ∀ i j,
      fieldStrength Frame.flat (pullbackPotential (pullbackPotential C quaternionNegInv (fderiv ℝ quaternionNegInv)) quaternionNegInv (fderiv ℝ quaternionNegInv)) w i j =
      ∑ m, ∑ n, (matrixEntry (fderiv ℝ quaternionNegInv w) m i * matrixEntry (fderiv ℝ quaternionNegInv w) n j) •
        fieldStrength Frame.flat (pullbackPotential C quaternionNegInv (fderiv ℝ quaternionNegInv)) (quaternionNegInv w) m n := fun hC i j =>
    ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat {0}ᶜ {0}ᶜ quaternionNegInv (fderiv ℝ quaternionNegInv) _ (flat_isSmoothOn hU)
      (flat_isSmoothOn hU) QuaternionInversion.contDiffOn_quaternionNegInv (fun x hx => QuaternionInversion.quaternionNegInv_ne_zero hx)
      (fun x _ => comp_flat _ _ _) (contDiffOn_pullbackPotential_quaternionNegInv hC)).2.1 w hw i j
  rw [← fieldStrength_congr Frame.flat hU (dbl hB) hw, ← fieldStrength_congr Frame.flat hU (dbl hB') hw]
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  rw [pc hB, pc hB', h _ (QuaternionInversion.quaternionNegInv_ne_zero hw)]

theorem continuous_fieldStrength [Fact GaugeConnectionIdentities] {C : GaugePotential r s} (hC : ContDiff ℝ ∞ C) :
    Continuous (fieldStrength Frame.flat C) := by
  have h := ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature (flat_isSmoothOn isOpen_univ) hC.contDiffOn).2.1
  exact (contDiffOn_univ.1 h).continuous

theorem rotatedPotential_eq_radialGaugePotential [Fact SimilarityPullbackLaws] [Fact TwoFormDecomposition] [Fact FieldStrengthPullbackNaturality] [Fact GaugeConnectionIdentities] (hv : v.IsSmoothAntiSelfDual) {q : ℍ}
    (hq1 : ‖q‖ = 1)
    (hinv : ∀ y, y ≠ 0 → antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) (leftRightMulCLM q 1 y) = antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y) :
    rotatedPotential v q = radialGaugePotential v := by
  have hfs : ∀ w, w ≠ 0 → fieldStrength Frame.flat (rotatedPotential v q) w = fieldStrength Frame.flat (radialGaugePotential v) w := fun w hw => by
    apply fieldStrength_eq_of_fieldStrength_pullback_eq (contDiff_rotatedPotential hv q) (contDiff_radialGaugePotential hv) _ hw
    intro y hy
    rw [← fieldStrength_congr Frame.flat isOpen_compl_singleton (fun z hz => pullbackSimilarity_eq_pullbackPotential_rotatedPotential hq1 hz) hy]
    exact fieldStrength_pullbackSimilarity_eq hv hq1 hinv hy
  have hall : fieldStrength Frame.flat (rotatedPotential v q) = fieldStrength Frame.flat (radialGaugePotential v) :=
    Continuous.ext_on (dense_compl_singleton 0) (continuous_fieldStrength (contDiff_rotatedPotential hv q)) (continuous_fieldStrength (contDiff_radialGaugePotential hv))
      fun w hw => hfs w hw
  exact (((Fact.out : RadialGaugeExistsUnique) r s (radialGaugePotential v) (contDiff_radialGaugePotential hv)).2.2.1 (rotatedPotential v q) (contDiff_rotatedPotential hv q) (contract_radialGaugePotential hv)
    (contract_rotatedPotential hv q) (fun w => (congrFun hall w).symm)).symm

theorem pullbackSimilarity_radialGaugePotentialPullback_eq_self [Fact SimilarityPullbackLaws] [Fact TwoFormDecomposition] [Fact FieldStrengthPullbackNaturality] [Fact GaugeConnectionIdentities] (hv : v.IsSmoothAntiSelfDual) {q : ℍ}
    (hq1 : ‖q‖ = 1)
    (hinv : ∀ y, y ≠ 0 → antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) (leftRightMulCLM q 1 y) = antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y)
    {y : RealFourSpace} (hy : y ≠ 0) : pullbackSimilarity (radialGaugePotentialPullback v) 0 q y = radialGaugePotentialPullback v y := by
  rw [pullbackSimilarity_eq_pullbackPotential_rotatedPotential hq1 hy, rotatedPotential_eq_radialGaugePotential hv hq1 hinv]
  rfl

end RadialGaugeRotation
end MonopoleEquations
