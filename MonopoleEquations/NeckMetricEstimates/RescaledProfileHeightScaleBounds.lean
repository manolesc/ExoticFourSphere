import MonopoleEquations.NeckMetricEstimates.ProfileDifferenceDerivBounds
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds
open BubbleGluing

def heightCutoff (i : JetBoundData) (t : ℝ × ℝ) : ℝ := smoothStep (i.heightScale * t.1 / (i.bubblingData.kappa * i.bubblingData.gluing.depth) - 1)
def profileRemainderExpanded (i : JetBoundData) (t : ℝ × ℝ) : ℝ := regularizedLogSincProfile (i.bubblingData.fullWidth⁻¹ * (i.heightScale * t.1)) - regularizedLogSincProfile (i.bubblingData.fullWidth⁻¹ * i.bubblingData.constants.lengthOffset) +
  (regularizedLogSincProfile (i.bubblingData.fullWidth⁻¹ * ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2)) - regularizedLogSincProfile (i.bubblingData.fullWidth⁻¹ * i.bubblingData.constants.lengthOffset)) +
  (logSincProfile (1 - i.bubblingData.fullWidth⁻¹ * (i.heightScale * t.1 + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset))) - logSincProfile (1 - i.bubblingData.fullWidth⁻¹ * i.bubblingData.constants.lengthOffset))
def rescaledProfile (i : JetBoundData) (t : ℝ × ℝ) : ℝ :=
  i.bubblingData.potentialPerturbation i.parameter (i.heightScale * t.1, (i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset) + 2 * Real.log i.heightScale - 2 * Real.log i.bubblingData.constants.lengthOffset

theorem rescaledProfile_eq (i : JetBoundData) (t : ℝ × ℝ) (h1 : 0 < t.1) :
    rescaledProfile i t = -2 * Real.log t.1 + (1 - heightCutoff i t) * profileRemainderExpanded i t + heightCutoff i t * profileRemainderOfScaledArgs i t - scaledProfileIncrement i t := by
  have hA := (bounds_of_numericalHypotheses i.numericalHypotheses).1
  have ha : 0 < i.heightScale := by linarith [i.two_lt_heightScale]
  unfold rescaledProfile BubblingData.potentialPerturbation BubblingData.interpolatedPotential BubbleGluing.modelPotential BubbleGluing.selfInteractionTerm BubbleGluing.farInteractionTerm profileRemainderExpanded profileRemainderOfScaledArgs scaledProfileIncrement heightCutoff heightDivWidth shiftedDepthDivWidth offsetDivWidth heightAddDepthDivWidth widthOfRescaledDepth
  dsimp only
  have e1 : i.bubblingData.constants.lengthOffset + (i.heightScale * t.1 - i.bubblingData.constants.lengthOffset) = i.heightScale * t.1 := by ring
  have e2 : i.bubblingData.constants.lengthOffset + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset) = (i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 := by ring
  have e3 : i.bubblingData.constants.lengthOffset + (i.heightScale * t.1 - i.bubblingData.constants.lengthOffset + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset)) =
      i.heightScale * t.1 + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset) := by ring
  have l1 : Real.log (i.heightScale * t.1 / i.bubblingData.constants.lengthOffset) = Real.log i.heightScale + Real.log t.1 - Real.log i.bubblingData.constants.lengthOffset := by
    rw [Real.log_div (by positivity) (by linarith), Real.log_mul ha.ne' h1.ne']
  rw [e1, e2, e3, l1]; ring

theorem hasUniformDerivBounds_restrict_subtype {P : JetBoundDataWithNonemptySet → Prop} {k : ℕ} {g : JetBoundDataWithNonemptySet → ℝ × ℝ → ℝ} (h : HasUniformDerivBounds k nonemptyAdmissibleSet 1 g) :
    HasUniformDerivBounds k (fun j : {j : JetBoundDataWithNonemptySet // P j} => nonemptyAdmissibleSet j.1) 1 (fun j => g j.1) := HasUniformDerivBounds.reindex Subtype.val h

theorem hasUniformDerivBounds_neg_two_mul_log {P : JetBoundDataWithNonemptySet → Prop} (k : ℕ) :
    HasUniformDerivBounds k (fun j : {j : JetBoundDataWithNonemptySet // P j} => nonemptyAdmissibleSet j.1) 1 (fun _ t => -2 * Real.log t.1) := by
  have h := HasUniformDerivBounds.smul (fun _ : {j : JetBoundDataWithNonemptySet // P j} => (-2 : ℝ)) (hasUniformDerivBounds_restrict_subtype (P := P) (hasUniformDerivBounds_log_fst k))
  exact hasUniformDerivBounds_congr (hasUniformDerivBounds_one_of_le h 2 (by norm_num) (fun _ => by norm_num)) (fun _ _ => by simp [smul_eq_mul])

abbrev SmallHeightScaleData := {j : JetBoundDataWithNonemptySet // j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)}
abbrev LargeHeightScaleData := {j : JetBoundDataWithNonemptySet // ¬ j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)}

theorem abs_le_two_of_mem_admissibleSet_coe : ∀ j : SmallHeightScaleData, ∀ t ∈ nonemptyAdmissibleSet j.1, |t.1| ≤ 2 ∧ |t.2| ≤ 2 := fun j => abs_le_two_of_mem_admissibleSet j.1

theorem kappa_mul_depth_pos_and_le (i : JetBoundData) : 0 < i.bubblingData.kappa * i.bubblingData.gluing.depth ∧ i.bubblingData.kappa * i.bubblingData.gluing.depth ≤ i.bubblingData.gluing.depth / 10 ^ 6 := by
  obtain ⟨-, hk, hk6, -, -, hL, -⟩ := bounds_of_numericalHypotheses i.numericalHypotheses
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_right hk6 (by linarith : (0 : ℝ) ≤ i.bubblingData.gluing.depth); linarith

theorem hasUniformDerivBounds_heightCutoff (k : ℕ) : HasUniformDerivBounds k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) 1 (fun j t => heightCutoff j.1.1 t) := by
  have hl := hasUniformDerivBounds_affine k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) abs_le_two_of_mem_admissibleSet_coe (fun j => j.1.1.heightScale / (j.1.1.bubblingData.kappa * j.1.1.bubblingData.gluing.depth))
    (fun _ => 0) (fun _ => -1) 8 (by norm_num) (fun j => by
      obtain ⟨hkL, -⟩ := kappa_mul_depth_pos_and_le j.1.1
      have ha := j.1.1.two_lt_heightScale
      refine ⟨abs_le.2 ⟨?_, ?_⟩, by norm_num, by norm_num⟩
      · have : 0 ≤ j.1.1.heightScale / (j.1.1.bubblingData.kappa * j.1.1.bubblingData.gluing.depth) := by positivity
        linarith
      · rw [div_le_iff₀ hkL]; exact j.2)
    (fun (j : SmallHeightScaleData) t => j.1.1.heightScale * t.1 / (j.1.1.bubblingData.kappa * j.1.1.bubblingData.gluing.depth) - 1) (fun j t => by ring)
  refine hasUniformDerivBounds_comp (Icc (-1) 11) univ isCompact_Icc isOpen_univ (subset_univ _) smoothStep
    (fun y _ => Real.smoothTransition.contDiffAt) _ hl (fun j t ht => ?_)
  obtain ⟨a1, a2, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  obtain ⟨hkL, -⟩ := kappa_mul_depth_pos_and_le j.1.1
  have ha := j.1.1.two_lt_heightScale
  have h8 := j.2
  have hpos : 0 ≤ j.1.1.heightScale * t.1 / (j.1.1.bubblingData.kappa * j.1.1.bubblingData.gluing.depth) := by
    apply div_nonneg _ hkL.le; nlinarith
  have hle : j.1.1.heightScale * t.1 / (j.1.1.bubblingData.kappa * j.1.1.bubblingData.gluing.depth) ≤ 12 := by
    rw [div_le_iff₀ hkL]; nlinarith
  exact ⟨by linarith, by linarith⟩

theorem hasUniformDerivBounds_profileRemainder [Fact ProfileFunctionProperties] (k : ℕ) : HasUniformDerivBounds k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) 1 (fun j t => profileRemainderExpanded j.1.1 t) := by
  obtain ⟨C, hC1, hC⟩ := exists_bound_coeff_div_width
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have z : |(0 : ℝ)| ≤ C := by simpa using hC0
  have cb : ∀ j : SmallHeightScaleData, 0 ≤ j.1.1.heightScale / j.1.1.bubblingData.fullWidth ∧ j.1.1.heightScale / j.1.1.bubblingData.fullWidth ≤ 1 ∧
      0 ≤ (j.1.1.bubblingData.constants.lengthOffset + j.1.1.depthOffset) / j.1.1.bubblingData.fullWidth ∧ 0 ≤ j.1.1.bubblingData.constants.lengthOffset / j.1.1.bubblingData.fullWidth := fun j => by
    have hM := fullWidth_pos j.1.1.numericalHypotheses
    have hA := (bounds_of_numericalHypotheses j.1.1.numericalHypotheses).1
    have ha := j.1.1.two_lt_heightScale; have hb := j.1.1.depthOffset_nonneg
    obtain ⟨hkL, hkL'⟩ := kappa_mul_depth_pos_and_le j.1.1
    have hML : j.1.1.bubblingData.fullWidth = 2 * j.1.1.bubblingData.gluing.depth + 2 * j.1.1.bubblingData.constants.lengthOffset := rfl
    refine ⟨by positivity, ?_, by positivity, by positivity⟩
    rw [div_le_iff₀ hM, hML]; have := j.2; linarith
  have ba := fun j : SmallHeightScaleData => abs_le.2 ⟨by linarith [(cb j).1], (cb j).2.1.trans hC1⟩
  have bb := fun j : SmallHeightScaleData => abs_le.2 ⟨by linarith [(cb j).2.2.1], (hC j.1).2.2.2.1.trans hC1⟩
  have bc := fun j : SmallHeightScaleData => abs_le.2 ⟨by linarith [(cb j).2.2.2], (hC j.1).2.2.2.2.trans hC1⟩
  have Z1 := hasUniformDerivBounds_affine k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) abs_le_two_of_mem_admissibleSet_coe (fun j => j.1.1.heightScale / j.1.1.bubblingData.fullWidth) (fun _ => 0) (fun _ => 0)
    C hC0 (fun j => ⟨ba j, z, z⟩) (fun (j : SmallHeightScaleData) t => j.1.1.bubblingData.fullWidth⁻¹ * (j.1.1.heightScale * t.1)) (fun j t => by ring)
  have Z2 := hasUniformDerivBounds_affine k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) abs_le_two_of_mem_admissibleSet_coe (fun _ => 0) (fun j => (j.1.1.bubblingData.constants.lengthOffset + j.1.1.depthOffset) / j.1.1.bubblingData.fullWidth)
    (fun _ => 0) C hC0 (fun j => ⟨z, bb j, z⟩)
    (fun (j : SmallHeightScaleData) t => j.1.1.bubblingData.fullWidth⁻¹ * ((j.1.1.bubblingData.constants.lengthOffset + j.1.1.depthOffset) * t.2)) (fun j t => by ring)
  have Z3 := hasUniformDerivBounds_affine k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) abs_le_two_of_mem_admissibleSet_coe (fun _ => 0) (fun _ => 0) (fun j => j.1.1.bubblingData.constants.lengthOffset / j.1.1.bubblingData.fullWidth)
    C hC0 (fun j => ⟨z, z, bc j⟩) (fun (j : SmallHeightScaleData) _ => j.1.1.bubblingData.fullWidth⁻¹ * j.1.1.bubblingData.constants.lengthOffset) (fun j t => by ring)
  have Z4 := hasUniformDerivBounds_affine k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) abs_le_two_of_mem_admissibleSet_coe (fun j => j.1.1.heightScale / j.1.1.bubblingData.fullWidth)
    (fun j => (j.1.1.bubblingData.constants.lengthOffset + j.1.1.depthOffset) / j.1.1.bubblingData.fullWidth) (fun j => -(j.1.1.bubblingData.constants.lengthOffset / j.1.1.bubblingData.fullWidth)) C hC0
    (fun j => ⟨ba j, bb j, by rw [abs_neg]; exact bc j⟩)
    (fun (j : SmallHeightScaleData) t => j.1.1.bubblingData.fullWidth⁻¹ * (j.1.1.heightScale * t.1 + ((j.1.1.bubblingData.constants.lengthOffset + j.1.1.depthOffset) * t.2 - j.1.1.bubblingData.constants.lengthOffset)))
    (fun j t => by ring)
  have mm : ∀ j : SmallHeightScaleData, ∀ t ∈ nonemptyAdmissibleSet j.1,
      j.1.1.bubblingData.fullWidth⁻¹ * (j.1.1.heightScale * t.1) ∈ Icc 0 (3 / 4) ∧
      j.1.1.bubblingData.fullWidth⁻¹ * ((j.1.1.bubblingData.constants.lengthOffset + j.1.1.depthOffset) * t.2) ∈ Icc 0 (3 / 4) ∧
      j.1.1.bubblingData.fullWidth⁻¹ * j.1.1.bubblingData.constants.lengthOffset ∈ Icc 0 (3 / 4) ∧
      j.1.1.bubblingData.fullWidth⁻¹ * (j.1.1.heightScale * t.1 + ((j.1.1.bubblingData.constants.lengthOffset + j.1.1.depthOffset) * t.2 - j.1.1.bubblingData.constants.lengthOffset)) ∈ Icc 0 (3 / 4) := by
    intro j t ht
    obtain ⟨a1, a2, -⟩ := bounds_of_mem_admissibleRescaledSet ht
    obtain ⟨r1, r2, r3, r4⟩ := rescaled_bounds_of_mem_admissibleRescaledSet ht
    obtain ⟨hA, -, -, -, -, hL, -⟩ := bounds_of_numericalHypotheses j.1.1.numericalHypotheses
    obtain ⟨hkL, hkL'⟩ := kappa_mul_depth_pos_and_le j.1.1
    have hML : j.1.1.bubblingData.fullWidth = 2 * j.1.1.bubblingData.gluing.depth + 2 * j.1.1.bubblingData.constants.lengthOffset := rfl
    have hMp := fullWidth_pos j.1.1.numericalHypotheses
    have h8 := j.2
    have ha := j.1.1.two_lt_heightScale
    have hat : j.1.1.heightScale * t.1 ≤ 12 * (j.1.1.bubblingData.kappa * j.1.1.bubblingData.gluing.depth) := by nlinarith
    exact ⟨inv_mul_mem_Icc hMp (by linarith) (by rw [hML]; linarith),
      inv_mul_mem_Icc hMp (by linarith) (by rw [hML]; linarith),
      inv_mul_mem_Icc hMp (by linarith) (by rw [hML]; linarith),
      inv_mul_mem_Icc hMp (by linarith) (by rw [hML]; linarith)⟩
  have R1' := hasUniformDerivBounds_regularizedLogSincProfile_comp _ Z1 (fun j t ht => (mm j t ht).1)
  have R2' := hasUniformDerivBounds_regularizedLogSincProfile_comp _ Z2 (fun j t ht => (mm j t ht).2.1)
  have R3' := hasUniformDerivBounds_regularizedLogSincProfile_comp _ Z3 (fun j t ht => (mm j t ht).2.2.1)
  have K4 := hasUniformDerivBounds_logSincProfile_one_sub_comp _ Z4 (fun j t ht => (mm j t ht).2.2.2)
  have K3 := hasUniformDerivBounds_logSincProfile_one_sub_comp _ Z3 (fun j t ht => (mm j t ht).2.2.1)
  exact hasUniformDerivBounds_congr (((R1'.sub R3').add (R2'.sub R3')).add (K4.sub K3)) (fun j t => rfl)

theorem hasUniformDerivBounds_rescaledProfile_smallHeightScale [Fact ProfileFunctionProperties] (k : ℕ) : HasUniformDerivBounds k (fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) 1 (fun j t => rescaledProfile j.1.1 t) := by
  have T0 := hasUniformDerivBounds_neg_two_mul_log (P := fun j : JetBoundDataWithNonemptySet => j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)) k
  have one := hasUniformDerivBounds_const (k := k) (S := fun j : SmallHeightScaleData => nonemptyAdmissibleSet j.1) (fun _ => (1 : ℝ)) 1 (fun _ => by norm_num)
  have hs := hasUniformDerivBounds_heightCutoff k
  have G1 := ((T0.add (hasUniformDerivBounds_mul (one.sub hs) (hasUniformDerivBounds_profileRemainder k))).add
    (hasUniformDerivBounds_mul hs (hasUniformDerivBounds_restrict_subtype (P := fun j : JetBoundDataWithNonemptySet => j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)) (hasUniformDerivBounds_profileDifference k)))).sub
    (hasUniformDerivBounds_restrict_subtype (P := fun j : JetBoundDataWithNonemptySet => j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)) (hasUniformDerivBounds_profileCorrection k))
  refine hasUniformDerivBounds_congr_eventuallyEq G1 (fun j t ht => ?_)
  obtain ⟨a1, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show (0 : ℝ) < t.1 by linarith)] with s hs
  exact rescaledProfile_eq _ _ hs

theorem hasUniformDerivBounds_rescaledProfile_largeHeightScale [Fact ProfileFunctionProperties] (k : ℕ) : HasUniformDerivBounds k (fun j : LargeHeightScaleData => nonemptyAdmissibleSet j.1) 1 (fun j t => rescaledProfile j.1.1 t) := by
  have T0 := hasUniformDerivBounds_neg_two_mul_log (P := fun j : JetBoundDataWithNonemptySet => ¬ j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)) k
  have G2 := (T0.add (hasUniformDerivBounds_restrict_subtype (P := fun j : JetBoundDataWithNonemptySet => ¬ j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)) (hasUniformDerivBounds_profileDifference k))).sub
    (hasUniformDerivBounds_restrict_subtype (P := fun j : JetBoundDataWithNonemptySet => ¬ j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)) (hasUniformDerivBounds_profileCorrection k))
  refine hasUniformDerivBounds_congr_eventuallyEq G2 (fun j t ht => ?_)
  obtain ⟨a1, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  obtain ⟨hkL, -⟩ := kappa_mul_depth_pos_and_le j.1.1
  have h8 : 8 * (j.1.1.bubblingData.kappa * j.1.1.bubblingData.gluing.depth) < j.1.1.heightScale := lt_of_not_ge j.2
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show (3 / 8 : ℝ) < t.1 by linarith)] with s hs
  have hs' : (3 / 8 : ℝ) < s.1 := hs
  have h1 : heightCutoff j.1.1 s = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le, le_div_iff₀ hkL]; nlinarith
  show rescaledProfile j.1.1 s = -2 * Real.log s.1 + profileRemainderOfScaledArgs j.1.1 s - scaledProfileIncrement j.1.1 s
  rw [rescaledProfile_eq _ _ (by linarith), h1]; ring

theorem hasUniformDerivBounds_rescaledProfile [Fact ProfileFunctionProperties] (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => rescaledProfile j.1 t) :=
  HasUniformDerivBounds.of_subtype_of_subtype_not (fun j : JetBoundDataWithNonemptySet => j.1.heightScale ≤ 8 * (j.1.bubblingData.kappa * j.1.bubblingData.gluing.depth)) (fun _ => zero_le_one)
    (hasUniformDerivBounds_rescaledProfile_smallHeightScale k) (hasUniformDerivBounds_rescaledProfile_largeHeightScale k)

end ProfileJetBounds
end MonopoleEquations
