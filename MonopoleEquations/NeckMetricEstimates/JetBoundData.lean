import MonopoleEquations.NeckMetricEstimates.ModelPotentialSmoothness
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds
open BubbleGluing

structure JetBoundData where
  bubblingData : BubblingData
  parameter : ℝ
  heightScale : ℝ
  depthOffset : ℝ
  numericalHypotheses : bubblingData.NumericalHypotheses
  two_lt_heightScale : 2 < heightScale
  depthOffset_nonneg : 0 ≤ depthOffset

def admissibleRescaledSet (i : JetBoundData) : Set (ℝ × ℝ) := {t : ℝ × ℝ | |t.1 - 1| ≤ 1 / 2 ∧ |t.2 - 1| ≤ 1 / 2 ∧
  i.bubblingData.IsAdmissibleHeightDepth i.parameter (i.heightScale * t.1) ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset)}

abbrev JetBoundDataWithNonemptySet := {i : JetBoundData // (admissibleRescaledSet i).Nonempty}
def nonemptyAdmissibleSet (j : JetBoundDataWithNonemptySet) : Set (ℝ × ℝ) := admissibleRescaledSet j.1

theorem bounds_of_mem_admissibleRescaledSet {i : JetBoundData} {t : ℝ × ℝ} (ht : t ∈ admissibleRescaledSet i) : 1 / 2 ≤ t.1 ∧ t.1 ≤ 3 / 2 ∧ 1 / 2 ≤ t.2 ∧
    t.2 ≤ 3 / 2 ∧ i.bubblingData.IsAdmissibleHeightDepth i.parameter (i.heightScale * t.1) ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset) := by
  obtain ⟨h1, h2, h3⟩ := ht
  rw [abs_le] at h1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith, h3⟩

theorem abs_le_two_of_mem_admissibleSet : ∀ j : JetBoundDataWithNonemptySet, ∀ t ∈ nonemptyAdmissibleSet j, |t.1| ≤ 2 ∧ |t.2| ≤ 2 := by
  intro j t ht
  obtain ⟨a1, a2, a3, a4, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem hasUniformDerivBounds_fst (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (_ : JetBoundDataWithNonemptySet) (t : ℝ × ℝ) => t.1) :=
  hasUniformDerivBounds_affine k nonemptyAdmissibleSet abs_le_two_of_mem_admissibleSet (fun _ => 1) (fun _ => 0) (fun _ => 0) 1 zero_le_one (fun _ => by norm_num) _
    (fun _ t => by ring)

theorem hasUniformDerivBounds_snd (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (_ : JetBoundDataWithNonemptySet) (t : ℝ × ℝ) => t.2) :=
  hasUniformDerivBounds_affine k nonemptyAdmissibleSet abs_le_two_of_mem_admissibleSet (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 zero_le_one (fun _ => by norm_num) _
    (fun _ t => by ring)

theorem contDiffAt_log_of_subset_Ioi (U : Set ℝ) (hU : U ⊆ Ioi 0) : ∀ y ∈ U, ContDiffAt ℝ ∞ Real.log y :=
  fun y hy => Real.contDiffAt_log.2 (ne_of_gt (hU hy))

theorem hasUniformDerivBounds_log_snd (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (_ : JetBoundDataWithNonemptySet) (t : ℝ × ℝ) => Real.log t.2) :=
  hasUniformDerivBounds_comp (Icc (1 / 2) (3 / 2)) (Ioi 0) isCompact_Icc isOpen_Ioi
    (fun y hy => lt_of_lt_of_le (by norm_num) hy.1) Real.log (contDiffAt_log_of_subset_Ioi _ subset_rfl) _ (hasUniformDerivBounds_snd k)
    (fun j t ht => by obtain ⟨-, -, a3, a4, -⟩ := bounds_of_mem_admissibleRescaledSet ht; exact ⟨a3, a4⟩)

theorem hasUniformDerivBounds_log_fst (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (_ : JetBoundDataWithNonemptySet) (t : ℝ × ℝ) => Real.log t.1) :=
  hasUniformDerivBounds_comp (Icc (1 / 2) (3 / 2)) (Ioi 0) isCompact_Icc isOpen_Ioi
    (fun y hy => lt_of_lt_of_le (by norm_num) hy.1) Real.log (contDiffAt_log_of_subset_Ioi _ subset_rfl) _ (hasUniformDerivBounds_fst k)
    (fun j t ht => by obtain ⟨a1, a2, -⟩ := bounds_of_mem_admissibleRescaledSet ht; exact ⟨a1, a2⟩)

theorem abs_log_le_two {x : ℝ} (h1 : 1 / 3 < x) (h2 : x < 2) : |Real.log x| ≤ 2 := by
  have hx : 0 < x := by linarith
  have u := Real.log_le_sub_one_of_pos hx
  have l := Real.one_sub_inv_le_log_of_pos hx
  have hi : x⁻¹ ≤ 3 := by nlinarith [mul_inv_cancel₀ hx.ne', inv_pos.2 hx]
  rw [abs_le]; constructor <;> linarith

def halfLogDepth (K : BubblingData) : ℝ := Real.log K.gluing.depth / 2
def depthExponent (i : JetBoundData) : ℝ := Real.log (i.bubblingData.kappa * i.bubblingData.gluing.depth / (i.bubblingData.constants.lengthOffset + i.depthOffset)) / halfLogDepth i.bubblingData
def clampedDepthExponent (i : JetBoundData) : ℝ := max (-1) (min (depthExponent i) 2)
def logWidthRatio (i : JetBoundData) (t : ℝ × ℝ) : ℝ :=
  Real.log (i.bubblingData.widthOfDepth i.parameter ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset)) - Real.log (i.bubblingData.widthOfDepth i.parameter i.depthOffset)

theorem four_le_halfLogDepth (i : JetBoundData) : 4 ≤ halfLogDepth i.bubblingData := by
  have := (bounds_of_numericalHypotheses i.numericalHypotheses).2.2.2.2.2.2.1; unfold halfLogDepth; linarith

theorem clampedDepthExponent_bounds (i : JetBoundData) : -1 ≤ clampedDepthExponent i ∧ clampedDepthExponent i ≤ 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem logWidthRatio_eq (i : JetBoundData) (t : ℝ × ℝ) (ht : 0 < t.2) :
    logWidthRatio i t = i.bubblingData.widthExponent i.parameter * (smoothStep (depthExponent i - Real.log t.2 / halfLogDepth i.bubblingData) - smoothStep (depthExponent i)) := by
  obtain ⟨hA, hk, -, -, -, hL, hl, -⟩ := bounds_of_numericalHypotheses i.numericalHypotheses
  have hB : 0 < i.bubblingData.constants.lengthOffset + i.depthOffset := by linarith [i.depthOffset_nonneg]
  have hkL : 0 < i.bubblingData.kappa * i.bubblingData.gluing.depth := by positivity
  unfold logWidthRatio; rw [log_widthOfDepth i.numericalHypotheses, log_widthOfDepth i.numericalHypotheses]; unfold profileBoundExponent
  have e1 : i.bubblingData.constants.lengthOffset + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset) = (i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 := by ring
  have e2 : Real.log (i.bubblingData.kappa * i.bubblingData.gluing.depth / ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2)) =
      Real.log (i.bubblingData.kappa * i.bubblingData.gluing.depth / (i.bubblingData.constants.lengthOffset + i.depthOffset)) - Real.log t.2 := by
    rw [div_mul_eq_div_div, Real.log_div (by positivity) ht.ne']
  rw [e1, e2]; unfold depthExponent halfLogDepth; rw [sub_div]; ring

theorem smoothStep_sub_sub_eq_clamp (c h : ℝ) (hh : |h| ≤ 1) :
    smoothStep (c - h) - smoothStep c = smoothStep (max (-1) (min c 2) - h) - smoothStep (max (-1) (min c 2)) := by
  rw [abs_le] at hh
  rcases le_or_gt c (-1) with hc | hc
  · have e : max (-1) (min c 2) = -1 := by rw [min_eq_left (by linarith)]; exact max_eq_left hc
    have z1 : smoothStep (c - h) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have z2 : smoothStep c = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have z3 : smoothStep (-1 - h) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have z4 : smoothStep (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [e, z1, z2, z3, z4]
  · rcases le_or_gt 2 c with hc2 | hc2
    · have e : max (-1) (min c 2) = 2 := by rw [min_eq_right hc2]; norm_num
      have z1 : smoothStep (c - h) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have z2 : smoothStep c = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have z3 : smoothStep (2 - h) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have z4 : smoothStep 2 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [e, z1, z2, z3, z4]
    · have e : max (-1) (min c 2) = c := by rw [min_eq_left hc2.le, max_eq_right hc.le]
      rw [e]

theorem hasUniformDerivBounds_logWidthRatio (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => logWidthRatio j.1 t) := by
  have hl4 : ∀ j : JetBoundDataWithNonemptySet, 4 ≤ halfLogDepth j.1.bubblingData := fun j => four_le_halfLogDepth j.1
  have hlp : ∀ j : JetBoundDataWithNonemptySet, 0 < halfLogDepth j.1.bubblingData := fun j => by linarith [hl4 j]
  have hw1 : ∀ j : JetBoundDataWithNonemptySet, 1 / halfLogDepth j.1.bubblingData ≤ 1 := fun j => by
    rw [div_le_one (hlp j)]; linarith [hl4 j]
  have hw0 : ∀ j : JetBoundDataWithNonemptySet, 0 ≤ 1 / halfLogDepth j.1.bubblingData := fun j => (one_div_pos.2 (hlp j)).le
  have hh : HasUniformDerivBounds k nonemptyAdmissibleSet (fun j : JetBoundDataWithNonemptySet => 1 / halfLogDepth j.1.bubblingData) (fun j t => Real.log t.2 / halfLogDepth j.1.bubblingData) := by
    have h1 := HasUniformDerivBounds.smul (fun j : JetBoundDataWithNonemptySet => 1 / halfLogDepth j.1.bubblingData) (hasUniformDerivBounds_log_snd k)
    have h2 := UniformDerivBoundsCalculus.hasUniformDerivBounds_mono_weight h1 1 zero_le_one (w' := fun j : JetBoundDataWithNonemptySet => 1 / halfLogDepth j.1.bubblingData)
      (fun j => by simp [abs_of_pos (hlp j)])
    exact hasUniformDerivBounds_congr h2 (fun j t => by simp only [smul_eq_mul]; ring)
  have hh1 := hasUniformDerivBounds_one_of_le hh 1 zero_le_one hw1
  have hc := hasUniformDerivBounds_const (k := k) (S := nonemptyAdmissibleSet) (fun j : JetBoundDataWithNonemptySet => clampedDepthExponent j.1) 2
    (fun j => abs_le.2 ⟨by linarith [(clampedDepthExponent_bounds j.1).1], (clampedDepthExponent_bounds j.1).2⟩)
  have hg := HasUniformDerivBounds.sub hc hh1
  have hdiff : HasUniformDerivBounds k nonemptyAdmissibleSet (fun j : JetBoundDataWithNonemptySet => 1 / halfLogDepth j.1.bubblingData)
      (fun j t => (clampedDepthExponent j.1 - Real.log t.2 / halfLogDepth j.1.bubblingData) - clampedDepthExponent j.1) := by
    have h1 := HasUniformDerivBounds.smul (fun _ : JetBoundDataWithNonemptySet => (-1 : ℝ)) hh
    have h2 := UniformDerivBoundsCalculus.hasUniformDerivBounds_mono_weight h1 1 zero_le_one (w' := fun j : JetBoundDataWithNonemptySet => 1 / halfLogDepth j.1.bubblingData) (fun j => by simp)
    exact hasUniformDerivBounds_congr h2 (fun j t => by simp only [smul_eq_mul]; ring)
  have hlb : ∀ j : JetBoundDataWithNonemptySet, ∀ t ∈ nonemptyAdmissibleSet j, |Real.log t.2 / halfLogDepth j.1.bubblingData| ≤ 1 / 2 := by
    intro j t ht
    obtain ⟨-, -, a3, a4, -⟩ := bounds_of_mem_admissibleRescaledSet ht
    have := abs_log_le_two (x := t.2) (by linarith) (by linarith)
    rw [abs_div, abs_of_pos (hlp j), div_le_iff₀ (hlp j)]; linarith [hl4 j]
  have hF := hasUniformDerivBounds_comp_sub (Icc (-3) 4) univ isCompact_Icc isOpen_univ (subset_univ _) smoothStep
    (fun y _ => Real.smoothTransition.contDiffAt) _ _ hg hc
    (fun j t ht => by
      have := abs_le.1 (hlb j t ht); have := clampedDepthExponent_bounds j.1
      exact ⟨by linarith, by linarith⟩)
    (fun j t _ => by have := clampedDepthExponent_bounds j.1; exact ⟨by linarith, by linarith⟩) hdiff
  have hY := HasUniformDerivBounds.smul (fun j : JetBoundDataWithNonemptySet => j.1.bubblingData.widthExponent j.1.parameter) hF
  have hY1 := hasUniformDerivBounds_one_of_le hY 6 (by norm_num) (fun j => by
    have hl := (bounds_of_numericalHypotheses j.1.numericalHypotheses).2.2.2.2.2.2.1
    have s1 := Real.smoothTransition.le_one j.1.parameter
    have s0 := Real.smoothTransition.nonneg j.1.parameter
    have e : j.1.bubblingData.widthExponent j.1.parameter * (1 / halfLogDepth j.1.bubblingData) = 6 * smoothStep j.1.parameter := by
      unfold BubblingData.widthExponent halfLogDepth; field_simp; ring
    rw [abs_of_nonneg (by unfold BubblingData.widthExponent; positivity), e]; linarith)
  refine hasUniformDerivBounds_congr_eventuallyEq hY1 (fun j t ht => ?_)
  obtain ⟨-, -, a3, a4, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  have ho : IsOpen {s : ℝ × ℝ | 1 / 3 < s.2 ∧ s.2 < 2} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  filter_upwards [ho.mem_nhds (show 1 / 3 < t.2 ∧ t.2 < 2 from ⟨by linarith, by linarith⟩)] with s hs
  obtain ⟨s1, s2⟩ := hs
  have hb : |Real.log s.2 / halfLogDepth j.1.bubblingData| ≤ 1 := by
    have := abs_log_le_two s1 s2
    rw [abs_div, abs_of_pos (hlp j), div_le_iff₀ (hlp j)]; linarith [hl4 j]
  show logWidthRatio j.1 s = j.1.bubblingData.widthExponent j.1.parameter • (smoothStep (clampedDepthExponent j.1 - Real.log s.2 / halfLogDepth j.1.bubblingData) - smoothStep (clampedDepthExponent j.1))
  rw [logWidthRatio_eq _ _ (by linarith), smoothStep_sub_sub_eq_clamp _ _ hb, smul_eq_mul]; rfl

end ProfileJetBounds
end MonopoleEquations
