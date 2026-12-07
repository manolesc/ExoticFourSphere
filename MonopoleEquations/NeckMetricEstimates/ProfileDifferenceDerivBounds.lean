import MonopoleEquations.NeckMetricEstimates.DepthCutoffDerivBounds
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds
open BubbleGluing

def widthOfRescaledDepth (i : JetBoundData) (t : ℝ × ℝ) : ℝ := i.bubblingData.widthOfDepth i.parameter ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset)
def inverseWidthRatio (i : JetBoundData) (t : ℝ × ℝ) : ℝ := Real.exp (-(logWidthRatio i t))

theorem widthOfRescaledDepth_pos (i : JetBoundData) (t : ℝ × ℝ) : 0 < widthOfRescaledDepth i t := widthOfDepth_pos i.numericalHypotheses _ _

theorem inv_widthOfRescaledDepth_eq (i : JetBoundData) (t : ℝ × ℝ) : (widthOfRescaledDepth i t)⁻¹ = (i.bubblingData.widthOfDepth i.parameter i.depthOffset)⁻¹ * inverseWidthRatio i t := by
  have h1 := widthOfDepth_pos i.numericalHypotheses i.parameter i.depthOffset
  have h2 := widthOfRescaledDepth_pos i t
  unfold inverseWidthRatio logWidthRatio
  unfold widthOfRescaledDepth at h2 ⊢
  rw [neg_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  field_simp

theorem widthOfRescaledDepth_eq_mul_exp (i : JetBoundData) (t : ℝ × ℝ) : widthOfRescaledDepth i t = i.bubblingData.widthOfDepth i.parameter i.depthOffset * Real.exp (logWidthRatio i t) := by
  have h1 := widthOfDepth_pos i.numericalHypotheses i.parameter i.depthOffset
  have h2 := widthOfRescaledDepth_pos i t
  unfold logWidthRatio
  unfold widthOfRescaledDepth at h2 ⊢
  rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  field_simp

theorem rescaled_bounds_of_mem_admissibleRescaledSet {i : JetBoundData} {t : ℝ × ℝ} (ht : t ∈ admissibleRescaledSet i) : 1 < i.heightScale * t.1 ∧
    0 ≤ (i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset ∧ (i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset ≤ i.bubblingData.gluing.depth / 2 ∧
    i.heightScale * t.1 + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset) / 2 < 3 / 5 * widthOfRescaledDepth i t :=
  (bounds_of_mem_admissibleRescaledSet ht).2.2.2.2

theorem inv_mul_mem_Icc {M y c : ℝ} (hM : 0 < M) (h0 : 0 ≤ y) (h1 : y ≤ c * M) : M⁻¹ * y ∈ Icc 0 c :=
  ⟨by positivity, by rw [inv_mul_le_iff₀ hM]; linarith⟩

theorem exists_bound_coeff_div_width : ∃ C, 1 ≤ C ∧ ∀ j : JetBoundDataWithNonemptySet, j.1.heightScale / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset ≤ C ∧
    (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset ≤ 1 ∧ j.1.bubblingData.constants.lengthOffset / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset ≤ 1 ∧
    (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) / j.1.bubblingData.fullWidth ≤ 1 ∧ j.1.bubblingData.constants.lengthOffset / j.1.bubblingData.fullWidth ≤ 1 := by
  obtain ⟨Cφ, hC0, hC⟩ := exists_abs_le_of_hasUniformDerivBounds (hasUniformDerivBounds_logWidthRatio 0)
  refine ⟨2 * Real.exp Cφ + 1, by linarith [Real.exp_pos Cφ], fun j => ?_⟩
  obtain ⟨t, ht⟩ := j.2
  obtain ⟨a1, a2, a3, a4, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  obtain ⟨r1, r2, r3, r4⟩ := rescaled_bounds_of_mem_admissibleRescaledSet ht
  obtain ⟨hA, -, -, -, -, hL, -⟩ := bounds_of_numericalHypotheses j.1.numericalHypotheses
  have hM0 := widthOfDepth_pos j.1.numericalHypotheses j.1.parameter j.1.depthOffset
  have hMg := fullWidth_le_widthOfDepth j.1.numericalHypotheses j.1.parameter j.1.depthOffset
  have hML : j.1.bubblingData.fullWidth = 2 * j.1.bubblingData.gluing.depth + 2 * j.1.bubblingData.constants.lengthOffset := rfl
  have hMLp : 0 < j.1.bubblingData.fullWidth := fullWidth_pos j.1.numericalHypotheses
  have hph : logWidthRatio j.1 t ≤ Cφ := by have := hC j t ht; simp at this; exact (abs_le.1 this).2
  have hMt : widthOfRescaledDepth j.1 t ≤ j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset * Real.exp Cφ := by
    rw [widthOfRescaledDepth_eq_mul_exp]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hph) hM0.le
  have ha := j.1.two_lt_heightScale
  have hb := j.1.depthOffset_nonneg
  have hB : (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) ≤ j.1.bubblingData.fullWidth := by
    rw [hML]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hM0]
    have : j.1.heightScale / 2 ≤ j.1.heightScale * t.1 := by nlinarith
    nlinarith [Real.exp_pos Cφ]
  · rw [div_le_iff₀ hM0]; linarith
  · rw [div_le_iff₀ hM0]; rw [hML] at hMg; linarith
  · rw [div_le_iff₀ hMLp]; linarith
  · rw [div_le_iff₀ hMLp]; rw [hML]; linarith

theorem hasUniformDerivBounds_inverseWidthRatio (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => inverseWidthRatio j.1 t) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_hasUniformDerivBounds (hasUniformDerivBounds_logWidthRatio k)
  exact hasUniformDerivBounds_comp (Icc (-C) C) univ isCompact_Icc isOpen_univ (subset_univ _) (fun y => Real.exp (-y))
    (fun y _ => (Real.contDiff_exp.comp contDiff_neg).contDiffAt) _ (hasUniformDerivBounds_logWidthRatio k)
    (fun j t ht => abs_le.1 (by simpa using hC j t ht))

def heightDivWidth (i : JetBoundData) (t : ℝ × ℝ) : ℝ := (widthOfRescaledDepth i t)⁻¹ * (i.heightScale * t.1)
def shiftedDepthDivWidth (i : JetBoundData) (t : ℝ × ℝ) : ℝ := (widthOfRescaledDepth i t)⁻¹ * ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2)
def offsetDivWidth (i : JetBoundData) (t : ℝ × ℝ) : ℝ := (widthOfRescaledDepth i t)⁻¹ * i.bubblingData.constants.lengthOffset
def heightAddDepthDivWidth (i : JetBoundData) (t : ℝ × ℝ) : ℝ := (widthOfRescaledDepth i t)⁻¹ * (i.heightScale * t.1 + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset))
def profileRemainderOfScaledArgs (i : JetBoundData) (t : ℝ × ℝ) : ℝ := regularizedLogSincProfile (heightDivWidth i t) - regularizedLogSincProfile (offsetDivWidth i t) + (regularizedLogSincProfile (shiftedDepthDivWidth i t) - regularizedLogSincProfile (offsetDivWidth i t)) +
  (logSincProfile (1 - heightAddDepthDivWidth i t) - logSincProfile (1 - offsetDivWidth i t))

theorem contDiffAt_regularizedLogSincProfile [hP : Fact ProfileFunctionProperties] : ∀ y ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ ∞ regularizedLogSincProfile y :=
  fun y hy => (hP.out.regularizedProfile_isSmoothNear y hy).self_of_nhds

theorem contDiffAt_logSincProfile_one_sub [hP : Fact ProfileFunctionProperties] : ∀ y ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ ∞ (fun z => logSincProfile (1 - z)) y := by
  intro y hy
  have h := (hP.out.profile_isSmoothNear (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).self_of_nhds
  exact h.comp y (contDiffAt_const.sub contDiffAt_id)

theorem icc_zero_three_quarters_subset_ioo : Icc (0 : ℝ) (3 / 4) ⊆ Ioo (-1) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem hasUniformDerivBounds_regularizedLogSincProfile_comp {ι : Type} [Fact ProfileFunctionProperties] {k : ℕ} {S : ι → Set (ℝ × ℝ)} (g : ι → ℝ × ℝ → ℝ)
    (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, ∀ t ∈ S i, g i t ∈ Icc 0 (3 / 4)) : HasUniformDerivBounds k S 1 (fun i t => regularizedLogSincProfile (g i t)) :=
  hasUniformDerivBounds_comp _ _ isCompact_Icc isOpen_Ioo icc_zero_three_quarters_subset_ioo regularizedLogSincProfile contDiffAt_regularizedLogSincProfile g hg hm

theorem hasUniformDerivBounds_logSincProfile_one_sub_comp {ι : Type} [Fact ProfileFunctionProperties] {k : ℕ} {S : ι → Set (ℝ × ℝ)} (g : ι → ℝ × ℝ → ℝ)
    (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, ∀ t ∈ S i, g i t ∈ Icc 0 (3 / 4)) :
    HasUniformDerivBounds k S 1 (fun i t => logSincProfile (1 - g i t)) :=
  hasUniformDerivBounds_comp _ _ isCompact_Icc isOpen_Ioo icc_zero_three_quarters_subset_ioo (fun z => logSincProfile (1 - z)) contDiffAt_logSincProfile_one_sub g hg hm

theorem scaledArgs_mem_Icc_of_mem_admissibleRescaledSet {i : JetBoundData} {t : ℝ × ℝ} (ht : t ∈ admissibleRescaledSet i) : heightDivWidth i t ∈ Icc 0 (3 / 4) ∧ shiftedDepthDivWidth i t ∈ Icc 0 (3 / 4) ∧
    offsetDivWidth i t ∈ Icc 0 (3 / 4) ∧ heightAddDepthDivWidth i t ∈ Icc 0 (3 / 4) := by
  obtain ⟨r1, r2, r3, r4⟩ := rescaled_bounds_of_mem_admissibleRescaledSet ht
  obtain ⟨hA, -, -, -, -, hL, -⟩ := bounds_of_numericalHypotheses i.numericalHypotheses
  have hMt := widthOfRescaledDepth_pos i t
  have hMg : i.bubblingData.fullWidth ≤ widthOfRescaledDepth i t := fullWidth_le_widthOfDepth i.numericalHypotheses _ _
  have hML : i.bubblingData.fullWidth = 2 * i.bubblingData.gluing.depth + 2 * i.bubblingData.constants.lengthOffset := rfl
  rw [hML] at hMg
  exact ⟨inv_mul_mem_Icc hMt (by linarith) (by linarith), inv_mul_mem_Icc hMt (by linarith) (by linarith),
    inv_mul_mem_Icc hMt (by linarith) (by linarith), inv_mul_mem_Icc hMt (by linarith) (by linarith)⟩

theorem hasUniformDerivBounds_profileDifference [Fact ProfileFunctionProperties] (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => profileRemainderOfScaledArgs j.1 t) := by
  obtain ⟨C, hC1, hC⟩ := exists_bound_coeff_div_width
  have hq := hasUniformDerivBounds_inverseWidthRatio k
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have pos : ∀ j : JetBoundDataWithNonemptySet, 0 ≤ j.1.heightScale / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset ∧ 0 ≤ (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset ∧
      0 ≤ j.1.bubblingData.constants.lengthOffset / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset := fun j => by
    have := widthOfDepth_pos j.1.numericalHypotheses j.1.parameter j.1.depthOffset
    have := (bounds_of_numericalHypotheses j.1.numericalHypotheses).1
    have := j.1.two_lt_heightScale; have := j.1.depthOffset_nonneg
    exact ⟨by positivity, by positivity, by positivity⟩
  have lin : ∀ (α β γ : JetBoundDataWithNonemptySet → ℝ), (∀ j, |α j| ≤ C ∧ |β j| ≤ C ∧ |γ j| ≤ C) →
      HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun j t => (α j * t.1 + β j * t.2 + γ j) * inverseWidthRatio j.1 t) := fun α β γ h =>
    hasUniformDerivBounds_mul (hasUniformDerivBounds_affine k nonemptyAdmissibleSet abs_le_two_of_mem_admissibleSet α β γ C hC0 h _ (fun _ _ => rfl)) hq
  have b1 := fun j : JetBoundDataWithNonemptySet => abs_le.2 ⟨by linarith [(pos j).1], (hC j).1⟩
  have b2 := fun j : JetBoundDataWithNonemptySet => abs_le.2 ⟨by linarith [(pos j).2.1], (hC j).2.1.trans hC1⟩
  have b3 := fun j : JetBoundDataWithNonemptySet => abs_le.2 ⟨by linarith [(pos j).2.2], (hC j).2.2.1.trans hC1⟩
  have z : |(0 : ℝ)| ≤ C := by simpa using hC0
  have Y1 : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => heightDivWidth j.1 t) := hasUniformDerivBounds_congr
    (lin (fun j => j.1.heightScale / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset) (fun _ => 0) (fun _ => 0) fun j => ⟨b1 j, z, z⟩)
    (fun j t => by rw [heightDivWidth, inv_widthOfRescaledDepth_eq]; ring)
  have Y2 : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => shiftedDepthDivWidth j.1 t) := hasUniformDerivBounds_congr
    (lin (fun _ => 0) (fun j => (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset) (fun _ => 0)
      fun j => ⟨z, b2 j, z⟩) (fun j t => by rw [shiftedDepthDivWidth, inv_widthOfRescaledDepth_eq]; ring)
  have Y3 : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => offsetDivWidth j.1 t) := hasUniformDerivBounds_congr
    (lin (fun _ => 0) (fun _ => 0) (fun j => j.1.bubblingData.constants.lengthOffset / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset)
      fun j => ⟨z, z, b3 j⟩) (fun j t => by rw [offsetDivWidth, inv_widthOfRescaledDepth_eq]; ring)
  have Y4 : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => heightAddDepthDivWidth j.1 t) := hasUniformDerivBounds_congr
    (lin (fun j => j.1.heightScale / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset) (fun j => (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset)
      (fun j => -(j.1.bubblingData.constants.lengthOffset / j.1.bubblingData.widthOfDepth j.1.parameter j.1.depthOffset)) fun j => ⟨b1 j, b2 j, by rw [abs_neg]; exact b3 j⟩)
    (fun j t => by rw [heightAddDepthDivWidth, inv_widthOfRescaledDepth_eq]; ring)
  have m := fun (j : JetBoundDataWithNonemptySet) t (ht : t ∈ nonemptyAdmissibleSet j) => scaledArgs_mem_Icc_of_mem_admissibleRescaledSet (i := j.1) ht
  have R1' := hasUniformDerivBounds_regularizedLogSincProfile_comp _ Y1 (fun j t ht => (m j t ht).1)
  have R2' := hasUniformDerivBounds_regularizedLogSincProfile_comp _ Y2 (fun j t ht => (m j t ht).2.1)
  have R3' := hasUniformDerivBounds_regularizedLogSincProfile_comp _ Y3 (fun j t ht => (m j t ht).2.2.1)
  have K4 := hasUniformDerivBounds_logSincProfile_one_sub_comp _ Y4 (fun j t ht => (m j t ht).2.2.2)
  have K3 := hasUniformDerivBounds_logSincProfile_one_sub_comp _ Y3 (fun j t ht => (m j t ht).2.2.1)
  exact hasUniformDerivBounds_congr (((R1'.sub R3').add (R2'.sub R3')).add (K4.sub K3)) (fun j t => rfl)

def scaledProfileIncrement (i : JetBoundData) (t : ℝ × ℝ) : ℝ := regularizedLogSincProfile (i.bubblingData.fullWidth⁻¹ * ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2)) - regularizedLogSincProfile (i.bubblingData.fullWidth⁻¹ * i.bubblingData.constants.lengthOffset)

theorem hasUniformDerivBounds_profileCorrection [Fact ProfileFunctionProperties] (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => scaledProfileIncrement j.1 t) := by
  obtain ⟨C, hC1, hC⟩ := exists_bound_coeff_div_width
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have z : |(0 : ℝ)| ≤ C := by simpa using hC0
  have pos : ∀ j : JetBoundDataWithNonemptySet, 0 ≤ (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) / j.1.bubblingData.fullWidth ∧ 0 ≤ j.1.bubblingData.constants.lengthOffset / j.1.bubblingData.fullWidth := fun j => by
    have := fullWidth_pos j.1.numericalHypotheses
    have := (bounds_of_numericalHypotheses j.1.numericalHypotheses).1
    have := j.1.depthOffset_nonneg
    exact ⟨by positivity, by positivity⟩
  have Z2 := hasUniformDerivBounds_affine k nonemptyAdmissibleSet abs_le_two_of_mem_admissibleSet (fun _ => 0) (fun j : JetBoundDataWithNonemptySet => (j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) / j.1.bubblingData.fullWidth) (fun _ => 0) C hC0
    (fun j => ⟨z, abs_le.2 ⟨by linarith [(pos j).1], (hC j).2.2.2.1.trans hC1⟩, z⟩)
    (fun (j : JetBoundDataWithNonemptySet) t => j.1.bubblingData.fullWidth⁻¹ * ((j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) * t.2)) (fun j t => by ring)
  have Z3 := hasUniformDerivBounds_affine k nonemptyAdmissibleSet abs_le_two_of_mem_admissibleSet (fun _ => 0) (fun _ => 0) (fun j : JetBoundDataWithNonemptySet => j.1.bubblingData.constants.lengthOffset / j.1.bubblingData.fullWidth) C hC0
    (fun j => ⟨z, z, abs_le.2 ⟨by linarith [(pos j).2], (hC j).2.2.2.2.trans hC1⟩⟩)
    (fun (j : JetBoundDataWithNonemptySet) _ => j.1.bubblingData.fullWidth⁻¹ * j.1.bubblingData.constants.lengthOffset) (fun j t => by ring)
  have mm : ∀ j : JetBoundDataWithNonemptySet, ∀ t ∈ nonemptyAdmissibleSet j, j.1.bubblingData.fullWidth⁻¹ * ((j.1.bubblingData.constants.lengthOffset + j.1.depthOffset) * t.2) ∈ Icc 0 (3 / 4) ∧
      j.1.bubblingData.fullWidth⁻¹ * j.1.bubblingData.constants.lengthOffset ∈ Icc 0 (3 / 4) := by
    intro j t ht
    obtain ⟨r1, r2, r3, r4⟩ := rescaled_bounds_of_mem_admissibleRescaledSet ht
    obtain ⟨hA, -, -, -, -, hL, -⟩ := bounds_of_numericalHypotheses j.1.numericalHypotheses
    have hML : j.1.bubblingData.fullWidth = 2 * j.1.bubblingData.gluing.depth + 2 * j.1.bubblingData.constants.lengthOffset := rfl
    have hMp := fullWidth_pos j.1.numericalHypotheses
    exact ⟨inv_mul_mem_Icc hMp (by linarith) (by rw [hML]; linarith),
      inv_mul_mem_Icc hMp (by linarith) (by rw [hML]; linarith)⟩
  exact hasUniformDerivBounds_congr ((hasUniformDerivBounds_regularizedLogSincProfile_comp _ Z2 (fun j t ht => (mm j t ht).1)).sub
    (hasUniformDerivBounds_regularizedLogSincProfile_comp _ Z3 (fun j t ht => (mm j t ht).2))) (fun j t => rfl)

end ProfileJetBounds
end MonopoleEquations
