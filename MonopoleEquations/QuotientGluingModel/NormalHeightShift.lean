import MonopoleEquations.QuotientGluingModel.TruncatedHeightHypothesis
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FibrePushTubeChart
open MonopoleEquations.BubbleGluing

lemma heightUnit_pos (g : GluingData) (hP : g.CutoffProfileProperties) : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith [hP.depth_ge]

def normalHeightShift (g : GluingData) (d : ℝ) (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1 * ((Real.exp (g.heightUnit * d) : ℝ) : ℂ), p.2)

lemma normalHeightShift_zero (g : GluingData) (p : ComplexTwoSpace) : normalHeightShift g 0 p = p := by simp [normalHeightShift]

lemma scaledLogNorm_mul_exp (g : GluingData) (hP : g.CutoffProfileProperties) (d : ℝ) (z : ℂ) (hz : z ≠ 0) :
    g.scaledLogNorm (z * ((Real.exp (g.heightUnit * d) : ℝ) : ℂ)) = g.scaledLogNorm z + d := by
  have h0 := heightUnit_pos g hP
  simp only [GluingData.scaledLogNorm, logNorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Real.log_mul (norm_ne_zero_iff.2 hz) (Real.exp_pos _).ne', Real.log_exp, add_div]
  congr 1
  field_simp

lemma truncatedHeight_normalHeightShift (g : GluingData) (hP : g.CutoffProfileProperties) (D : TubeFace) (d : ℝ) (p : ComplexTwoSpace) (hp : p.1 ≠ 0) :
    g.truncatedHeight D (normalHeightShift g d p) = g.truncatedHeight D p + d := by
  unfold GluingData.truncatedHeight normalHeightShift
  simp only
  rw [scaledLogNorm_mul_exp g hP d p.1 hp]
  ring

lemma normalHeightShift_fst_ne_zero (g : GluingData) (d : ℝ) (p : ComplexTwoSpace) (hp : p.1 ≠ 0) : (normalHeightShift g d p).1 ≠ 0 :=
  mul_ne_zero hp (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

lemma mul_max_zero_sub_eq_zero_and_add_le (a s h : ℝ) (_ha : a ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (a ≤ h → s * max 0 (a - h) = 0) ∧ (h < a → h + s * max 0 (a - h) ≤ a) := by
  obtain ⟨hs0, hs1⟩ := hs
  constructor
  · intro hh; rw [max_eq_left (by linarith)]; ring
  · intro hh; rw [max_eq_right (by linarith)]; nlinarith

lemma min_add_mul_max_zero_sub_two_eq (a s h : ℝ) (ha : a ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    min (h + s * max 0 (a - h)) 2 = min h 2 + s * max 0 (a - min h 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases le_or_gt a h with hh | hh
  · have e1 : max 0 (a - h) = 0 := max_eq_left (by linarith)
    have e2 : max 0 (a - min h 2) = 0 := max_eq_left (by
      have : a ≤ min h 2 := le_min hh (by linarith)
      linarith)
    rw [e1, e2]; ring_nf
  · have e1 : min h 2 = h := min_eq_left (by linarith)
    have e2 : max 0 (a - h) = a - h := max_eq_right (by linarith)
    rw [e1, e2, min_eq_left (by nlinarith)]

lemma choose_eq_of_normalizedTubeChart_eq (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = g.normalizedTubeChart D p) : h.choose = p :=
  hS.injOn_normalizedTubeChart D h.choose_spec.1 hp h.choose_spec.2

lemma fibrePush_normalizedTubeChart (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (a s : ℝ) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    g.fibrePush D a s (g.normalizedTubeChart D p) = g.normalizedTubeChart D (normalHeightShift g (s * max 0 (a - g.truncatedHeight D p)) p) := by
  have h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = g.normalizedTubeChart D p := ⟨p, hp, rfl⟩
  unfold GluingData.fibrePush
  rw [dif_pos h, choose_eq_of_normalizedTubeChart_eq g hS D p hp h]
  rfl

lemma fibrePush_eq_self_of_not_mem_normalTubeImage (g : GluingData) (D : TubeFace) (a s : ℝ) (u : ComplexTwoSpace) (h : ¬ ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u) :
    g.fibrePush D a s u = u := by
  unfold GluingData.fibrePush
  rw [dif_neg h]

lemma cappedTubeHeight_normalizedTubeChart (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    g.cappedTubeHeight D (g.normalizedTubeChart D p) = min (g.truncatedHeight D p) 2 := by
  have h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = g.normalizedTubeChart D p := ⟨p, hp, rfl⟩
  unfold GluingData.cappedTubeHeight
  rw [dif_pos h, choose_eq_of_normalizedTubeChart_eq g hS D p hp h]

lemma cappedTubeHeight_eq_two_of_not_mem_image (g : GluingData) (D : TubeFace) (u : ComplexTwoSpace) (h : ¬ ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u) :
    g.cappedTubeHeight D u = 2 := by
  unfold GluingData.cappedTubeHeight
  rw [dif_neg h]

lemma normalHeightShift_mem_normalizedTubeDomain (g : GluingData) (hP : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hH : TruncatedHeightProperties) (hg : g.IsAdmissible) (D : TubeFace) (a s : ℝ)
    (ha : a ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    normalHeightShift g (s * max 0 (a - g.truncatedHeight D p)) p ∈ g.normalizedTubeDomain D := by
  have hp1 := hN.fst_ne_zero_of_mem_normalizedTubeDomain D p hp
  rcases le_or_gt a (g.truncatedHeight D p) with hh | hh
  · rw [(mul_max_zero_sub_eq_zero_and_add_le a s _ ha hs).1 hh, normalHeightShift_zero]; exact hp
  · have hb := (mul_max_zero_sub_eq_zero_and_add_le a s _ ha hs).2 hh
    refine ((hH g hg D).1 _ (normalHeightShift_fst_ne_zero g _ p hp1) hp.1 hp.2.1 ?_).1
    rw [truncatedHeight_normalHeightShift g hP D _ p hp1]; linarith

end MonopoleEquations.FibrePushTubeChart
