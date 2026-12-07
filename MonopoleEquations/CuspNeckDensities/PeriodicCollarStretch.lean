import MonopoleEquations.CuspNeckDensities.CollarStretchDerivative
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.CollarStretch
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {s₀ P₀ : ℝ}

lemma round_div_eq_of_le_of_lt (hP : 0 < P₀) {j : ℤ} {u : ℝ} (h1 : j * P₀ - P₀ / 2 ≤ u) (h2 : u < j * P₀ + P₀ / 2) :
    round (u / P₀) = j := by
  rw [round_eq, Int.floor_eq_iff]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hP]; linarith
  · rw [div_add' _ _ _ hP.ne', div_lt_iff₀ hP]; linarith

lemma abs_sub_round_div_mul_le (hP : 0 < P₀) (u : ℝ) : |u - round (u / P₀) * P₀| ≤ P₀ / 2 := by
  have h := abs_sub_round (u / P₀)
  have e : u - round (u / P₀) * P₀ = (u / P₀ - round (u / P₀)) * P₀ := by field_simp
  rw [e, abs_mul, abs_of_pos hP]
  have := mul_le_mul_of_nonneg_right h hP.le
  linarith

lemma exists_int_abs_sub_mul_lt_or_mem_Ioo (hP : 0 < P₀) {m : ℝ} (hm' : m < P₀ / 2) (u : ℝ) :
    ∃ j : ℤ, |u - j * P₀| < P₀ / 2 ∨ (j * P₀ + m < u ∧ u < (j + 1) * P₀ - m) := by
  obtain ⟨t, rfl⟩ : ∃ t, u = t * P₀ := ⟨u / P₀, by field_simp⟩
  have h := abs_sub_round t
  set j := round t
  rcases (abs_le.1 h) with ⟨h1, h2⟩
  rcases h2.lt_or_eq with h2 | h2
  · rcases h1.lt_or_eq with h1 | h1
    · refine ⟨j, Or.inl ?_⟩
      rw [show t * P₀ - j * P₀ = (t - j) * P₀ by ring, abs_mul, abs_of_pos hP]
      have := mul_lt_mul_of_pos_right (abs_lt.2 ⟨h1, h2⟩) hP
      linarith
    · refine ⟨j - 1, Or.inr ?_⟩
      have : t * P₀ = j * P₀ - P₀ / 2 := by rw [show t = j - 1 / 2 by linarith]; ring
      push_cast; constructor <;> nlinarith
  · refine ⟨j, Or.inr ?_⟩
    have : t * P₀ = j * P₀ + P₀ / 2 := by rw [show t = j + 1 / 2 by linarith]; ring
    constructor <;> nlinarith

lemma periodicCollarStretch_eq_one_sub_mul_add_mul (s₀ P₀ s b B u : ℝ) : periodicCollarStretch s₀ P₀ s b B u = (1 - b) * u + b * periodicCollarStretch s₀ P₀ s 1 B u := by
  simp [periodicCollarStretch]

lemma periodicCollarStretch_one_eq_of_abs_sub_le (s : ℝ) (hs : 0 < s₀) (hP : s₀ ≤ P₀) (j : ℤ) {u : ℝ} (h : |u - j * P₀| ≤ P₀ / 2) (B : ℝ) :
    periodicCollarStretch s₀ P₀ s 1 B u = j * (P₀ + B) + collarStretch s₀ (P₀ + B + 2 * s) B (u - j * P₀) := by
  have hP0 : 0 < P₀ := by linarith
  rcases abs_le.1 h with ⟨h1, h2⟩
  simp only [periodicCollarStretch, sub_self, zero_mul, zero_add, one_mul, centeredRemainder]
  rcases h2.lt_or_eq with h2 | h2
  · rw [round_div_eq_of_le_of_lt hP0 (j := j) (by linarith) (by linarith), mul_comm P₀ (j : ℝ)]
  · rw [round_div_eq_of_le_of_lt hP0 (j := j + 1) (by push_cast; linarith) (by push_cast; linarith),
      collarStretch_eq_sub_of_le_neg hs _ _ (show u - P₀ * ((j + 1 : ℤ) : ℝ) ≤ -(s₀ / 2) by push_cast; linarith),
      collarStretch_eq_add_of_le hs _ _ (show s₀ / 2 ≤ u - j * P₀ by linarith)]
    push_cast; ring

lemma periodicCollarStretch_one_eq_add_of_le_of_le (s : ℝ) (hs : 0 < s₀) (hP : s₀ ≤ P₀) (j : ℤ) {u : ℝ} (h1 : j * P₀ + s₀ / 2 ≤ u)
    (h2 : u ≤ (j + 1) * P₀ - s₀ / 2) (B : ℝ) : periodicCollarStretch s₀ P₀ s 1 B u = u + B * (j + 1 / 2) := by
  rcases le_or_gt (u - j * P₀) (P₀ / 2) with h | h
  · rw [periodicCollarStretch_one_eq_of_abs_sub_le s hs hP j (abs_le.2 ⟨by linarith, h⟩), collarStretch_eq_add_of_le hs _ _ (by linarith)]; ring
  · rw [periodicCollarStretch_one_eq_of_abs_sub_le s hs hP (j + 1) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩),
      collarStretch_eq_sub_of_le_neg hs _ _ (by push_cast; linarith)]
    push_cast; ring

lemma periodicCollarStretch_one_neg (s : ℝ) (hs : 0 < s₀) (hP : s₀ ≤ P₀) (B u : ℝ) :
    periodicCollarStretch s₀ P₀ s 1 B (-u) = -periodicCollarStretch s₀ P₀ s 1 B u := by
  have hP0 : 0 < P₀ := by linarith
  have h := abs_sub_round_div_mul_le hP0 u
  set k := round (u / P₀)
  rw [periodicCollarStretch_one_eq_of_abs_sub_le s hs hP k h, periodicCollarStretch_one_eq_of_abs_sub_le s hs hP (-k) (by push_cast; rw [← abs_neg]; convert h using 2; ring),
    show -u - ((-k : ℤ) : ℝ) * P₀ = -(u - k * P₀) by push_cast; ring, collarStretch_neg]
  push_cast; ring

lemma periodicCollarStretch_one_add_int_mul (s : ℝ) (hs : 0 < s₀) (hP : s₀ ≤ P₀) (B u : ℝ) (j : ℤ) :
    periodicCollarStretch s₀ P₀ s 1 B (u + j * P₀) = periodicCollarStretch s₀ P₀ s 1 B u + j * (P₀ + B) := by
  have hP0 : 0 < P₀ := by linarith
  have h := abs_sub_round_div_mul_le hP0 u
  set k := round (u / P₀)
  rw [periodicCollarStretch_one_eq_of_abs_sub_le s hs hP k h, periodicCollarStretch_one_eq_of_abs_sub_le s hs hP (k + j) (by push_cast; convert h using 2; ring),
    show u + j * P₀ - ((k + j : ℤ) : ℝ) * P₀ = u - k * P₀ by push_cast; ring]
  push_cast; ring

lemma contDiff_periodicCollarStretch_one (s : ℝ) (hs : 0 < s₀) (hP : s₀ < P₀) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => periodicCollarStretch s₀ P₀ s 1 q.1 q.2) := by
  have hP0 : 0 < P₀ := by linarith
  rw [contDiff_iff_contDiffAt]
  intro q
  obtain ⟨j, hj | ⟨h1, h2⟩⟩ := exists_int_abs_sub_mul_lt_or_mem_Ioo hP0 (m := s₀ / 2) (by linarith) q.2
  · have e : (fun q : ℝ × ℝ => periodicCollarStretch s₀ P₀ s 1 q.1 q.2) =ᶠ[𝓝 q]
        (fun q : ℝ × ℝ => j * (P₀ + q.1) + collarStretch s₀ (P₀ + q.1 + 2 * s) q.1 (q.2 - j * P₀)) := by
      filter_upwards [(isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const).mem_nhds hj]
        with r hr
      exact periodicCollarStretch_one_eq_of_abs_sub_le s hs hP.le j hr.le r.1
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact ((contDiff_const.mul (contDiff_const.add contDiff_fst)).add
      ((contDiff_collarStretch hs P₀ s).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))).contDiffAt
  · have e : (fun q : ℝ × ℝ => periodicCollarStretch s₀ P₀ s 1 q.1 q.2) =ᶠ[𝓝 q]
        (fun q : ℝ × ℝ => q.2 + q.1 * (j + 1 / 2)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h1,
        (isOpen_lt continuous_snd continuous_const).mem_nhds h2] with r hr1 hr2
      exact periodicCollarStretch_one_eq_add_of_le_of_le s hs hP.le j hr1.le hr2.le r.1
    exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) e

lemma deriv_periodicCollarStretch_one_pos (s : ℝ) (hs : 0 < s₀) (hP : s₀ < P₀) {B : ℝ} (hA : 0 < P₀ + B + 2 * s)
    (hB : (P₀ + B + 2 * s) / π * TubeModelGeometry.arctanSinh 24 ≤ B / 2) (u : ℝ) :
    0 < deriv (fun u => periodicCollarStretch s₀ P₀ s 1 B u) u := by
  have hP0 : 0 < P₀ := by linarith
  obtain ⟨j, hj | ⟨h1, h2⟩⟩ := exists_int_abs_sub_mul_lt_or_mem_Ioo hP0 (m := s₀ / 2) (by linarith) u
  · have e : (fun u => periodicCollarStretch s₀ P₀ s 1 B u) =ᶠ[𝓝 u]
        (fun u => j * (P₀ + B) + collarStretch s₀ (P₀ + B + 2 * s) B (u - j * P₀)) := by
      filter_upwards [(isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds hj]
        with r hr
      exact periodicCollarStretch_one_eq_of_abs_sub_le s hs hP.le j hr.le B
    have hpos := deriv_collarStretch_pos hs hA hB (u - j * P₀)
    have hd := ((differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt.comp_sub_const u
      (j * P₀)).const_add (j * (P₀ + B))
    rw [e.deriv_eq, hd.deriv]
    exact hpos
  · have e : (fun u => periodicCollarStretch s₀ P₀ s 1 B u) =ᶠ[𝓝 u] (fun u => u + B * (j + 1 / 2)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h1,
        (isOpen_lt continuous_id continuous_const).mem_nhds h2] with r hr1 hr2
      exact periodicCollarStretch_one_eq_add_of_le_of_le s hs hP.le j hr1.le hr2.le B
    rw [e.deriv_eq, ((hasDerivAt_id' u).add_const _).deriv]
    norm_num

end MonopoleEquations.CollarStretch
