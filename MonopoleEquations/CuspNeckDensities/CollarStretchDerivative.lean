import MonopoleEquations.CuspNeckDensities.ArctanSinhCollarStretch
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.CollarStretch
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {s₀ : ℝ}

lemma contDiff_arctanSinhLinearBlend (P₀ s : ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => arctanSinhLinearBlend s₀ (P₀ + q.1 + 2 * s) q.1 q.2) := by
  unfold arctanSinhLinearBlend scaledArctanSinh
  have hst : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.smoothTransition (4 * q.2 / s₀ - 1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => TubeModelGeometry.arctanSinh (48 * q.2 / s₀)) := contDiff_arctanSinh.comp (by fun_prop)
  have ha : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (P₀ + q.1 + 2 * s) / π) := by fun_prop
  exact ((contDiff_const.sub hst).mul (ha.mul hg)).add (hst.mul (contDiff_snd.add (contDiff_fst.div_const 2)))

lemma contDiff_scaledArctanSinh (P₀ s : ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => scaledArctanSinh s₀ (P₀ + q.1 + 2 * s) q.2) := by
  unfold scaledArctanSinh
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => TubeModelGeometry.arctanSinh (48 * q.2 / s₀)) := contDiff_arctanSinh.comp (by fun_prop)
  have ha : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (P₀ + q.1 + 2 * s) / π) := by fun_prop
  exact ha.mul hg

lemma contDiff_collarStretch (hs : 0 < s₀) (P₀ s : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => collarStretch s₀ (P₀ + q.1 + 2 * s) q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  rcases lt_trichotomy q.2 0 with h | h | h
  · have e : (fun q : ℝ × ℝ => collarStretch s₀ (P₀ + q.1 + 2 * s) q.1 q.2) =ᶠ[𝓝 q]
        (fun q : ℝ × ℝ => -arctanSinhLinearBlend s₀ (P₀ + q.1 + 2 * s) q.1 (-q.2)) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with r hr
      exact collarStretch_eq_neg_arctanSinhLinearBlend_of_neg _ _ hr
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact ((contDiff_arctanSinhLinearBlend P₀ s).comp (contDiff_fst.prodMk contDiff_snd.neg)).neg.contDiffAt
  · have e : (fun q : ℝ × ℝ => collarStretch s₀ (P₀ + q.1 + 2 * s) q.1 q.2) =ᶠ[𝓝 q]
        (fun q : ℝ × ℝ => scaledArctanSinh s₀ (P₀ + q.1 + 2 * s) q.2) := by
      have h0 : |q.2| < s₀ / 4 := by rw [h, abs_zero]; linarith
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds h0]
        with r hr
      exact collarStretch_eq_scaledArctanSinh_of_abs_le hs _ _ (le_of_lt hr)
    exact ContDiffAt.congr_of_eventuallyEq (contDiff_scaledArctanSinh P₀ s).contDiffAt e
  · have e : (fun q : ℝ × ℝ => collarStretch s₀ (P₀ + q.1 + 2 * s) q.1 q.2) =ᶠ[𝓝 q]
        (fun q : ℝ × ℝ => arctanSinhLinearBlend s₀ (P₀ + q.1 + 2 * s) q.1 q.2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with r hr
      exact collarStretch_eq_arctanSinhLinearBlend_of_pos _ _ hr
    exact ContDiffAt.congr_of_eventuallyEq (contDiff_arctanSinhLinearBlend P₀ s).contDiffAt e

lemma hasDerivAt_scaledArctanSinh (s₀ A v : ℝ) : HasDerivAt (scaledArctanSinh s₀ A)
    (A / π * ((1 / (1 + Real.sinh (48 * v / s₀) ^ 2) * Real.cosh (48 * v / s₀)) * (48 / s₀))) v := by
  have h1 := ((hasDerivAt_id v).const_mul 48).div_const s₀
  simp only [id, mul_one] at h1
  exact ((hasDerivAt_arctanSinh _).comp v h1).const_mul (A / π)

lemma deriv_scaledArctanSinh_pos (hs : 0 < s₀) {A : ℝ} (hA : 0 < A) (v : ℝ) :
    0 < A / π * ((1 / (1 + Real.sinh (48 * v / s₀) ^ 2) * Real.cosh (48 * v / s₀)) * (48 / s₀)) := by
  have := one_div_one_add_sinh_sq_mul_cosh_pos (48 * v / s₀)
  have : 0 < A / π := div_pos hA Real.pi_pos
  positivity

lemma hasDerivAt_smoothTransition_affine (s₀ v : ℝ) : HasDerivAt (fun u => Real.smoothTransition (4 * u / s₀ - 1))
    (deriv Real.smoothTransition (4 * v / s₀ - 1) * (4 / s₀)) v := by
  have h1 := (((hasDerivAt_id v).const_mul 4).div_const s₀).sub_const 1
  simp only [id, mul_one] at h1
  exact (hasDerivAt_smoothTransition _).comp v h1

lemma deriv_collarStretch_pos_of_nonneg (hs : 0 < s₀) {A B : ℝ} (hA : 0 < A) (hB : A / π * TubeModelGeometry.arctanSinh 24 ≤ B / 2)
    {v : ℝ} (hv : 0 ≤ v) : 0 < deriv (collarStretch s₀ A B) v := by
  rcases hv.eq_or_lt with h0 | h0
  · subst h0
    have e : collarStretch s₀ A B =ᶠ[𝓝 0] scaledArctanSinh s₀ A := by
      have h0 : |(0:ℝ)| < s₀ / 4 := by rw [abs_zero]; linarith
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h0] with r hr
      exact collarStretch_eq_scaledArctanSinh_of_abs_le hs _ _ (le_of_lt hr)
    rw [e.deriv_eq, (hasDerivAt_scaledArctanSinh s₀ A 0).deriv]
    exact deriv_scaledArctanSinh_pos hs hA 0
  rcases le_or_gt v (s₀ / 2) with h1 | h1
  · have e : collarStretch s₀ A B =ᶠ[𝓝 v] arctanSinhLinearBlend s₀ A B := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h0] with r hr
      exact collarStretch_eq_arctanSinhLinearBlend_of_pos _ _ hr
    have hc := hasDerivAt_smoothTransition_affine s₀ v
    have hg := hasDerivAt_scaledArctanSinh s₀ A v
    have hd : HasDerivAt (arctanSinhLinearBlend s₀ A B) _ v :=
      ((hasDerivAt_const v (1 : ℝ)).sub hc).mul hg |>.add (hc.mul ((hasDerivAt_id' v).add_const (B / 2)))
    rw [e.deriv_eq, hd.deriv]
    have gp := deriv_scaledArctanSinh_pos hs hA v
    set g' := A / π * ((1 / (1 + Real.sinh (48 * v / s₀) ^ 2) * Real.cosh (48 * v / s₀)) * (48 / s₀))
    set a := deriv Real.smoothTransition (4 * v / s₀ - 1)
    set cv := Real.smoothTransition (4 * v / s₀ - 1)
    have ha : 0 ≤ a := deriv_smoothTransition_nonneg _
    have c0 : 0 ≤ cv := Real.smoothTransition.nonneg _
    have c1 : cv ≤ 1 := Real.smoothTransition.le_one _
    have hgv : scaledArctanSinh s₀ A v ≤ B / 2 := by
      refine le_trans ?_ hB
      unfold scaledArctanSinh
      refine mul_le_mul_of_nonneg_left (monotone_arctanSinh ?_) (div_nonneg hA.le Real.pi_pos.le)
      rw [div_le_iff₀ hs]; linarith
    have k1 : 0 ≤ a * (4 / s₀) * (v + B / 2 - scaledArctanSinh s₀ A v) := by
      have : 0 < 4 / s₀ := by positivity
      have : 0 ≤ v + B / 2 - scaledArctanSinh s₀ A v := by linarith
      positivity
    have k2 : 0 < (1 - cv) * g' + cv := by
      rcases c1.lt_or_eq with c1 | c1
      · have : 0 < (1 - cv) * g' := mul_pos (by linarith) gp
        linarith
      · rw [c1]; norm_num
    simp only [Pi.sub_apply]
    nlinarith [k1, k2]
  · have e : collarStretch s₀ A B =ᶠ[𝓝 v] fun u => u + B / 2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h1] with r hr
      exact collarStretch_eq_add_of_le hs _ _ (le_of_lt hr)
    rw [e.deriv_eq, ((hasDerivAt_id' v).add_const (B / 2)).deriv]
    norm_num

lemma deriv_collarStretch_pos (hs : 0 < s₀) {A B : ℝ} (hA : 0 < A) (hB : A / π * TubeModelGeometry.arctanSinh 24 ≤ B / 2)
    (v : ℝ) : 0 < deriv (collarStretch s₀ A B) v := by
  rcases le_or_gt 0 v with hv | hv
  · exact deriv_collarStretch_pos_of_nonneg hs hA hB hv
  have hpos := deriv_collarStretch_pos_of_nonneg hs hA hB (v := -v) (by linarith)
  have hdiff : DifferentiableAt ℝ (collarStretch s₀ A B) (-v) := differentiableAt_of_deriv_ne_zero hpos.ne'
  have h := (hdiff.hasDerivAt.comp v (hasDerivAt_neg v)).neg
  have h2 : HasDerivAt (collarStretch s₀ A B) _ v := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => by
      show collarStretch s₀ A B u = -collarStretch s₀ A B (-u)
      rw [collarStretch_neg, neg_neg])
  rw [h2.deriv]
  linarith

end MonopoleEquations.CollarStretch
