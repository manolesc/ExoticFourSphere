import MonopoleEquations.ExponentialDecay.TwistedDerivativeSmoothness
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

lemma exp_sq_eq_exp_two_mul (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [sq, ← Real.exp_add]; ring_nf

lemma ball_subset_leftHalfPlane {z₀ : ℂ} {s : ℝ} (h : z₀.re + 1 ≤ s) : ball z₀ 1 ⊆ leftHalfPlane s := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have := Complex.abs_re_le_norm (z - z₀)
  simp only [Complex.sub_re] at this
  show z.re < s
  linarith [le_abs_self (z.re - z₀.re)]

lemma re_le_of_mem_ball {z₀ z : ℂ} (hz : z ∈ ball z₀ 1) : z.re ≤ z₀.re + 1 := by
  rw [mem_ball, dist_eq_norm] at hz
  have := Complex.abs_re_le_norm (z - z₀)
  simp only [Complex.sub_re] at this
  linarith [le_abs_self (z.re - z₀.re)]

lemma continuousOn_iteratedFDerivNorm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f U) (i : ℕ) : ContinuousOn (fun z => iteratedFDerivNorm i f z) U := by
  have h := hf.continuousOn_iteratedFDerivWithin (natCast_le_infty i) hU.uniqueDiffOn
  exact continuous_norm.comp_continuousOn (h.congr fun x hx => (iteratedFDerivWithin_of_isOpen i hU hx).symm)

lemma isTwistPeriodic_zero_of_half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : E →L[ℝ] E} {f : ℂ → E}
    (h : IsTwistPeriodic n (1 / 2) f) : IsTwistPeriodic n 0 f := fun w hw => h w (leftHalfPlane_mono (by norm_num) hw)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma HasExpBoundedDerivs.sliceSqNormIntegral_le_exp {U : Set ℂ} {a : ℝ} {f : ℂ → E} (hf : HasExpBoundedDerivs U a f) {s₁ : ℝ} (hU : leftHalfPlane s₁ ⊆ U) :
    ∃ c, 0 ≤ c ∧ ∀ s < s₁, sliceSqNormIntegral f s ≤ c * Real.exp (2 * a * s) := by
  obtain ⟨_, K, hK⟩ := hf
  refine ⟨(K 0) ^ 2 * Real.pi, by positivity, fun s hs => ?_⟩
  have := sliceSqNormIntegral_le_of_norm_le f s (K 0 * Real.exp (a * s)) fun θ => by
    have := hK 0 _ (hU (ofReal_add_mul_I_mem_leftHalfPlane θ hs))
    simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero, re_ofReal_add_mul_I] using this
  refine this.trans (le_of_eq ?_)
  rw [mul_pow, exp_sq_eq_exp_two_mul]; ring_nf

theorem sliceSqNormIntegral_twistedDerivAlongImag_le_exp [Fact DecayWithDecayingSource] (J Y n : E →L[ℝ] E) (b : ℂ → E) (C₀ : ℕ → ℝ) (hT : IsCompatibleTwist J Y n)
    (hnJ : ∀ v, n (J v) = J (n v)) (hnY : ∀ v, n (Y v) = Y (n v)) (hb : ContDiffOn ℝ ∞ b (leftHalfPlane (1 / 2)))
    (hper : IsTwistPeriodic n (1 / 2) b) (hC₀ : ExpBoundedOnLeftHalfPlane (-(1 / 10)) 0 C₀ b) (hg : HasExpBoundedDerivs (leftHalfPlane (-1)) (1 / 3) (sourceTerm J Y b))
    (hgap : ∀ s < 0, (1 / 2) ^ 2 * sliceSqNormIntegral (twistedDerivAlongImag Y b) s ≤ sliceSqNormIntegral (twistedDerivAlongImag Y (twistedDerivAlongImag Y b)) s) :
    ∃ C, 0 ≤ C ∧ ∀ s ≤ -2, sliceSqNormIntegral (twistedDerivAlongImag Y b) s ≤ C * Real.exp (2 * s / 3) := by
  have ho := isOpen_leftHalfPlane (1 / 2)
  have hβ : ContDiffOn ℝ ∞ (twistedDerivAlongImag Y b) (leftHalfPlane (1 / 2)) := contDiffOn_twistedDerivAlongImag ho hb Y
  have hρ : ContDiffOn ℝ ∞ (twistedDerivAlongImag Y (sourceTerm J Y b)) (leftHalfPlane (1 / 2)) := contDiffOn_twistedDerivAlongImag ho (contDiffOn_sourceTerm ho hb J Y) Y
  have heq := derivAlongReal_twistedDerivAlongImag_eq ho hb J Y hT.complexStructure_comm
  have hperβ := isTwistPeriodic_zero_of_half (isTwistPeriodic_twistedDerivAlongImag hb n Y hnY hper)
  have hρE : HasExpBoundedDerivs (leftHalfPlane (-1)) (1 / 3) (twistedDerivAlongImag Y (sourceTerm J Y b)) := hg.hasExpBoundedDerivs_twistedDerivAlongImag (isOpen_leftHalfPlane _) Y
  have hbE : HasExpBoundedDerivs (leftHalfPlane (-1)) (-(1 / 10)) b :=
    HasExpBoundedDerivs.of_expBoundedOnLeftHalfPlane hC₀ (hb.mono (leftHalfPlane_mono (by norm_num))) fun w hw => le_of_lt (lt_trans hw (by norm_num))
  obtain ⟨c1, hc1, h1⟩ := hρE.sliceSqNormIntegral_le_exp (subset_refl _)
  obtain ⟨c2, hc2, h2⟩ := (hρE.derivAlongReal_of_isOpen (isOpen_leftHalfPlane _)).sliceSqNormIntegral_le_exp (subset_refl _)
  obtain ⟨c3, hc3, h3⟩ := (hbE.hasExpBoundedDerivs_twistedDerivAlongImag (isOpen_leftHalfPlane _) Y).sliceSqNormIntegral_le_exp (subset_refl _)
  have hm : ∀ c x, 0 ≤ c → c ≤ c1 + c2 + c3 → c * Real.exp x ≤ (c1 + c2 + c3) * Real.exp x :=
    fun c x _ h => mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  obtain ⟨C, hC⟩ := (Fact.out : DecayWithDecayingSource) E J Y n (c1 + c2 + c3) (twistedDerivAlongImag Y b) (twistedDerivAlongImag Y (sourceTerm J Y b)) hT hnJ
    (hβ.mono (leftHalfPlane_mono (by norm_num))) (hρ.mono (leftHalfPlane_mono (by norm_num))) hperβ
    (fun w hw => heq w (leftHalfPlane_mono (by norm_num) hw))
    (fun s hs => ⟨by
        refine (h1 s hs).trans ?_
        rw [show 2 * (1 / 3 : ℝ) * s = 2 * s / 3 by ring]; exact hm c1 _ hc1 (by linarith),
      by
        refine (h2 s hs).trans ?_
        rw [show 2 * (1 / 3 : ℝ) * s = 2 * s / 3 by ring]; exact hm c2 _ hc2 (by linarith),
      by
        refine (h3 s hs).trans ?_
        rw [show 2 * (-(1 / 10) : ℝ) * s = -(s / 5) by ring]; exact hm c3 _ hc3 (by linarith)⟩)
    hgap
  refine ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end
end CylinderHigherDerivBounds
end MonopoleEquations
