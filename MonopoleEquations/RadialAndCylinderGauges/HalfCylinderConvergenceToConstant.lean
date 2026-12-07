import MonopoleEquations.RadialAndCylinderGauges.HalfCylinderDerivExpBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDbarDecay
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_iteratedFDerivNorm_derivAlong_le_exp [Fact CircleMeanDeviationL2Decay] [Fact PeriodicMeanZeroL2DerivBoundAndSupBound] [Fact LeftHalfPlaneExpBoundCalculus] (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) {a β s₀ s₁ : ℝ}
    (ha : a < 1) (hβ : 0 < β) (hβ1 : β < 1) (hs : s₀ < s₁) :
    ∀ j : ℕ, ∀ g : ℂ → E, HalfCylinderDbarHypotheses J a β s₀ s₁ g → ∃ K, ∀ w : ℂ, w.re ≤ s₀ →
      iteratedFDerivNorm j (derivAlongReal g) w ≤ K * Real.exp (β * w.re) ∧ iteratedFDerivNorm j (derivAlongImag g) w ≤ K * Real.exp (β * w.re) := by
  intro j
  induction j with
  | zero =>
    intro g hg
    obtain ⟨K, -, hK⟩ := exists_norm_derivAlongReal_derivAlongImag_le_exp J hJ ha hβ hβ1 hs hg
    refine ⟨K, fun w hw => ?_⟩
    simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero]
    exact hK w hw
  | succ j ih =>
    intro g hg
    obtain ⟨ht, hh⟩ := halfCylinderDbarHypotheses_derivAlongReal_derivAlongImag J hs hg
    obtain ⟨K1, hK1⟩ := ih _ ht
    obtain ⟨K2, hK2⟩ := ih _ hh
    have hE : ∀ w : ℂ, 0 ≤ Real.exp (β * w.re) := fun w => (Real.exp_pos _).le
    refine ⟨max (K1 + K1) (K2 + K2), fun w hw => ⟨?_, ?_⟩⟩
    · have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
      calc iteratedFDerivNorm (j + 1) (derivAlongReal g) w ≤ iteratedFDerivNorm j (derivAlongReal (derivAlongReal g)) w + iteratedFDerivNorm j (derivAlongImag (derivAlongReal g)) w := iteratedFDerivNorm_succ_le ht.1 (isOpen_setOf_re_lt s₁) j hw'
        _ ≤ K1 * Real.exp (β * w.re) + K1 * Real.exp (β * w.re) := add_le_add (hK1 w hw).1 (hK1 w hw).2
        _ = (K1 + K1) * Real.exp (β * w.re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hE w)
    · have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
      calc iteratedFDerivNorm (j + 1) (derivAlongImag g) w ≤ iteratedFDerivNorm j (derivAlongReal (derivAlongImag g)) w + iteratedFDerivNorm j (derivAlongImag (derivAlongImag g)) w := iteratedFDerivNorm_succ_le hh.1 (isOpen_setOf_re_lt s₁) j hw'
        _ ≤ K2 * Real.exp (β * w.re) + K2 * Real.exp (β * w.re) := add_le_add (hK2 w hw).1 (hK2 w hw).2
        _ = (K2 + K2) * Real.exp (β * w.re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hE w)

lemma hasDerivAt_comp_ofReal {f : ℂ → E} {s₁ : ℝ} (hsm : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁}) {σ : ℝ}
    (hσ : σ < s₁) : HasDerivAt (fun σ : ℝ => f σ) (derivAlongReal f σ) σ := by
  have h1 : HasDerivAt (fun σ : ℝ => (σ : ℂ)) 1 σ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const (1 : ℂ))
  have hm : (σ : ℂ) ∈ {w : ℂ | w.re < s₁} := by simp [hσ]
  exact ((contDiffAt_of_contDiffOn_isOpen hsm (isOpen_setOf_re_lt s₁) hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ h1

lemma norm_sub_ofReal_le_div_mul_exp {f : ℂ → E} {K β s₀ s₁ : ℝ} (hsm : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁})
    (hs : s₀ < s₁) (hβ : 0 < β) (hK0 : 0 ≤ K)
    (hK : ∀ w : ℂ, w.re ≤ s₀ → ‖derivAlongReal f w‖ ≤ K * Real.exp (β * w.re)) {x y : ℝ} (hxy : x ≤ y)
    (hy : y ≤ s₀) : ‖f y - f x‖ ≤ K / β * Real.exp (β * y) := by
  have hd : ∀ σ : ℝ, σ ≤ y → HasDerivAt (fun σ : ℝ => f σ - f x) (derivAlongReal f σ) σ := fun σ hσ =>
    (hasDerivAt_comp_ofReal hsm (by linarith)).sub_const _
  have hB : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => K / β * (Real.exp (β * σ) - Real.exp (β * x)))
      (K * Real.exp (β * σ)) σ := by
    intro σ
    have := ((((hasDerivAt_id' σ).const_mul β).exp).sub_const (Real.exp (β * x))).const_mul (K / β)
    refine this.congr_deriv ?_
    field_simp
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := x) (b := y)
    (f := fun σ : ℝ => f σ - f x) (f' := fun σ => derivAlongReal f σ)
    (fun σ hσ => (hd σ hσ.2).continuousAt.continuousWithinAt)
    (fun σ hσ => (hd σ hσ.2.le).hasDerivWithinAt) (by simp) hB
    (fun σ hσ => hK σ (by simp; linarith [hσ.2]))
    (Set.right_mem_Icc.2 hxy)
  refine this.trans ?_
  have : 0 ≤ K / β * Real.exp (β * x) := by positivity
  linarith

lemma norm_sub_re_le_of_derivAlongImag_bound {f : ℂ → E} {K β s₀ s₁ : ℝ} (hsm : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁})
    (hper : ∀ w : ℂ, w.re < s₁ → f (w + 2 * Real.pi * Complex.I) = f w) (hs : s₀ < s₁)
    (hK : ∀ w : ℂ, w.re ≤ s₀ → ‖derivAlongImag f w‖ ≤ K * Real.exp (β * w.re)) {w : ℂ} (hw : w.re ≤ s₀) :
    ‖f w - f w.re‖ ≤ 2 * Real.pi * (K * Real.exp (β * w.re)) := by
  set s := w.re
  have hs' : s < s₁ := lt_of_le_of_lt hw hs
  set p : ℝ → E := fun θ => f (s + θ * Complex.I) with hp_def
  have hpp : Function.Periodic p (2 * Real.pi) := by
    intro θ
    simp only [hp_def]
    rw [← hper _ (ofReal_add_mul_I_mem_setOf_re_lt hs' θ)]
    congr 1; push_cast; ring
  obtain ⟨θ₀, hθ₀, hpθ⟩ := hpp.exists_mem_Ico₀ Real.two_pi_pos w.im
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := p) (C := K * Real.exp (β * s))
    (s := Set.Icc 0 (2 * Real.pi))
    (fun θ _ => (hasDerivAt_comp_ofReal_add_mul_I hsm hs' θ).differentiableAt)
    (fun θ _ => by
      rw [(hasDerivAt_comp_ofReal_add_mul_I hsm hs' θ).deriv]
      have := hK (s + θ * Complex.I) (by simp [s, hw])
      simpa [s] using this)
    (convex_Icc 0 (2 * Real.pi)) (Set.left_mem_Icc.2 Real.two_pi_pos.le) (Set.Ico_subset_Icc_self hθ₀)
  have hpw : p w.im = f w := by simp only [hp_def, s, Complex.re_add_im]
  have hp0 : p 0 = f s := by simp [hp_def]
  rw [← hpw, hpθ, ← hp0]
  refine hmv.trans ?_
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hθ₀.1, mul_comm]
  exact mul_le_mul_of_nonneg_right hθ₀.2.le (by
    have := hK w hw
    exact (norm_nonneg _).trans this)

end
end HalfCylinderDbarDecay
end MonopoleEquations
