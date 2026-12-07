import MonopoleEquations.RadialAndCylinderGauges.HalfCylinderDbarHypotheses
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDbarDecay
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma ofReal_add_mul_I_mem_setOf_re_lt {s s₁ : ℝ} (hs : s < s₁) (θ : ℝ) : ((s : ℂ) + θ * Complex.I) ∈ {w : ℂ | w.re < s₁} := by
  simp [hs]

lemma hasDerivAt_ofReal_add_mul_I (s θ : ℝ) : HasDerivAt (fun θ : ℝ => (s : ℂ) + θ * Complex.I) Complex.I θ := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add (s : ℂ)

lemma hasDerivAt_comp_ofReal_add_mul_I {F : ℂ → E} {s s₁ : ℝ} (hF : ContDiffOn ℝ ∞ F {w : ℂ | w.re < s₁}) (hs : s < s₁)
    (θ : ℝ) : HasDerivAt (fun θ : ℝ => F (s + θ * Complex.I)) (derivAlongImag F (s + θ * Complex.I)) θ :=
  ((contDiffAt_of_contDiffOn_isOpen hF (isOpen_setOf_re_lt s₁) (ofReal_add_mul_I_mem_setOf_re_lt hs θ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_ofReal_add_mul_I s θ)

lemma le_sqrt_mul_of_sq_le_mul_sq {x M e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (h : x ^ 2 ≤ M * e ^ 2) : x ≤ √M * e := by
  have := Real.abs_le_sqrt h
  rw [abs_of_nonneg hx, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq he] at this
  exact this

lemma exists_norm_derivAlongImag_le_exp [Fact CircleMeanDeviationL2Decay] [Fact PeriodicMeanZeroL2DerivBoundAndSupBound] [Fact LeftHalfPlaneExpBoundCalculus] (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) {a β s₀ s₁ : ℝ}
    (ha : a < 1) (hβ : 0 < β) (hβ1 : β < 1) (hs : s₀ < s₁) {h : ℂ → E} (hh : HalfCylinderDbarHypotheses J a β s₀ s₁ h) :
    ∃ K, 0 ≤ K ∧ ∀ w : ℂ, w.re ≤ s₀ → ‖derivAlongImag h w‖ ≤ K * Real.exp (β * w.re) := by
  have hu := (halfCylinderDbarHypotheses_derivAlongReal_derivAlongImag J hs hh).2
  have hdu := (halfCylinderDbarHypotheses_derivAlongReal_derivAlongImag J hs hu).2
  obtain ⟨hsm0, hper0, -, -⟩ := hh
  obtain ⟨hsm1, hper1, ⟨C1, hC1⟩, ⟨C1', hC1'⟩⟩ := hu
  obtain ⟨hsm2, hper2, ⟨C2, hC2⟩, ⟨C2', hC2'⟩⟩ := hdu
  obtain ⟨K₁, hK₁⟩ := (Fact.out : CircleMeanDeviationL2Decay) E J hJ (derivAlongImag h) a β s₀ s₁ C1 C1' ha hβ hβ1 hs hsm1 hper1 hC1 hC1'
  obtain ⟨K₂, hK₂⟩ := (Fact.out : CircleMeanDeviationL2Decay) E J hJ (derivAlongImag (derivAlongImag h)) a β s₀ s₁ C2 C2' ha hβ hβ1 hs hsm2 hper2
    hC2 hC2'
  refine ⟨√(2 * K₁ + K₂), Real.sqrt_nonneg _, fun w hw => ?_⟩
  set s := w.re
  have hs' : s < s₁ := lt_of_le_of_lt hw hs
  have hm1 := integral_derivAlongImag_eq_zero hsm0 hper0 hs'
  have hm2 := integral_derivAlongImag_eq_zero hsm1 hper1 hs'
  have b1 := hK₁ s hw
  have b2 := hK₂ s hw
  rw [hm1, smul_zero] at b1
  rw [hm2, smul_zero] at b2
  simp only [sub_zero] at b1 b2
  set p : ℝ → E := fun θ => derivAlongImag h (s + θ * Complex.I) with hp_def
  have hpd : ∀ θ : ℝ, HasDerivAt p (derivAlongImag (derivAlongImag h) (s + θ * Complex.I)) θ := hasDerivAt_comp_ofReal_add_mul_I hsm1 hs'
  have hp1 : ContDiff ℝ 1 p := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    have h0 : ContDiff ℝ 1 (fun θ : ℝ => (θ : ℂ)) := Complex.ofRealCLM.contDiff
    have hl : ContDiffAt ℝ 1 (fun θ : ℝ => (s : ℂ) + θ * Complex.I) θ :=
      contDiffAt_const.add (h0.contDiffAt.mul contDiffAt_const)
    exact ((contDiffAt_of_contDiffOn_isOpen hsm1 (isOpen_setOf_re_lt s₁) (ofReal_add_mul_I_mem_setOf_re_lt hs' θ)).of_le (by simp)).comp θ hl
  have hpp : ∀ θ, p (θ + 2 * Real.pi) = p θ := by
    intro θ
    simp only [hp_def]
    rw [← hper1 _ (ofReal_add_mul_I_mem_setOf_re_lt hs' θ)]
    congr 1; push_cast; ring
  have hW := ((Fact.out : PeriodicMeanZeroL2DerivBoundAndSupBound) E p hp1 hpp).2 w.im
  have hder : (fun θ : ℝ => ‖deriv p θ‖ ^ 2) = fun θ : ℝ => ‖derivAlongImag (derivAlongImag h) (s + θ * Complex.I)‖ ^ 2 := by
    funext θ; rw [(hpd θ).deriv]
  rw [hder] at hW
  have hpw : p w.im = derivAlongImag h w := by simp only [hp_def, s, Complex.re_add_im]
  rw [← hpw]
  apply le_sqrt_mul_of_sq_le_mul_sq (norm_nonneg _) (Real.exp_pos _).le
  calc ‖p w.im‖ ^ 2 ≤ 2 * (K₁ * Real.exp (2 * β * s)) + K₂ * Real.exp (2 * β * s) := by
        have := add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num : (0:ℝ) ≤ 2)) b2
        exact hW.trans this
    _ = (2 * K₁ + K₂) * Real.exp (β * s) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf

lemma exists_norm_derivAlongReal_derivAlongImag_le_exp [Fact CircleMeanDeviationL2Decay] [Fact PeriodicMeanZeroL2DerivBoundAndSupBound] [Fact LeftHalfPlaneExpBoundCalculus] (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) {a β s₀ s₁ : ℝ}
    (ha : a < 1) (hβ : 0 < β) (hβ1 : β < 1) (hs : s₀ < s₁) {h : ℂ → E} (hh : HalfCylinderDbarHypotheses J a β s₀ s₁ h) :
    ∃ K, 0 ≤ K ∧ ∀ w : ℂ, w.re ≤ s₀ →
      ‖derivAlongReal h w‖ ≤ K * Real.exp (β * w.re) ∧ ‖derivAlongImag h w‖ ≤ K * Real.exp (β * w.re) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_derivAlongImag_le_exp J hJ ha hβ hβ1 hs hh
  obtain ⟨-, -, -, ⟨C', hC'⟩⟩ := hh
  refine ⟨max (C' 0 + ‖J‖ * K) K, le_max_of_le_right hK0, fun w hw => ⟨?_, ?_⟩⟩
  · have e0 : derivAlongReal h w = dbar J h w + J (derivAlongImag h w) := by simp [dbar]
    have hb := hC' 0 w hw
    rw [iteratedFDerivNorm, norm_iteratedFDeriv_zero] at hb
    rw [e0]
    calc ‖dbar J h w + J (derivAlongImag h w)‖ ≤ ‖dbar J h w‖ + ‖J‖ * ‖derivAlongImag h w‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (J.le_opNorm _))
      _ ≤ C' 0 * Real.exp (β * w.re) + ‖J‖ * (K * Real.exp (β * w.re)) := by
          gcongr; exact hK w hw
      _ = (C' 0 + ‖J‖ * K) * Real.exp (β * w.re) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · exact (hK w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end
end HalfCylinderDbarDecay
end MonopoleEquations
