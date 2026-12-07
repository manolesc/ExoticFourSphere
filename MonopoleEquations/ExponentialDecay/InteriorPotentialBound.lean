import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace WeightedSubsolutionBound

def MaximumPrincipleWithConstants (Λ R C : ℝ) : Prop := 0 ≤ C ∧ ∀ (N f : ℂ → ℝ) (M B K : ℝ), 0 ≤ K →
  ContDiffOn ℝ 1 N (puncturedPlane ∩ ball 0 (R + 1)) → ContDiffOn ℝ 2 f (puncturedPlane ∩ ball 0 (R + 1)) →
  (∀ z ∈ puncturedPlane ∩ ball 0 (R + 1), 1 ≤ Λ * N z ∧ |derivAlongReal N z| + |derivAlongImag N z| ≤ Λ * ‖z‖) →
  (∃ S, ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → f z ≤ S) → (∀ z : ℂ, ‖z‖ = R → f z ≤ B) →
  (∀ z ∈ puncturedPlane, ‖z‖ < R → M < f z → -K ≤ divWeightedGrad N f z) → ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → f z ≤ max M B + C * K

theorem natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem couplingWeightedInner_self_le {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 1 / 2 ≤ t f) (ξ : GaugeAlgebra) : couplingWeightedInner t ξ ξ ≤ 2 * ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  unfold couplingWeightedInner
  refine Finset.sum_le_sum fun α _ => ?_
  have h := ht α.factor
  rw [Real.norm_eq_abs, sq_abs, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg (ξ α)) (sub_nonneg.2 h)]

theorem norm_sq_le_mul_couplingWeightedInner {t : GaugeFactor 2 2 → ℝ} {T : ℝ} (ht : ∀ f, 1 / 2 ≤ t f ∧ t f ≤ T) (ξ : GaugeAlgebra) :
    ‖ξ‖ ^ 2 ≤ T * couplingWeightedInner t ξ ξ := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold couplingWeightedInner
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨h1, h2⟩ := ht α.factor
  have h0 : 0 < t α.factor := by linarith
  rw [Real.norm_eq_abs, sq_abs]
  have h3 : 1 ≤ T / t α.factor := (one_le_div h0).2 h2
  have e : T * (ξ α * ξ α / t α.factor) = T / t α.factor * ξ α ^ 2 := by ring
  rw [e]
  nlinarith [sq_nonneg (ξ α)]

theorem fderiv_log_comp_apply {A : ℂ → ℝ} {z : ℂ} (hz : DifferentiableAt ℝ A z) (h0 : A z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun x => Real.log (A x)) z v = fderiv ℝ A z v / A z := by
  rw [(hz.hasFDerivAt.log h0).fderiv]
  simp [div_eq_inv_mul]

theorem fderiv_div_apply_eq_mul_fderiv_log_sub {A B : ℂ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hA1 : ∀ z, 1 ≤ A z)
    (hB1 : ∀ z, 1 ≤ B z) (z : ℂ) (v : ℂ) :
    fderiv ℝ (fun x => B x / A x) z v = B z / A z *
      (fderiv ℝ (fun x => Real.log (B x)) z v - fderiv ℝ (fun x => Real.log (A x)) z v) := by
  have hne : ∀ x, A x ≠ 0 := fun x => ne_of_gt (by linarith [hA1 x])
  have hneB : B z ≠ 0 := ne_of_gt (by linarith [hB1 z])
  have dA : DifferentiableAt ℝ A z := (hA.differentiable (by simp)) z
  have dB : DifferentiableAt ℝ B z := (hB.differentiable (by simp)) z
  have dN : DifferentiableAt ℝ (fun x => B x / A x) z :=
    ((hB.div hA hne).differentiable (by simp)) z
  have hm := (dN.hasFDerivAt.mul dA.hasFDerivAt).fderiv
  have e : ((fun x => B x / A x) * A) = B := funext fun x => div_mul_cancel₀ _ (hne x)
  rw [e] at hm
  have h2 := congrArg (fun L => L v) hm
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [fderiv_log_comp_apply dA (hne z), fderiv_log_comp_apply dB hneB]
  have hz := hne z
  field_simp
  field_simp at h2
  linarith

theorem coshWeight_le_cosh_sq_of_norm_le {z : ℂ} {S : ℝ} (h : ‖z‖ ≤ S) : coshWeight z ≤ Real.cosh S ^ 2 := by
  have hS : 0 ≤ S := (norm_nonneg z).trans h
  have h1 : Real.cosh z.re ≤ Real.cosh S := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg hS]; exact (Complex.abs_re_le_norm z).trans h)
  have h2 : Real.cosh z.im ≤ Real.cosh S := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg hS]; exact (Complex.abs_im_le_norm z).trans h)
  have h3 := Real.cosh_pos z.im
  have h4 := Real.cosh_pos S
  unfold coshWeight
  nlinarith

theorem exists_uniform_bound_warpedMetric [Fact InterpolatedMetricFamilyProperties] : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
    |derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z| ≤ D * ‖z‖ := by
  obtain ⟨C, hC⟩ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.2.2.1 0
  refine ⟨4 * |C|, by positivity, fun τ hτ z => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, h5⟩ := hC τ hτ z
  simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2 h3 h4
  have hCa := le_abs_self C
  have hn := norm_nonneg z
  have ha := abs_nonneg C
  rcases le_total ‖z‖ 1 with h | h
  · have := h5 h
    nlinarith [mul_le_mul_of_nonneg_right hCa hn, mul_nonneg ha hn]
  · nlinarith

theorem norm_potential_le_of_subsolution {R C G D T M : ℝ} (hPM : MaximumPrincipleWithConstants (G + G * D) R C) (hG : 1 ≤ G) (hD : 0 ≤ D)
    {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 1 / 2 ≤ t f ∧ t f ≤ T) {A B : ℂ → ℝ} {a : ℂ → GaugeAlgebra} {p : ℂ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hA1 : ∀ z, 1 ≤ A z) (hB1 : ∀ z, 1 ≤ B z)
    (hAG : ∀ z : ℂ, ‖z‖ < R + 1 → A z ≤ G) (hBle : ∀ z : ℂ, ‖z‖ < R + 1 → B z ≤ G)
    (hl : ∀ z : ℂ, |derivAlongReal (fun x => Real.log (A x)) z| + |derivAlongImag (fun x => Real.log (A x)) z| +
      |derivAlongReal (fun x => Real.log (B x)) z| + |derivAlongImag (fun x => Real.log (B x)) z| ≤ D * ‖z‖)
    (ha : ContDiffOn ℝ ∞ a puncturedPlane) (hbd : ∃ S, ∀ z ∈ puncturedPlane, ‖z‖ ≤ 1 → ‖a z‖ ≤ S)
    (hc : ∀ z : ℂ, ‖z‖ = R → ‖a z‖ ≤ M) (hp : ∀ z ∈ puncturedPlane, ‖z‖ < R + 1 → 0 ≤ p z ∧ p z ≤ M)
    (hsub : ∀ z ∈ puncturedPlane ∩ ball 0 (R + 1), -(B z / A z * (derivAlongReal A z ^ 2 + derivAlongImag A z ^ 2) * p z ^ 2) ≤
      divWeightedGrad (fun x => B x / A x) (fun x => couplingWeightedInner t (A x • a x) (A x • a x)) z) :
    ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → ‖a z‖ ≤
      1 + T * (max 0 (2 * (G * M) ^ 2) + C * (G * (G * (D * (R + 1))) ^ 2 * M ^ 2)) := by
  obtain ⟨hC0, hPM⟩ := hPM
  have hG0 : 0 ≤ G := by linarith
  have hT : 0 ≤ T := by linarith [(ht (Sum.inl 0)).1, (ht (Sum.inl 0)).2]
  have hAne : ∀ x, A x ≠ 0 := fun x => ne_of_gt (by linarith [hA1 x])
  have hBne : ∀ x, B x ≠ 0 := fun x => ne_of_gt (by linarith [hB1 x])
  set f : ℂ → ℝ := fun x => couplingWeightedInner t (A x • a x) (A x • a x) with hf
  have hfb : ∀ z : ℂ, ‖z‖ < R + 1 → ∀ s, ‖a z‖ ≤ s → f z ≤ 2 * (G * s) ^ 2 := by
    intro z hz s hs
    have h1 : ‖A z • a z‖ ≤ G * s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hA1 z])]
      exact mul_le_mul (hAG z hz) hs (norm_nonneg _) hG0
    have h2 := couplingWeightedInner_self_le (fun f => (ht f).1) (A z • a z)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    show couplingWeightedInner t (A z • a z) (A z • a z) ≤ _
    linarith
  have hNs : ContDiff ℝ ∞ (fun x => B x / A x) := hB.div hA hAne
  have hfs : ContDiffOn ℝ ∞ f puncturedPlane := by
    have hs : ContDiffOn ℝ ∞ (fun x => A x • a x) puncturedPlane := hA.contDiffOn.smul ha
    have hco : ∀ α : GaugeAlgebraBasisIndex 2 2, ContDiffOn ℝ ∞ (fun x => (A x • a x) α) puncturedPlane := fun α =>
      (EuclideanSpace.proj α : GaugeAlgebra →L[ℝ] ℝ).contDiff.comp_contDiffOn hs
    unfold couplingWeightedInner at hf
    rw [hf]
    exact ContDiffOn.sum fun α _ => ((hco α).mul (hco α)).div_const _
  have hS : ∃ S, ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → ‖a z‖ ≤ S := by
    obtain ⟨S₁, hS₁⟩ := hbd
    have hK : IsCompact (closedBall (0 : ℂ) R \ ball 0 1) := (isCompact_closedBall _ _).diff isOpen_ball
    have hsub' : closedBall (0 : ℂ) R \ ball 0 1 ⊆ puncturedPlane := by
      rintro z ⟨-, hz⟩ h0
      apply hz
      have : z = 0 := h0
      simp [this]
    obtain ⟨S₂, hS₂⟩ := hK.bddAbove_image ((ha.continuousOn.mono hsub').norm)
    refine ⟨max S₁ S₂, fun z hz hzR => ?_⟩
    rcases le_or_gt ‖z‖ 1 with h | h
    · exact (hS₁ z hz h).trans (le_max_left _ _)
    · refine le_trans (hS₂ ⟨z, ⟨by simpa using hzR, by simpa using h.le⟩, rfl⟩) (le_max_right _ _)
  obtain ⟨S, hS⟩ := hS
  set E := D * (R + 1) with hE
  set K := G * (G * E) ^ 2 * M ^ 2 with hK
  have hmain := hPM (fun x => B x / A x) f 0 (2 * (G * M) ^ 2) K (by positivity)
    (hNs.contDiffOn.of_le (by exact_mod_cast le_top)) (((hfs.mono Set.inter_subset_left)).of_le (by exact_mod_cast natCast_le_top 2)) ?_
    ⟨2 * (G * S) ^ 2, fun z hz h => hfb z (by linarith) S (hS z hz h)⟩
    (fun z hz => hfb z (by linarith) M (hc z hz)) ?_
  · intro z hz hzR
    have h1 := hmain z hz hzR
    have h2 := norm_sq_le_mul_couplingWeightedInner ht (A z • a z)
    have h3 : ‖a z‖ ^ 2 ≤ ‖A z • a z‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hA1 z])]
      nlinarith [hA1 z, norm_nonneg (a z)]
    have h4 : ‖a z‖ ^ 2 ≤ T * (max 0 (2 * (G * M) ^ 2) + C * K) :=
      (h3.trans h2).trans (mul_le_mul_of_nonneg_left h1 hT)
    nlinarith [sq_nonneg (‖a z‖ - 1), norm_nonneg (a z)]
  · intro z hz
    have hz' : ‖z‖ < R + 1 := by simpa using hz.2
    have hA0 : 0 < A z := by linarith [hA1 z]
    have hlow : 1 ≤ G * (B z / A z) := by
      rw [← mul_div_assoc, le_div_iff₀ hA0]
      nlinarith [hAG z hz', hB1 z]
    have hup : B z / A z ≤ G := by
      rw [div_le_iff₀ hA0]
      nlinarith [hBle z hz', hA1 z]
    have hN0 : 0 < B z / A z := div_pos (by linarith [hB1 z]) hA0
    have hn := norm_nonneg z
    constructor
    · show 1 ≤ (G + G * D) * (B z / A z)
      nlinarith [mul_nonneg (mul_nonneg hG0 hD) hN0.le]
    · have e1 : derivAlongReal (fun x => B x / A x) z = B z / A z *
          (derivAlongReal (fun x => Real.log (B x)) z - derivAlongReal (fun x => Real.log (A x)) z) :=
        fderiv_div_apply_eq_mul_fderiv_log_sub hA hB hA1 hB1 z 1
      have e2 : derivAlongImag (fun x => B x / A x) z = B z / A z *
          (derivAlongImag (fun x => Real.log (B x)) z - derivAlongImag (fun x => Real.log (A x)) z) :=
        fderiv_div_apply_eq_mul_fderiv_log_sub hA hB hA1 hB1 z Complex.I
      rw [e1, e2, abs_mul, abs_mul, abs_of_pos hN0, ← mul_add]
      have h1 := abs_sub (derivAlongReal (fun x => Real.log (B x)) z) (derivAlongReal (fun x => Real.log (A x)) z)
      have h2 := abs_sub (derivAlongImag (fun x => Real.log (B x)) z) (derivAlongImag (fun x => Real.log (A x)) z)
      have h3 := hl z
      have h4 : |derivAlongReal (fun x => Real.log (B x)) z - derivAlongReal (fun x => Real.log (A x)) z| +
          |derivAlongImag (fun x => Real.log (B x)) z - derivAlongImag (fun x => Real.log (A x)) z| ≤ D * ‖z‖ := by linarith
      have h5 : 0 ≤ D * ‖z‖ := by positivity
      calc _ ≤ G * (D * ‖z‖) := mul_le_mul hup h4 (by positivity) hG0
        _ ≤ _ := by nlinarith [mul_nonneg hG0 hn]
  · intro z hz hzR _
    have hz' : ‖z‖ < R + 1 := by linarith
    have h0 := hsub z ⟨hz, by simpa using hz'⟩
    have hA0 : 0 < A z := by linarith [hA1 z]
    have hup : B z / A z ≤ G := by
      rw [div_le_iff₀ hA0]
      nlinarith [hBle z hz', hA1 z]
    have hN0 : 0 < B z / A z := div_pos (by linarith [hB1 z]) hA0
    have dA : DifferentiableAt ℝ A z := (hA.differentiable (by simp)) z
    have e1 : derivAlongReal (fun x => Real.log (A x)) z = derivAlongReal A z / A z := fderiv_log_comp_apply dA (hAne z) 1
    have e2 : derivAlongImag (fun x => Real.log (A x)) z = derivAlongImag A z / A z := fderiv_log_comp_apply dA (hAne z) Complex.I
    have h3 := hl z
    have h5 : D * ‖z‖ ≤ E := mul_le_mul_of_nonneg_left hz'.le hD
    obtain ⟨u, hu⟩ : ∃ u, u = derivAlongReal (fun x => Real.log (A x)) z := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = derivAlongImag (fun x => Real.log (A x)) z := ⟨_, rfl⟩
    have hdt : derivAlongReal A z = A z * u := by rw [hu, e1]; field_simp
    have hdh : derivAlongImag A z = A z * v := by rw [hv, e2]; field_simp
    have h6 : |u| + |v| ≤ E := by
      rw [hu, hv]
      linarith [abs_nonneg (derivAlongReal (fun x => Real.log (B x)) z), abs_nonneg (derivAlongImag (fun x => Real.log (B x)) z)]
    have hE0 : 0 ≤ E := le_trans (by positivity) h6
    have h7 : u ^ 2 + v ^ 2 ≤ E ^ 2 := by
      have : (|u| + |v|) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
      nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]
    have h8 : derivAlongReal A z ^ 2 + derivAlongImag A z ^ 2 ≤ (G * E) ^ 2 := by
      have h9 : A z ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hA0.le (hAG z hz') 2
      rw [hdt, hdh, mul_pow, mul_pow, mul_pow, ← mul_add]
      exact mul_le_mul h9 h7 (by positivity) (by positivity)
    obtain ⟨hp0, hp1⟩ := hp z hz hz'
    have h10 : p z ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hp0 hp1 2
    have h11 : B z / A z * (derivAlongReal A z ^ 2 + derivAlongImag A z ^ 2) * p z ^ 2 ≤ K :=
      mul_le_mul (mul_le_mul hup h8 (by positivity) hG0) h10 (by positivity) (by positivity)
    linarith

end WeightedSubsolutionBound
open WeightedSubsolutionBound

theorem interiorPotentialBound_holds [Fact PuncturedDiscMaximumPrinciple] [Fact FiberPotentialSubsolution] [Fact GaugeInvariantBoundsNearPuncture] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] : InteriorPotentialBound := by
  intro t₀ t' h1 h2 M R hR
  have hR0 : 0 < R := by linarith
  obtain ⟨D, hD, hDu⟩ := exists_uniform_bound_warpedMetric
  set G := Real.cosh (R + 1) ^ 2 with hGd
  have hG : 1 ≤ G := by
    have := Real.one_le_cosh (R + 1)
    rw [hGd]; nlinarith
  obtain ⟨C, hC⟩ : ∃ C, MaximumPrincipleWithConstants (G + G * D) R C := (Fact.out : PuncturedDiscMaximumPrinciple) (G + G * D) R hR0
  set T := 1 + t₀ + t' with hTd
  have ht : ∀ f, 1 / 2 ≤ doubletCouplings t₀ t' f ∧ doubletCouplings t₀ t' f ≤ T := by
    rintro (f | f) <;> fin_cases f <;> simp [doubletCouplings, hTd] <;> (try constructor) <;> linarith
  refine ⟨1 + T * (max 0 (2 * (G * M) ^ 2) + C * (G * (G * (D * (R + 1))) ^ 2 * M ^ 2)), ?_⟩
  intro τ y c hg hw heq hcirc
  have hτ := hg.mem_unitInterval
  obtain ⟨hreg, hPs, hQs, -, hall⟩ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ
  have hP1 : ∀ z, 1 ≤ (warpedMetric τ).firstFiberWarp z := fun z => (hall z).2.2.2.2.1
  have hQ1 : ∀ z, 1 ≤ (warpedMetric τ).secondFiberWarp z := fun z => (hall z).2.2.2.2.2.1
  have hWl : ∀ z : ℂ, ‖z‖ < R + 1 → (warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z ≤ G := fun z hz =>
    ((hall z).2.2.2.2.2.2.1).trans (coshWeight_le_cosh_sq_of_norm_le hz.le)
  have hPG : ∀ z : ℂ, ‖z‖ < R + 1 → (warpedMetric τ).firstFiberWarp z ≤ G := fun z hz => by
    nlinarith [hWl z hz, hP1 z, hQ1 z]
  have hQG : ∀ z : ℂ, ‖z‖ < R + 1 → (warpedMetric τ).secondFiberWarp z ≤ G := fun z hz => by
    nlinarith [hWl z hz, hP1 z, hQ1 z]
  have hc : ContDiffOn ℝ ∞ c puncturedPlane := by
    have h3 := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 τ hτ y).1
    have h4 : ContDiffOn ℝ ∞ (c - referenceConfiguration τ y) puncturedPlane := WeightedVariation.contDiffOn hw
    exact (h4.add h3).congr fun z _ => by simp
  have ha1 : ContDiffOn ℝ ∞ (firstFiberPotential c) puncturedPlane :=
    ((piLpProj GaugeAlgebra (1 : Fin 4)) ∘L (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).contDiff.comp_contDiffOn hc
  have ha3 : ContDiffOn ℝ ∞ (secondFiberPotential c) puncturedPlane :=
    ((piLpProj GaugeAlgebra (3 : Fin 4)) ∘L (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).contDiff.comp_contDiffOn hc
  obtain ⟨S, hS⟩ := (Fact.out : GaugeInvariantBoundsNearPuncture) t₀ t' h1 h2 τ y c hg hw
    (fun z hz h => (heq z hz (by linarith)).1)
  have hU : (warpedMetric τ).IsSmoothPositiveOn (puncturedPlane ∩ ball 0 (R + 1)) :=
    ⟨hreg.isOpen.inter isOpen_ball, hreg.contDiffOn_logConformalFactor.mono Set.inter_subset_left, hreg.contDiffOn_firstFiberWarp.mono Set.inter_subset_left,
      hreg.contDiffOn_secondFiberWarp.mono Set.inter_subset_left, fun z hz => hreg.fiberWarps_pos z hz.1⟩
  have hsub := (Fact.out : FiberPotentialSubsolution) (warpedMetric τ) _ hU t₀ t' h1 h2 c (hc.mono Set.inter_subset_left)
    (fun z hz => (heq z hz.1 (by simpa using hz.2)).1)
  have hp : ∀ z ∈ puncturedPlane, ‖z‖ < R + 1 → 0 ≤ ‖spinorField c z‖ ∧ ‖spinorField c z‖ ≤ M := fun z hz h =>
    ⟨norm_nonneg _, (heq z hz h).2⟩
  intro z hz hzR
  constructor
  · exact norm_potential_le_of_subsolution hC hG hD ht hPs hQs hP1 hQ1 hPG hQG (fun z => hDu τ hτ z) ha1
      ⟨S, fun z hz h => (hS z hz h).2.1⟩ (fun z h => (hcirc z h).1) hp (fun z hz => (hsub z hz).1) z hz hzR
  · exact norm_potential_le_of_subsolution hC hG hD ht hQs hPs hQ1 hP1 hQG hPG
      (fun z => by
        have := hDu τ hτ z
        show |derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z| ≤ D * ‖z‖
        linarith) ha3
      ⟨S, fun z hz h => (hS z hz h).2.2.1⟩ (fun z h => (hcirc z h).2) hp (fun z hz => (hsub z hz).2) z hz hzR

instance instFactInteriorPotentialBound
    [Fact PuncturedDiscMaximumPrinciple] [Fact FiberPotentialSubsolution] [Fact GaugeInvariantBoundsNearPuncture] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] : Fact InteriorPotentialBound :=
  ⟨interiorPotentialBound_holds⟩
end MonopoleEquations
