import MonopoleEquations.ExponentialDecay.ComponentInclusions
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma nonneg_of_expBoundedOnLeftHalfPlane {a s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (j : ℕ) : 0 ≤ C j := by
  have h0 := h j (s₀ : ℂ) (by simp)
  have h1 : 0 ≤ iteratedFDerivNorm j f (s₀ : ℂ) := norm_nonneg _
  have h2 : 0 < Real.exp (a * (s₀ : ℂ).re) := Real.exp_pos _
  by_contra hc
  replace hc := lt_of_not_ge hc
  nlinarith [mul_neg_of_neg_of_pos hc h2]

lemma of_expBoundedOnLeftHalfPlane {S : Set ℂ} {a s₁ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₁ C f) (hf : ContDiffOn ℝ ∞ f S)
    (hS : ∀ w ∈ S, w.re ≤ s₁) : ExpWeightedDerivBounds S a C f := ⟨hf, nonneg_of_expBoundedOnLeftHalfPlane h, fun j w hw => h j w (hS w hw)⟩

lemma re_le_of_mem_leftHalfPlane_log {R s₁ : ℝ} (hR : 0 < R) (hRs : R ≤ Real.exp s₁) : ∀ w ∈ leftHalfPlane (Real.log R), w.re ≤ s₁ := by
  intro w hw
  have : w.re < Real.log R := hw
  have h2 : Real.log R ≤ s₁ := by
    calc Real.log R ≤ Real.log (Real.exp s₁) := Real.log_le_log hR hRs
      _ = s₁ := Real.log_exp s₁
  linarith

lemma norm_torusVector_le (y : Fin 4 → ℝ) : ‖torusVector y‖ ≤ 4 * ‖y‖ := by
  have he : ∀ α : GaugeAlgebraBasisIndex 2 2, ‖(InfinitesimalGaugeAlgebra.basisVector α : GaugeAlgebra)‖ = 1 := fun α => by simp [InfinitesimalGaugeAlgebra.basisVector]
  have hy : ∀ i, |y i| ≤ ‖y‖ := fun i => by
    have := norm_le_pi_norm y i; rwa [Real.norm_eq_abs] at this
  unfold torusVector
  set a := y 0 • (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 1)) : GaugeAlgebra)
  set b := y 1 • (InfinitesimalGaugeAlgebra.basisVector (.inl (1, 1)) : GaugeAlgebra)
  set c := y 2 • (InfinitesimalGaugeAlgebra.basisVector (.inr 0) : GaugeAlgebra)
  set d := y 3 • (InfinitesimalGaugeAlgebra.basisVector (.inr 1) : GaugeAlgebra)
  have h1 := norm_add_le (a + b + c) d
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le a b
  have na : ‖a‖ = |y 0| := by simp [a, norm_smul, he]
  have nb : ‖b‖ = |y 1| := by simp [b, norm_smul, he]
  have nc : ‖c‖ = |y 2| := by simp [c, norm_smul, he]
  have nd : ‖d‖ = |y 3| := by simp [d, norm_smul, he]
  linarith [hy 0, hy 1, hy 2, hy 3]

lemma exp_two_coneExponent_mul_le {τ s₁ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hs₁ : 0 < s₁) (s : ℝ) (hs : s ≤ s₁) :
    Real.exp (2 * coneExponent τ * s) ≤ Real.exp (2 * s₁) * Real.exp (0 * s) := by
  rw [zero_mul, Real.exp_zero, mul_one]
  apply Real.exp_le_exp.2
  have hk0 : 0 ≤ coneExponent τ := by unfold coneExponent; linarith [hτ.1]
  have hk1 : coneExponent τ ≤ 1 := by unfold coneExponent; linarith [hτ.2]
  rcases le_total s 0 with h | h
  · nlinarith
  · nlinarith

lemma ExpWeightedDerivBounds.of_exponent_eq {S : Set ℂ} {a b : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpWeightedDerivBounds S a C f) (hab : a = b) : ExpWeightedDerivBounds S b C f :=
  hab ▸ h

lemma expWeightedDerivBounds_cylinderFrame_components (hCF : CylinderFrameFormulas) (hMZ : InterpolatedMetricFamilyProperties) (Y s₁ : ℝ) (hs₁ : 0 < s₁) (C' : ℕ → ℝ) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (R : ℝ), ‖y‖ ≤ Y → 1 < R →
    R ≤ Real.exp s₁ → ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R) →
    ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) s₁ C' (shiftedPotentialIm τ y (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (fiberPotentials (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (spinorField (toCylinderFrame c)) →
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (2 * coneExponent τ) C' (shiftedPotentialIm τ y (toCylinderFrame c)) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (fun j => Real.exp (2 * s₁) * C' j + 4 * Y) (fun w => shiftedPotentialIm τ y (toCylinderFrame c) w - torusVector y) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (fun j => ‖ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra‖ * C' j) (firstFiberPotential (toCylinderFrame c)) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (fun j => ‖ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra‖ * C' j) (secondFiberPotential (toCylinderFrame c)) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (fun j => ‖ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace)‖ *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (‖bifundamentalDoubletFirstRep.quaternionMul‖ * (2 * 1 ^ i)) * C' (j - i))
      (fun w => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (toCylinderFrame c) w)) := by
  intro τ hτ y c R hy hR hRs hc hAp hbb hph
  have hR0 : (0 : ℝ) < R := by linarith
  have hH := isOpen_leftHalfPlane (Real.log R)
  have hre := re_le_of_mem_leftHalfPlane_log hR0 hRs
  obtain ⟨sAp, s1, s3, sph⟩ := contDiffOn_toCylinderFrame_components hCF hMZ τ hτ y c R hR0 hc
  have wAp := of_expBoundedOnLeftHalfPlane hAp sAp hre
  have wbb := of_expBoundedOnLeftHalfPlane hbb (s1.prodMk s3) hre
  have wph := of_expBoundedOnLeftHalfPlane hph sph hre
  refine ⟨wAp, ?_, ?_, ?_, ?_⟩
  · have w1 := wAp.mono_weight (Real.exp_pos (2 * s₁)).le (a' := 0) fun w hw => exp_two_coneExponent_mul_le hτ hs₁ w.re (hre w hw)
    have w2 := w1.sub hH (expWeightedDerivBounds_const (S := leftHalfPlane (Real.log R)) (torusVector y))
    refine w2.mono_bound fun j => ?_
    linarith [norm_torusVector_le y]
  · exact (wbb.continuousLinearMap_comp hH (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra)).of_eqOn hH fun w _ => rfl
  · exact (wbb.continuousLinearMap_comp hH (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra)).of_eqOn hH fun w _ => rfl
  · have wq := (expWeightedDerivBounds_quaternionExpJ_mul_im hH (1 / 2) 1 (by norm_num)).continuousLinearMap_comp hH bifundamentalDoubletFirstRep.quaternionMul
    have wb := (wq.bilinear_comp hH wph (ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace))).of_exponent_eq (b := 0) (by norm_num)
    exact wb.of_eqOn hH fun w _ => by simp only [ContinuousLinearMap.id_apply]; congr 3; ring

end LogStripDerivativeBounds
end MonopoleEquations
