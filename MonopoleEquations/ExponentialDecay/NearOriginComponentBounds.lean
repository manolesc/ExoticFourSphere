import MonopoleEquations.ExponentialDecay.ExpPullbackDerivBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

def bilinearDerivConstant (L : ℝ) (C D : ℕ → ℝ) : ℕ → ℝ := fun n => L * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * D (n - i)

lemma coneExponent_mem_Icc {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : 2 / 3 ≤ coneExponent τ ∧ coneExponent τ ≤ 1 := by
  unfold coneExponent; constructor <;> linarith [hτ.1, hτ.2]

def tipBoundConstant (C' : ℕ → ℝ) : ℕ → ℝ :=
  bilinearDerivConstant ‖ContinuousLinearMap.lsmul ℝ ℝ (E := GaugeAlgebra)‖ (bilinearDerivConstant ‖ContinuousLinearMap.mul ℝ ℝ‖ (fun j => 1 ^ j) (fun j => 1 ^ j)) C'
def pairTipBoundConstant (C' : ℕ → ℝ) : ℕ → ℝ := fun j => ‖-ContinuousLinearMap.id ℝ (GaugeAlgebra × GaugeAlgebra)‖ * (‖ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra‖ * tipBoundConstant C' j) +
  ‖ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra‖ * tipBoundConstant C' j
def prodComponentConstant (C' : ℕ → ℝ) : ℕ → ℝ := fun j => ‖ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra‖ * (‖ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra‖ * C' j) +
  ‖ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra‖ * (‖ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra‖ * C' j)
def quaternionMulBoundConstant (C' : ℕ → ℝ) : ℕ → ℝ := fun j => ‖ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace)‖ *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (‖bifundamentalDoubletFirstRep.quaternionMul‖ * (2 * 1 ^ i)) * C' (j - i)

lemma expWeightedDerivBounds_components_near_origin (hCF : CylinderFrameFormulas) (hMZ : InterpolatedMetricFamilyProperties) (Y s₁ ρ₀ : ℝ) (hs₁ : 0 < s₁) (C' : ℕ → ℝ) (hρ₀ : ρ₀ ≤ 1 / 2)
    (hρ₀' : 0 < ρ₀) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (R : ℝ), ‖y‖ ≤ Y → 1 < R →
    R ≤ Real.exp s₁ → ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R) →
    ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) s₁ C' (shiftedPotentialIm τ y (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (fiberPotentials (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (spinorField (toCylinderFrame c)) →
    ExpWeightedDerivBounds (leftHalfPlane (Real.log ρ₀)) (coneExponent τ) (pairTipBoundConstant C') (fun w => (-(Real.exp (-(coneExponent τ) * w.re) * Real.sin w.im) • shiftedPotentialIm τ y (toCylinderFrame c) w,
      (Real.exp (-(coneExponent τ) * w.re) * Real.cos w.im) • shiftedPotentialIm τ y (toCylinderFrame c) w)) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log ρ₀)) 0 (prodComponentConstant C') (fun w => (firstFiberPotential (toCylinderFrame c) w, secondFiberPotential (toCylinderFrame c) w)) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log ρ₀)) 0 (quaternionMulBoundConstant C') (fun w => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (toCylinderFrame c) w)) := by
  intro τ hτ y c R hy hR hRs hc hAp hbb hph
  obtain ⟨wAp, -, w1, w3, wq⟩ := expWeightedDerivBounds_cylinderFrame_components hCF hMZ Y s₁ hs₁ C' τ hτ y c R hy hR hRs hc hAp hbb hph
  have hT := isOpen_leftHalfPlane (Real.log ρ₀)
  have hTH : leftHalfPlane (Real.log ρ₀) ⊆ leftHalfPlane (Real.log R) := fun w hw => by
    have : Real.log ρ₀ ≤ Real.log R := Real.log_le_log hρ₀' (by linarith)
    exact lt_of_lt_of_le hw this
  obtain ⟨k0, k1⟩ := coneExponent_mem_Icc hτ
  have hk : |-(coneExponent τ)| ≤ 1 := by rw [abs_neg, abs_of_pos (by linarith)]; exact k1
  have ex := expWeightedDerivBounds_exp_mul_re (S := leftHalfPlane (Real.log ρ₀)) (-(coneExponent τ)) 1 hk
  have sn := expWeightedDerivBounds_sin_mul_im (S := leftHalfPlane (Real.log ρ₀)) 1 1 (by norm_num)
  have cs := expWeightedDerivBounds_cos_mul_im (S := leftHalfPlane (Real.log ρ₀)) 1 1 (by norm_num)
  have es := (ex.bilinear_comp hT sn (ContinuousLinearMap.mul ℝ ℝ)).bilinear_comp hT (wAp.mono_set hTH) (ContinuousLinearMap.lsmul ℝ ℝ)
  have ec := (ex.bilinear_comp hT cs (ContinuousLinearMap.mul ℝ ℝ)).bilinear_comp hT (wAp.mono_set hTH) (ContinuousLinearMap.lsmul ℝ ℝ)
  have p02 := (((es.continuousLinearMap_comp hT (ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra)).continuousLinearMap_comp hT (-ContinuousLinearMap.id ℝ (GaugeAlgebra × GaugeAlgebra))).add hT
    (ec.continuousLinearMap_comp hT (ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra))).of_exponent_eq (b := coneExponent τ) (by ring)
  have p13 := ((w1.mono_set hTH).continuousLinearMap_comp hT (ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra)).add hT
    ((w3.mono_set hTH).continuousLinearMap_comp hT (ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra))
  refine ⟨p02.of_eqOn hT fun w _ => ?_, p13.of_eqOn hT fun w _ => ?_, wq.mono_set hTH⟩
  · simp [mul_one]
  · simp

end LogStripDerivativeBounds
end MonopoleEquations
