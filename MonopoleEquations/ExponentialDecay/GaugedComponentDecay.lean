import MonopoleEquations.ExponentialDecay.ReferenceConfigurationExistence
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

def shiftedPotentialReComponent (τ : ℝ) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (w : ℂ) : GaugeAlgebra :=
  -(Real.exp (-w.re) * Real.sin w.im) • (shiftedPotentialIm τ y (toCylinderFrame c) w - torusVector y)
def shiftedPotentialImComponent (τ : ℝ) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (w : ℂ) : GaugeAlgebra :=
  (Real.exp (-w.re) * Real.cos w.im) • (shiftedPotentialIm τ y (toCylinderFrame c) w - torusVector y)
def gaugedReComponent (τ : ℝ) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAlgebra :=
  InfinitesimalGaugeAlgebra.adjointAction (k (Complex.exp w)) (shiftedPotentialReComponent τ y c w) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal k (Complex.exp w) * star (k (Complex.exp w))) -
    (radialCutoff (Complex.exp w) * (Real.exp (-w.re) * Real.sin w.im)) • torusVector y
def gaugedImComponent (τ : ℝ) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAlgebra :=
  InfinitesimalGaugeAlgebra.adjointAction (k (Complex.exp w)) (shiftedPotentialImComponent τ y c w) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag k (Complex.exp w) * star (k (Complex.exp w))) +
    (radialCutoff (Complex.exp w) * (Real.exp (-w.re) * Real.cos w.im)) • torusVector y
def gaugedFirstFiberPotential (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAlgebra :=
  InfinitesimalGaugeAlgebra.adjointAction (k (Complex.exp w)) (firstFiberPotential (toCylinderFrame c) w) - ((1 - radialCutoff (Complex.exp w)) * Real.tanh (Complex.exp w).re / 2) • diagonalBasisSum
def gaugedSecondFiberPotential (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAlgebra :=
  InfinitesimalGaugeAlgebra.adjointAction (k (Complex.exp w)) (secondFiberPotential (toCylinderFrame c) w) - ((1 - radialCutoff (Complex.exp w)) * Real.tanh (Complex.exp w).im / 2) • diagonalBasisSum
def gaugedSpinor (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : MatterSpace :=
  bifundamentalDoubletFirstRep.groupAction (k (Complex.exp w)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (toCylinderFrame c) w)) - (1 - radialCutoff (Complex.exp w)) • basePointSpinor
def cylinderComponents (τ : ℝ) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (w : ℂ) : GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace :=
  (shiftedPotentialReComponent τ y c w, shiftedPotentialImComponent τ y c w, firstFiberPotential (toCylinderFrame c) w, secondFiberPotential (toCylinderFrame c) w, bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (toCylinderFrame c) w))

lemma exp_zero_mul_le_exp_mul_exp_neg {s₁ R : ℝ} (hR : 0 < R) (hRs : R ≤ Real.exp s₁) :
    ∀ w ∈ leftHalfPlane (Real.log R), Real.exp (0 * w.re) ≤ Real.exp s₁ * Real.exp (-1 * w.re) := by
  intro w hw
  have := re_le_of_mem_leftHalfPlane_log hR hRs w hw
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

lemma expWeightedDerivBounds_gaugedComponents_decay (hCF : CylinderFrameFormulas) (hMZ : InterpolatedMetricFamilyProperties) (hSA : SeedReferenceProperties) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (Y s₁ : ℝ) (hs₁ : 0 < s₁)
    (C' : ℕ → ℝ) : ∃ C0 C2 C1 C3 Cs Cm : ℕ → ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (y : Fin 4 → ℝ) (c : ℂ → FieldSpace)
    (k : ℂ → GaugeAmbientAlgebra 2 2) (R : ℝ), ‖y‖ ≤ Y → 1 < R → R ≤ Real.exp s₁ → ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R) →
    IsSmoothUnitaryGauge (ball 0 R) k → (∀ j, IteratedFDerivBoundedOn j (C' j) k (ball 0 R)) →
    ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) s₁ C' (shiftedPotentialIm τ y (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (fiberPotentials (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (spinorField (toCylinderFrame c)) →
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) C0 (gaugedReComponent τ y c k) ∧ ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) C2 (gaugedImComponent τ y c k) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) C1 (gaugedFirstFiberPotential c k) ∧ ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) C3 (gaugedSecondFiberPotential c k) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) Cs (gaugedSpinor c k) ∧ ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) Cm (cylinderComponents τ y c) := by
  obtain ⟨M, r1, r3, rs, rχ⟩ := exists_referenceConfiguration_terms hMZ hSA
  obtain ⟨CAd, hAd⟩ := exists_expWeightedDerivBounds_comp (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra 2 2 → GaugeAlgebra →L[ℝ] GaugeAlgebra) InfinitesimalGaugeAlgebra.contDiff_adjointAction |C' 0| (expPullbackConstant s₁ C')
  obtain ⟨CAc, hAc⟩ := exists_expWeightedDerivBounds_comp bifundamentalDoubletFirstRep.groupAction hV.contDiff_groupAction |C' 0| (expPullbackConstant s₁ C')
  exact ⟨_, _, _, _, _, _, fun τ hτ y c k R hy hR hRs hc hk hkC hAp hbb hph => by
    have hR0 : (0 : ℝ) < R := by linarith
    have hH := isOpen_leftHalfPlane (Real.log R)
    obtain ⟨-, wApt, w1, w3, wq⟩ := expWeightedDerivBounds_cylinderFrame_components hCF hMZ Y s₁ hs₁ C' τ hτ y c R hy hR hRs hc hAp hbb hph
    obtain ⟨wK, wK1, wK2⟩ := expWeightedDerivBounds_gauge_comp_exp s₁ C' k R hR0 hRs hk hkC
    have hKn : ∀ w ∈ leftHalfPlane (Real.log R), ‖k (Complex.exp w)‖ ≤ |C' 0| := fun w hw => by
      have := hkC 0 0 le_rfl (Complex.exp w) (exp_mem_puncturedPlane_inter_ball hR0 hw).2
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_abs_self _)
    have wAd := hAd _ _ hH wK hKn
    have wAc := hAc _ _ hH wK hKn
    have wχ := rχ.comp_exp_leftHalfPlane s₁ R hR0 hRs
    have hr := exp_zero_mul_le_exp_mul_exp_neg hR0 hRs
    have hs0 := (Real.exp_pos s₁).le
    have e := expWeightedDerivBounds_exp_mul_re (S := leftHalfPlane (Real.log R)) (-1) 1 (by norm_num)
    have sn := expWeightedDerivBounds_sin_mul_im (S := leftHalfPlane (Real.log R)) 1 1 (by norm_num)
    have cs := expWeightedDerivBounds_cos_mul_im (S := leftHalfPlane (Real.log R)) 1 1 (by norm_num)
    have es' := e.bilinear_comp hH sn (ContinuousLinearMap.mul ℝ ℝ)
    have es : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (fun w => Real.exp (-w.re) * Real.sin w.im) :=
      (es'.of_exponent_eq (b := -1) (by ring)).of_eqOn hH fun w _ => by simp
    have ec' := e.bilinear_comp hH cs (ContinuousLinearMap.mul ℝ ℝ)
    have ec : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (fun w => Real.exp (-w.re) * Real.cos w.im) :=
      (ec'.of_exponent_eq (b := -1) (by ring)).of_eqOn hH fun w _ => by simp
    have wAt : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (shiftedPotentialReComponent τ y c) :=
      (((es.bilinear_comp hH wApt (ContinuousLinearMap.lsmul ℝ ℝ)).continuousLinearMap_comp hH (-ContinuousLinearMap.id ℝ GaugeAlgebra)).of_exponent_eq
        (b := -1) (by ring)).of_eqOn hH fun w _ => by simp [shiftedPotentialReComponent] <;> module
    have wAh : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (shiftedPotentialImComponent τ y c) :=
      ((ec.bilinear_comp hH wApt (ContinuousLinearMap.lsmul ℝ ℝ)).of_exponent_eq (b := -1) (by ring)).of_eqOn hH
        fun w _ => by simp [shiftedPotentialImComponent]
    have w4Y : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (fun _ => 4 * Y) (fun _ => torusVector y) :=
      (expWeightedDerivBounds_const (torusVector y)).mono_bound fun _ => by linarith [norm_torusVector_le y]
    have wTY0 : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _
        (fun w => (radialCutoff (Complex.exp w) * (Real.exp (-w.re) * Real.sin w.im)) • torusVector y) :=
      (((wχ.bilinear_comp hH es (ContinuousLinearMap.mul ℝ ℝ)).bilinear_comp hH w4Y (ContinuousLinearMap.lsmul ℝ ℝ)).of_exponent_eq
        (b := -1) (by ring)).of_eqOn hH fun w _ => by simp
    have wTY2 : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _
        (fun w => (radialCutoff (Complex.exp w) * (Real.exp (-w.re) * Real.cos w.im)) • torusVector y) :=
      (((wχ.bilinear_comp hH ec (ContinuousLinearMap.mul ℝ ℝ)).bilinear_comp hH w4Y (ContinuousLinearMap.lsmul ℝ ℝ)).of_exponent_eq
        (b := -1) (by ring)).of_eqOn hH fun w _ => by simp
    have wAdAt : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (fun w => InfinitesimalGaugeAlgebra.adjointAction (k (Complex.exp w)) (shiftedPotentialReComponent τ y c w)) :=
      ((wAd.bilinear_comp hH wAt (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra))).of_exponent_eq (b := -1) (by ring)).of_eqOn hH
        fun w _ => by simp
    have wAdAh : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (fun w => InfinitesimalGaugeAlgebra.adjointAction (k (Complex.exp w)) (shiftedPotentialImComponent τ y c w)) :=
      ((wAd.bilinear_comp hH wAh (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra))).of_exponent_eq (b := -1) (by ring)).of_eqOn hH
        fun w _ => by simp
    have wKS1 : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _
        (fun w => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal k (Complex.exp w) * star (k (Complex.exp w)))) :=
      ((((wK1.bilinear_comp hH (wK.continuousLinearMap_comp hH GaugeAlgebraBracketFormulas.starCLM) (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2))).continuousLinearMap_comp hH
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra).of_exponent_eq (b := 0) (by ring)).mono_weight hs0 hr).of_eqOn hH fun w _ => by simp [GaugeAlgebraBracketFormulas.starCLM_apply]
    have wKS2 : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _
        (fun w => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag k (Complex.exp w) * star (k (Complex.exp w)))) :=
      ((((wK2.bilinear_comp hH (wK.continuousLinearMap_comp hH GaugeAlgebraBracketFormulas.starCLM) (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2))).continuousLinearMap_comp hH
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra).of_exponent_eq (b := 0) (by ring)).mono_weight hs0 hr).of_eqOn hH fun w _ => by simp [GaugeAlgebraBracketFormulas.starCLM_apply]
    have wFst : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (gaugedFirstFiberPotential c k) :=
      (((((wAd.bilinear_comp hH w1 (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra))).of_exponent_eq (b := 0) (by ring)).sub hH
        (r1.comp_exp_leftHalfPlane s₁ R hR0 hRs)).mono_weight hs0 hr)).of_eqOn hH fun w _ => by simp [gaugedFirstFiberPotential]
    have wSnd : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (gaugedSecondFiberPotential c k) :=
      (((((wAd.bilinear_comp hH w3 (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra))).of_exponent_eq (b := 0) (by ring)).sub hH
        (r3.comp_exp_leftHalfPlane s₁ R hR0 hRs)).mono_weight hs0 hr)).of_eqOn hH fun w _ => by simp [gaugedSecondFiberPotential]
    have wVs : ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) (-1) _ (gaugedSpinor c k) :=
      (((((wAc.bilinear_comp hH wq (ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace))).of_exponent_eq (b := 0) (by ring)).sub hH
        (rs.comp_exp_leftHalfPlane s₁ R hR0 hRs)).mono_weight hs0 hr)).of_eqOn hH fun w _ => by simp [gaugedSpinor]
    have a1' := w1.mono_weight hs0 hr
    have a3' := w3.mono_weight hs0 hr
    have q' := wq.mono_weight hs0 hr
    have i4 := (a3'.continuousLinearMap_comp hH (ContinuousLinearMap.inl ℝ GaugeAlgebra MatterSpace)).add hH (q'.continuousLinearMap_comp hH (ContinuousLinearMap.inr ℝ GaugeAlgebra MatterSpace))
    have i3 := (a1'.continuousLinearMap_comp hH (ContinuousLinearMap.inl ℝ GaugeAlgebra (GaugeAlgebra × MatterSpace))).add hH
      (i4.continuousLinearMap_comp hH (ContinuousLinearMap.inr ℝ GaugeAlgebra (GaugeAlgebra × MatterSpace)))
    have i2 := (wAh.continuousLinearMap_comp hH (ContinuousLinearMap.inl ℝ GaugeAlgebra (GaugeAlgebra × GaugeAlgebra × MatterSpace))).add hH
      (i3.continuousLinearMap_comp hH (ContinuousLinearMap.inr ℝ GaugeAlgebra (GaugeAlgebra × GaugeAlgebra × MatterSpace)))
    have i1 := (wAt.continuousLinearMap_comp hH (ContinuousLinearMap.inl ℝ GaugeAlgebra (GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace))).add hH
      (i2.continuousLinearMap_comp hH (ContinuousLinearMap.inr ℝ GaugeAlgebra (GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace)))
    refine ⟨(wAdAt.sub hH wKS1).sub hH wTY0, (wAdAh.sub hH wKS2).add hH wTY2, wFst, wSnd, wVs,
      i1.of_eqOn hH fun w _ => by simp [cylinderComponents]⟩⟩

end LogStripDerivativeBounds
end MonopoleEquations
