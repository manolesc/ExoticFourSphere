import MonopoleEquations.BubblingCompactness.RescaledFrame
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescaling

def affineMeasurableEquiv (x₀ : RealFourSpace) (ρ : ℝ) (h : ρ ≠ 0) : RealFourSpace ≃ᵐ RealFourSpace :=
  ((Homeomorph.smulOfNeZero ρ h).trans (Homeomorph.addLeft x₀)).toMeasurableEquiv

theorem affineMeasurableEquiv_apply (x₀ : RealFourSpace) (ρ : ℝ) (h : ρ ≠ 0) (y : RealFourSpace) : affineMeasurableEquiv x₀ ρ h y = x₀ + ρ • y := rfl

theorem map_affineMeasurableEquiv_volume (x₀ : RealFourSpace) (ρ : ℝ) (h : ρ ≠ 0) :
    Measure.map (affineMeasurableEquiv x₀ ρ h) (volume : Measure RealFourSpace) =
      ENNReal.ofReal (|ρ ^ 4|⁻¹) • (volume : Measure RealFourSpace) := by
  have h1 : ⇑(affineMeasurableEquiv x₀ ρ h) = (fun z : RealFourSpace => x₀ + z) ∘ (fun y : RealFourSpace => ρ • y) := rfl
  have h2 := Measure.map_addHaar_smul (volume : Measure RealFourSpace) h
  rw [finrank_euclideanSpace_fin, abs_inv] at h2
  rw [h1, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul ρ), h2,
    Measure.map_smul, map_add_left_eq_self]

theorem setIntegral_comp_affine (x₀ : RealFourSpace) {ρ : ℝ} (hρ : 0 < ρ) (S : Set RealFourSpace) (u : RealFourSpace → ℝ) :
    (∫ y in (fun y => x₀ + ρ • y) ⁻¹' S, ρ ^ 4 * u (x₀ + ρ • y)) = ∫ y in S, u y := by
  have h := setIntegral_map_equiv (μ := (volume : Measure RealFourSpace)) (affineMeasurableEquiv x₀ ρ hρ.ne') u S
  rw [map_affineMeasurableEquiv_volume, Measure.restrict_smul, integral_smul_measure] at h
  have h3 : (affineMeasurableEquiv x₀ ρ hρ.ne') ⁻¹' S = (fun y => x₀ + ρ • y) ⁻¹' S := rfl
  simp only [h3, affineMeasurableEquiv_apply] at h
  rw [integral_const_mul, ← h, ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem integrableOn_comp_affine_iff (x₀ : RealFourSpace) {ρ : ℝ} (hρ : 0 < ρ) (S : Set RealFourSpace) (u : RealFourSpace → ℝ) :
    IntegrableOn (fun y => ρ ^ 4 * u (x₀ + ρ • y)) ((fun y => x₀ + ρ • y) ⁻¹' S) ↔
      IntegrableOn u S := by
  have h := integrableOn_map_equiv (μ := (volume : Measure RealFourSpace)) (affineMeasurableEquiv x₀ ρ hρ.ne') (f := u) (s := S)
  have hc0 : ENNReal.ofReal (|ρ ^ 4|⁻¹) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [map_affineMeasurableEquiv_volume] at h
  have h2 : IntegrableOn u S (ENNReal.ofReal (|ρ ^ 4|⁻¹) • (volume : Measure RealFourSpace)) ↔
      IntegrableOn u S := by
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact integrable_smul_measure hc0 ENNReal.ofReal_ne_top
  rw [← h2, h]
  unfold IntegrableOn
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.2 (pow_pos hρ 4).ne') _

theorem norm_iteratedFDeriv_comp_affine_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (x₀ : RealFourSpace) {ρ : ℝ}
    (hρ : 0 < ρ) (h1 : ρ ≤ 1) (f : RealFourSpace → A) (j : ℕ) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ j (fun y => f (x₀ + ρ • y)) y‖ ≤ ‖iteratedFDeriv ℝ j f (x₀ + ρ • y)‖ := by
  let g : RealFourSpace ≃L[ℝ] RealFourSpace := (LinearEquiv.smulOfNeZero ℝ RealFourSpace ρ hρ.ne').toContinuousLinearEquiv
  have hg : ∀ y, g y = ρ • y := fun _ => rfl
  have h := g.iteratedFDerivWithin_comp_right (fun z => f (x₀ + z)) uniqueDiffOn_univ
    (mem_univ (g y)) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have h' : ((fun z => f (x₀ + z)) ∘ g) = fun y => f (x₀ + ρ • y) := rfl
  rw [h', iteratedFDeriv_comp_add_left, hg] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hn : ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have : (g : RealFourSpace →L[ℝ] RealFourSpace) v = ρ • v := rfl
    rw [this, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hn)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (x₀ : RealFourSpace) (ρ : ℝ)

theorem rescale_fieldStrength_apply (i j : Fin 4) (y : RealFourSpace) :
    (D.rescale x₀ ρ).fieldStrengthComponent i j y = ρ ^ 2 • D.fieldStrengthComponent i j (x₀ + ρ • y) := by
  have h := fieldStrength_rescaledFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (B' := (D.rescale x₀ ρ).potential) (B := D.potential)
    (fun _ => rfl) y
  exact congrArg (fun z : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => z i j) h

theorem rescale_curvatureResidual_apply (a : Fin 3) (y : RealFourSpace) :
    (D.rescale x₀ ρ).curvatureResidual P τ a y = ρ ^ 2 • D.curvatureResidual P τ a (x₀ + ρ • y) := by
  have h := curvatureResidual_rescaledFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (B' := (D.rescale x₀ ρ).potential) (B := D.potential)
    (Φ' := (D.rescale x₀ ρ).spinor) (Φ := D.spinor) P τ (fun _ => rfl) (fun _ => rfl) y
  exact congrArg (fun z : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => z a) h

theorem chiralOperator_rescale_apply (y : RealFourSpace) : P.chiralOperator (D.rescale x₀ ρ).frame (D.rescale x₀ ρ).potential (D.rescale x₀ ρ).spinor y =
    ρ ^ 2 • P.chiralOperator D.frame D.potential D.spinor (x₀ + ρ • y) := by
  have h := firstOrderOperator_rescaledFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (Γ := P.positiveSpinorConnection D.frame D.potential)
    (Γ' := P.positiveSpinorConnection (rescaledFrame D.frame x₀ ρ) (D.rescale x₀ ρ).potential) (u' := (D.rescale x₀ ρ).spinor) (u := D.spinor)
    (positiveSpinorConnection_rescaledFrame (B' := (D.rescale x₀ ρ).potential) (B := D.potential) P (fun _ => rfl)) ρ P.symbol (fun _ => rfl) y
  rw [sq]
  exact h

theorem rescale_chiralSecondOrderResidual_apply (y : RealFourSpace) : (D.rescale x₀ ρ).chiralSecondOrderResidual P y = ρ ^ 3 • D.chiralSecondOrderResidual P (x₀ + ρ • y) := by
  change -covariantFirstOrderOperator (rescaledFrame D.frame x₀ ρ) (P.negativeSpinorConnection (rescaledFrame D.frame x₀ ρ) (D.rescale x₀ ρ).potential) P.adjointSymbol
    (P.chiralOperator (D.rescale x₀ ρ).frame (D.rescale x₀ ρ).potential (D.rescale x₀ ρ).spinor) y =
    ρ ^ 3 • -covariantFirstOrderOperator D.frame (P.negativeSpinorConnection D.frame D.potential) P.adjointSymbol (P.chiralOperator D.frame D.potential D.spinor) (x₀ + ρ • y)
  have h := firstOrderOperator_rescaledFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (Γ := P.negativeSpinorConnection D.frame D.potential)
    (Γ' := P.negativeSpinorConnection (rescaledFrame D.frame x₀ ρ) (D.rescale x₀ ρ).potential)
    (u' := P.chiralOperator (D.rescale x₀ ρ).frame (D.rescale x₀ ρ).potential (D.rescale x₀ ρ).spinor) (u := P.chiralOperator D.frame D.potential D.spinor)
    (negativeSpinorConnection_rescaledFrame (B' := (D.rescale x₀ ρ).potential) (B := D.potential) P (fun _ => rfl)) (ρ ^ 2) P.adjointSymbol
    (chiralOperator_rescale_apply P D x₀ ρ) y
  rw [h, smul_neg, show ρ ^ 2 * ρ = ρ ^ 3 by ring]

variable {ρ}

theorem rescale_backgroundJetBound_iff (hρ : 0 < ρ) (d : ℕ) (y : RealFourSpace) (t : ℝ) :
    (D.rescale x₀ ρ).BackgroundJetBound P τ d y (ρ * t) ↔ D.BackgroundJetBound P τ d (x₀ + ρ • y) t := by
  have hc : ∀ i j k, JetsBoundedByScale (D.rescale x₀ ρ).frame (0 : Connection ℝ) ((D.rescale x₀ ρ).frame.structureCoeff i j k) 1 d y (ρ * t) ↔
      JetsBoundedByScale D.frame (0 : Connection ℝ) (D.frame.structureCoeff i j k) 1 d (x₀ + ρ • y) t := fun i j k =>
    jetsBoundedByScale_rescaledFrame_iff hρ (fun _ _ => by simp) 1 d
      (fun y => by rw [pow_one, smul_eq_mul]; exact structureCoeff_rescaledFrame D.frame x₀ ρ i j k y) y t
  have hη : ∀ a, JetsBoundedByScale (D.rescale x₀ ρ).frame (adjointConnection (D.rescale x₀ ρ).potential) ((D.rescale x₀ ρ).curvatureResidual P τ a) 2 (d + 1) y
      (ρ * t) ↔ JetsBoundedByScale D.frame (adjointConnection D.potential) (D.curvatureResidual P τ a) 2 (d + 1) (x₀ + ρ • y) t := fun a =>
    jetsBoundedByScale_rescaledFrame_iff hρ (adjointConnection_rescale (B := D.potential) (fun _ => rfl)) 2 (d + 1) (rescale_curvatureResidual_apply P τ D x₀ ρ a) y t
  have hζ : JetsBoundedByScale (D.rescale x₀ ρ).frame (P.gaugeConnection (D.rescale x₀ ρ).potential) ((D.rescale x₀ ρ).chiralSecondOrderResidual P) 3 (d + 1) y
      (ρ * t) ↔ JetsBoundedByScale D.frame (P.gaugeConnection D.potential) (D.chiralSecondOrderResidual P) 3 (d + 1) (x₀ + ρ • y) t :=
    jetsBoundedByScale_rescaledFrame_iff hρ (gaugeConnection_rescale (B := D.potential) P (fun _ => rfl)) 3 (d + 1) (rescale_chiralSecondOrderResidual_apply P D x₀ ρ) y t
  constructor
  · intro h
    exact ⟨(mul_nonneg_iff_of_pos_left hρ).1 h.nonneg, fun i j k => (hc i j k).1 (h.structureCoeff_jetLe i j k),
      fun a => (hη a).1 (h.curvatureResidual_jetLe a), hζ.1 h.chiralSecondOrderResidual_jetLe⟩
  · intro h
    exact ⟨mul_nonneg hρ.le h.nonneg, fun i j k => (hc i j k).2 (h.structureCoeff_jetLe i j k),
      fun a => (hη a).2 (h.curvatureResidual_jetLe a), hζ.2 h.chiralSecondOrderResidual_jetLe⟩

theorem rescale_fieldJetBound_iff (hρ : 0 < ρ) (d : ℕ) (y : RealFourSpace) (t : ℝ) :
    (D.rescale x₀ ρ).FieldJetBound P d y (ρ * t) ↔ D.FieldJetBound P d (x₀ + ρ • y) t := by
  have hF : ∀ i j, JetsBoundedByScale (D.rescale x₀ ρ).frame (adjointConnection (D.rescale x₀ ρ).potential) ((D.rescale x₀ ρ).fieldStrengthComponent i j) 2 d y
      (ρ * t) ↔ JetsBoundedByScale D.frame (adjointConnection D.potential) (D.fieldStrengthComponent i j) 2 d (x₀ + ρ • y) t := fun i j =>
    jetsBoundedByScale_rescaledFrame_iff hρ (adjointConnection_rescale (B := D.potential) (fun _ => rfl)) 2 d (rescale_fieldStrength_apply D x₀ ρ i j) y t
  have hΦ : JetsBoundedByScale (D.rescale x₀ ρ).frame (P.gaugeConnection (D.rescale x₀ ρ).potential) (D.rescale x₀ ρ).spinor 1 d y (ρ * t) ↔
      JetsBoundedByScale D.frame (P.gaugeConnection D.potential) D.spinor 1 d (x₀ + ρ • y) t :=
    jetsBoundedByScale_rescaledFrame_iff hρ (gaugeConnection_rescale (B := D.potential) P (fun _ => rfl)) 1 d
      (fun y => by simp only [pow_one]; rfl) y t
  constructor
  · intro h
    exact ⟨fun i j => (hF i j).1 (h.fieldStrength_jetLe i j), hΦ.1 h.spinor_jetLe⟩
  · intro h
    exact ⟨fun i j => (hF i j).2 (h.fieldStrength_jetLe i j), hΦ.2 h.spinor_jetLe⟩

theorem rescale_jetNormSq_apply (hρ : 0 < ρ) (k : ℕ) (y : RealFourSpace) :
    (D.rescale x₀ ρ).jetNormSq P k y = ρ ^ (2 * k + 4) * D.jetNormSq P k (x₀ + ρ • y) := by
  have hF : ∀ i j, iteratedCovariantDerivNormSq (D.rescale x₀ ρ).frame (adjointConnection (D.rescale x₀ ρ).potential) k ((D.rescale x₀ ρ).fieldStrengthComponent i j) y =
      ρ ^ (2 * k + 4) * iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) (x₀ + ρ • y) := fun i j =>
    iteratedCovariantDerivNormSq_rescaledFrame hρ (adjointConnection_rescale (B := D.potential) (fun _ => rfl)) 2 k (rescale_fieldStrength_apply D x₀ ρ i j) y
  have hΦ : iteratedCovariantDerivNormSq (D.rescale x₀ ρ).frame (P.gaugeConnection (D.rescale x₀ ρ).potential) (k + 1) (D.rescale x₀ ρ).spinor y =
      ρ ^ (2 * k + 4) * iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor (x₀ + ρ • y) := by
    have := iteratedCovariantDerivNormSq_rescaledFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (Γ := P.gaugeConnection D.potential)
      (Γ' := P.gaugeConnection (D.rescale x₀ ρ).potential) (s' := (D.rescale x₀ ρ).spinor) (s := D.spinor) hρ
      (gaugeConnection_rescale (B := D.potential) P (fun _ => rfl)) 1 (k + 1)
      (fun y => by simp only [pow_one]; rfl) y
    rw [show 2 * (k + 1 + 1) = 2 * k + 4 by ring] at this
    exact this
  simp only [LocalConfiguration.jetNormSq, hF, hΦ, mul_add, Finset.mul_sum]

theorem isSmooth_rescale (h : D.IsSmooth) : (D.rescale x₀ ρ).IsSmooth := by
  have ha : ContDiff ℝ ∞ (fun y : RealFourSpace => x₀ + ρ • y) := by fun_prop
  refine ⟨⟨h.frame_isSmoothOn.isOpen.preimage ha.continuous, ?_, fun y hy => h.frame_isSmoothOn.isInvertible _ hy⟩, ?_, ?_⟩
  · exact h.frame_isSmoothOn.contDiffOn.comp ha.contDiffOn (fun _ hy => hy)
  · exact (h.potential_contDiffOn.comp ha.contDiffOn (fun _ hy => hy)).const_smul ρ
  · exact (h.spinor_contDiffOn.comp ha.contDiffOn (fun _ hy => hy)).const_smul ρ

end AffineRescaling

open AffineRescaling in
theorem rescalingProperties : RescalingProperties := by
  intro r s V _ _ _ P τ _ D x₀ ρ hρ
  refine ⟨isSmooth_rescale D x₀, fun d y t => rescale_backgroundJetBound_iff P τ D x₀ hρ d y t,
    fun d y t => rescale_fieldJetBound_iff P D x₀ hρ d y t, fun k y => rescale_jetNormSq_apply P D x₀ hρ k y,
    fun i j y => rescale_fieldStrength_apply D x₀ ρ i j y, fun a y => rescale_curvatureResidual_apply P τ D x₀ ρ a y, fun y => chiralOperator_rescale_apply P D x₀ ρ y,
    fun y => rescale_chiralSecondOrderResidual_apply P D x₀ ρ y, ?_, fun S u => setIntegral_comp_affine x₀ hρ S u,
    fun S u => integrableOn_comp_affine_iff x₀ hρ S u⟩
  intro S k K h1 hb y hy
  refine ⟨(hb _ hy).1, fun j hj => ?_⟩
  exact (norm_iteratedFDeriv_comp_affine_le x₀ hρ h1 D.frame j y).trans ((hb _ hy).2 j hj)

instance instFactRescalingProperties : Fact RescalingProperties := ⟨rescalingProperties⟩

end MonopoleEquations
