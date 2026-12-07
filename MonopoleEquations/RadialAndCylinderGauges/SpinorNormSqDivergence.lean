import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SpinorNormSqDivergence
open PlanarFieldEquations

def weightedGradientField (m : WarpedMetric) (F : ℂ → ℝ) (y : ℂ) : RealFourSpace :=
  WithLp.toLp 2 ![Real.exp (-m.logConformalFactor y) * derivAlongReal F y, 0, Real.exp (-m.logConformalFactor y) * derivAlongImag F y, 0]

theorem contDiffOn_spinorField {c : ℂ → FieldSpace} {U : Set ℂ} (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorField c) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc

theorem contDiffOn_derivAlongReal {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : ℂ → A} {U : Set ℂ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (derivAlongReal F) U := by
  have h := hF.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

theorem contDiffOn_derivAlongImag {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : ℂ → A} {U : Set ℂ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ ∞ (derivAlongImag F) U := by
  have h := hF.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

theorem contDiffOn_weightedGradientField {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {F : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (weightedGradientField m F) U := by
  have he : ContDiffOn ℝ ∞ (fun y => Real.exp (-m.logConformalFactor y)) U := Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor.neg
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · simpa [weightedGradientField] using he.mul (contDiffOn_derivAlongReal hm.isOpen hF)
  · simp [weightedGradientField, contDiffOn_const]
  · simpa [weightedGradientField] using he.mul (contDiffOn_derivAlongImag hm.isOpen hF)
  · simp [weightedGradientField, contDiffOn_const]

theorem differentiableAt_weightedGradientField {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {F : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ (weightedGradientField m F) z :=
  ((contDiffOn_weightedGradientField hm hF).contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem covariantDeriv_comp_complexCoord_eq_weightedGradientField [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (x : RealFourSpace) (hx : planeComplexCoord x ∈ U) :
    covariantDeriv m.orthonormalFrame (0 : Connection ℝ) (fun y => F (planeComplexCoord y)) x = weightedGradientField m F (planeComplexCoord x) := by
  obtain ⟨-, -, -, hW⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  obtain ⟨-, -, hd, -⟩ := hW x hx
  have hFd : DifferentiableAt ℝ F (planeComplexCoord x) :=
    (hF.contDiffAt (hm.isOpen.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨h0, h1, h2, h3⟩ := hd ℝ F hFd
  ext i
  fin_cases i <;> simp [covariantDeriv, covariantDerivAlong, weightedGradientField, h0, h1, h2, h3]

theorem divCovariantDeriv_comp_complexCoord_eq_divergence [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) {z : ℂ} (hz : z ∈ U) :
    divCovariantDeriv m.orthonormalFrame (0 : Connection ℝ) (fun y => F (planeComplexCoord y)) (complexEmbedding z) =
      divergence m.orthonormalFrame (0 : Connection ℝ) (fun x => weightedGradientField m F (planeComplexCoord x)) (complexEmbedding z) := by
  obtain ⟨-, hpl, hpzs, -⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have hO : IsOpen (planeComplexCoord ⁻¹' U) := hm.isOpen.preimage hpzs.continuous
  have h : covariantDeriv m.orthonormalFrame (0 : Connection ℝ) (fun y => F (planeComplexCoord y)) =ᶠ[𝓝 (complexEmbedding z)] fun x => weightedGradientField m F (planeComplexCoord x) := by
    filter_upwards [hO.mem_nhds (by simp [hpl, hz])] with x hx using covariantDeriv_comp_complexCoord_eq_weightedGradientField hm hF x hx
  exact (CovariantDerivCongr.divergence_eventuallyEq h).eq_of_nhds

theorem weighted_div_eq_volumeDensity_mul_divCovariantDeriv [Fact WarpedFrameFormulas] [Fact WarpedCurvatureDivergenceFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) {z : ℂ} (hz : z ∈ U) :
    derivAlongReal (fun y => m.fiberWarpProduct y * derivAlongReal F y) z + derivAlongImag (fun y => m.fiberWarpProduct y * derivAlongImag F y) z =
      m.volumeDensity z * divCovariantDeriv m.orthonormalFrame (0 : Connection ℝ) (fun y => F (planeComplexCoord y)) (complexEmbedding z) := by
  rw [divCovariantDeriv_comp_complexCoord_eq_divergence hm hF hz, ((Fact.out : WarpedCurvatureDivergenceFormulas) m U hm z hz).2 (weightedGradientField m F) (differentiableAt_weightedGradientField hm hF hz)]
  have e0 : (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * weightedGradientField m F y 0) = fun y => m.fiberWarpProduct y * derivAlongReal F y := by
    funext y; simp only [weightedGradientField, PiLp.toLp_apply, Matrix.cons_val_zero]
    rw [Real.exp_neg]; field_simp
  have e2 : (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * weightedGradientField m F y 2) = fun y => m.fiberWarpProduct y * derivAlongImag F y := by
    funext y; simp only [weightedGradientField, PiLp.toLp_apply]
    simp only [Matrix.cons_val]
    rw [Real.exp_neg]; field_simp
  rw [e0, e2]

theorem half_divCovariantDeriv_norm_sq_spinorField_eq [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t₀ t' : ℝ)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hs : ∀ z ∈ U, fieldEquations (doubletCouplings t₀ t') m c z = 0)
    {z : ℂ} (hz : z ∈ U) :
    divCovariantDeriv m.orthonormalFrame (0 : Connection ℝ) (fun y => ‖spinorField c (planeComplexCoord y)‖ ^ 2) (complexEmbedding z) / 2 =
      ‖spinorCovariantDeriv m c (spinorField c) z‖ ^ 2 + m.scalarCurvature z / 4 * ‖spinorField c z‖ ^ 2 + ‖spinorField c z‖ ^ 4 / 3 + doubletFirstDefect t₀ t' (spinorField c z) := by
  obtain ⟨hfr, hpl, hpzs, -⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have hxz : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := by simp [Set.mem_preimage, hpl, hz]
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hcs : ContDiffOn ℝ ∞ (fun x => c (planeComplexCoord x)) (planeComplexCoord ⁻¹' U) :=
    hc.comp hpzs.contDiffOn (fun x hx => hx)
  have hsol : bifundamentalDoubletFirstRep.IsSolutionOn (doubletCouplings t₀ t') m.orthonormalFrame (planeComplexCoord ⁻¹' U) 0 (liftedPotential c) (liftedSpinor c) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hcs
    · exact (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hcs
    · intro x hx
      rw [((Fact.out : InvariantUnderFiberTranslations) m (doubletCouplings t₀ t') c c (spinorField c) x).1, hs _ hx]; simp
    · intro x hx
      rw [((Fact.out : InvariantUnderFiberTranslations) m (doubletCouplings t₀ t') c c (spinorField c) x).2.1, hs _ hx]; simp
  have hB := (@Fact.out SolutionTraceSecondDerivNormSqIdentity _) hV hfr hsol (complexEmbedding z) hxz
  have hD := ((MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp) t₀ t' (spinorField c z)).1
  have e1 : liftedSpinor c (complexEmbedding z) = spinorField c z := by simp [liftedSpinor, spinorField, hpl]
  have e2 : ∀ v : MatterSpace, ⟪bifundamentalDoubletFirstRep.imQuaternionTensorAction (fun b => (0 : RealFourSpace → SelfDualTensor GaugeAlgebra) (complexEmbedding z) b) v, v⟫ = 0 := by
    intro v; simp [QuaternionicRepresentation.imQuaternionTensorAction]
  rw [e2, e1, hD] at hB
  have hn : spinorCovariantDeriv m c (spinorField c) z = covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z) := rfl
  have hsc : m.scalarCurvature z = m.orthonormalFrame.scalarCurvature (complexEmbedding z) := rfl
  show divCovariantDeriv m.orthonormalFrame 0 (fun y => ‖liftedSpinor c y‖ ^ 2) (complexEmbedding z) / 2 = _
  rw [hB, hn, hsc]; ring

theorem derivAlongReal_norm_sq {f : ℂ → MatterSpace} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivAlongReal (fun x => ‖f x‖ ^ 2) z = 2 * ⟪f z, derivAlongReal f z⟫ := by
  simp [derivAlongReal, hf.hasFDerivAt.norm_sq.fderiv]

theorem derivAlongImag_norm_sq {f : ℂ → MatterSpace} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivAlongImag (fun x => ‖f x‖ ^ 2) z = 2 * ⟪f z, derivAlongImag f z⟫ := by
  simp [derivAlongImag, hf.hasFDerivAt.norm_sq.fderiv]

theorem inner_self_gaugeAction_eq_zero (ξ : GaugeAlgebra) (v : MatterSpace) : ⟪v, infinitesimalRepresentation ξ v⟫ = 0 := by
  have h := (MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary).inner_infinitesimalAction_eq_neg ξ v v
  rw [real_inner_comm] at h; linarith

theorem inner_self_imaginaryUnitAction_eq_zero (k : Fin 3) (v : MatterSpace) : ⟪v, imaginaryUnitAction k v⟫ = 0 := by
  have h := (MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary).inner_quaternionMul_imaginaryUnits_eq_neg k v v
  rw [real_inner_comm] at h; simp only [imaginaryUnitAction]; linarith

theorem exp_mul_spinorCurrent_zero_eq_neg_derivAlongReal [Fact FieldEquationsCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) (h0 : fieldEquations t m c z = 0) :
    Real.exp (m.logConformalFactor z) * spinorCurrent t m c 0 z = -derivAlongReal (fun x => ‖spinorField c x‖ ^ 2) z / 2 := by
  have hcd : DifferentiableAt ℝ c z := (hc.contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hpd : DifferentiableAt ℝ (spinorField c) z :=
    ((contDiffOn_spinorField hc).contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨-, hn0, -, -⟩ := ((Fact.out : FieldEquationsCoordFormulas) m U hm t c z hz hcd).2.2.2.2.2.2.2 (spinorField c) hpd
  have hi : Real.exp (m.logConformalFactor z) * ⟪spinorField c z, spinorCovariantDeriv m c (spinorField c) z 0⟫ =
      ⟪spinorField c z, Real.exp (m.logConformalFactor z) • spinorCovariantDeriv m c (spinorField c) z 0⟫ := (real_inner_smul_right _ _ _).symm
  rw [derivAlongReal_norm_sq hpd]
  simp only [spinorCurrent, h0]
  rw [mul_sub, hi, hn0]
  simp [matterCovDerivRe, inner_sub_right, inner_add_right, real_inner_smul_right, inner_self_gaugeAction_eq_zero, inner_self_imaginaryUnitAction_eq_zero]
  ring

theorem exp_mul_spinorCurrent_two_eq_neg_derivAlongImag [Fact FieldEquationsCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) (h0 : fieldEquations t m c z = 0) :
    Real.exp (m.logConformalFactor z) * spinorCurrent t m c 2 z = -derivAlongImag (fun x => ‖spinorField c x‖ ^ 2) z / 2 := by
  have hcd : DifferentiableAt ℝ c z := (hc.contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hpd : DifferentiableAt ℝ (spinorField c) z :=
    ((contDiffOn_spinorField hc).contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨-, -, hn2, -⟩ := ((Fact.out : FieldEquationsCoordFormulas) m U hm t c z hz hcd).2.2.2.2.2.2.2 (spinorField c) hpd
  have hi : Real.exp (m.logConformalFactor z) * ⟪spinorField c z, spinorCovariantDeriv m c (spinorField c) z 2⟫ =
      ⟪spinorField c z, Real.exp (m.logConformalFactor z) • spinorCovariantDeriv m c (spinorField c) z 2⟫ := (real_inner_smul_right _ _ _).symm
  rw [derivAlongImag_norm_sq hpd]
  simp only [spinorCurrent, h0]
  rw [mul_sub, hi, hn2]
  simp [matterCovDerivIm, inner_add_right, real_inner_smul_right, inner_self_gaugeAction_eq_zero, inner_self_imaginaryUnitAction_eq_zero]
  ring

end SpinorNormSqDivergence
open SpinorNormSqDivergence PlanarFieldEquations

theorem spinorNormSqWeightedDivGradFormula_of_warpedFormulas [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact WarpedCurvatureDivergenceFormulas] [Fact FieldEquationsCoordFormulas] : SpinorNormSqWeightedDivGradFormula := by
  intro m U hm t₀ t' c hc hs z hz
  have hF : ContDiffOn ℝ ∞ (fun x => ‖spinorField c x‖ ^ 2) U := (contDiffOn_spinorField hc).norm_sq ℝ
  refine ⟨?_, exp_mul_spinorCurrent_zero_eq_neg_derivAlongReal hm _ hc hz (hs z hz), exp_mul_spinorCurrent_two_eq_neg_derivAlongImag hm _ hc hz (hs z hz)⟩
  rw [weighted_div_eq_volumeDensity_mul_divCovariantDeriv hm hF hz]
  have hb := half_divCovariantDeriv_norm_sq_spinorField_eq hm t₀ t' hc hs hz
  have : divCovariantDeriv m.orthonormalFrame (0 : Connection ℝ) (fun y => ‖spinorField c (planeComplexCoord y)‖ ^ 2) (complexEmbedding z) =
    2 * (‖spinorCovariantDeriv m c (spinorField c) z‖ ^ 2 + m.scalarCurvature z / 4 * ‖spinorField c z‖ ^ 2 + ‖spinorField c z‖ ^ 4 / 3 + doubletFirstDefect t₀ t' (spinorField c z)) := by
    linarith
  rw [this]; ring

instance instFactSpinorNormSqWeightedDivGradFormula
    [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact WarpedCurvatureDivergenceFormulas] [Fact FieldEquationsCoordFormulas] : Fact SpinorNormSqWeightedDivGradFormula := ⟨spinorNormSqWeightedDivGradFormula_of_warpedFormulas⟩
end MonopoleEquations
