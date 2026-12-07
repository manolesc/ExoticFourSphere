import MonopoleEquations.ControlledCharts.ModelNormalDensity
open scoped Topology Real ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceVolumeFiniteness
open MonopoleEquations.BubbleGluing

theorem volume_isTranslationInvariantLocallyFinite : (volume : Measure ComplexTwoSpace).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem lintegral_swap_le_iterated (F : ℂ → ℂ → ℝ≥0∞) :
    ∫⁻ p : ComplexTwoSpace, F p.2 p.1 ≤ ∫⁻ w, ∫⁻ ν, F w ν := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))).lintegral_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun p : ℂ × ℂ => F p.2 p.1)
  have e : ∫⁻ p : ComplexTwoSpace, F p.2 p.1 = ∫⁻ q : ℂ × ℂ, F q.1 q.2 ∂(volume.prod volume) := by
    rw [Measure.volume_eq_prod, ← h]; rfl
  rw [e]; exact lintegral_prod_le _

theorem lintegral_exp_potential_image_tubeChart_lt_top [Fact LIntegralProductFormulas] (c : ConstantChoice) (D : TubeFace) (S : ℝ) (hA : 1 ≤ c.lengthOffset) (hS0 : 0 ≤ S)
    (hS3 : c.terminalDepth + 1 ≤ S)
    (hmod : ∀ p ∈ c.deepLocus D, (c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D p ∨ ∀ j, c.neighbourDepth D j p.2 ≤ c.terminalDepth) →
      volumeFormPullback (c.potential 0) (tubeChart c.parameters D) p = c.tubeModelPotential 0 D p + (1 - smoothStep (tubeLogWeight c.initialDepth D p - c.terminalDepth)) * tubeLogDensityRatio c.parameters D p)
    (hbase : ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (c.basePotential 0 D w)) < ⊤)
    (s : Set ComplexTwoSpace) (hs : IsOpen s) (hsD : ∀ p ∈ s, p ∈ c.deepLocus D ∧ S < tubeLogWeight c.initialDepth D p)
    (hdiff : ∀ p ∈ s, DifferentiableAt ℝ (tubeChart c.parameters D) p) (hinj : InjOn (tubeChart c.parameters D) s) :
    ∫⁻ u in tubeChart c.parameters D '' s, ENNReal.ofReal (Real.exp (c.potential 0 u)) < ⊤ := by
  have := volume_isTranslationInvariantLocallyFinite
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs.measurableSet
    (fun p hp => (hdiff p hp).hasFDerivAt.hasFDerivWithinAt) hinj]
  have hpt : ∀ p, s.indicator (fun p => ENNReal.ofReal |(fderiv ℝ (tubeChart c.parameters D) p).det| *
      ENNReal.ofReal (Real.exp (c.potential 0 (tubeChart c.parameters D p)))) p ≤
      ENNReal.ofReal (Real.exp (c.basePotential 0 D p.2)) * modelNormalDensity c D S p.2 p.1 := by
    intro p
    by_cases hp : p ∈ s
    · rw [indicator_of_mem hp]
      obtain ⟨hpD, hpS⟩ := hsD p hp
      exact ofReal_det_mul_exp_potential_le c D S hA hS0 hS3 p hpD hpS (hmod p hpD (Or.inl (by linarith)))
    · rw [indicator_of_notMem hp]; simp
  have hM : ENNReal.ofReal (c.lengthOffset ^ 2 / faceMultiplicity D ^ 2) * ENNReal.ofReal (2 * π / ((c.lengthOffset + S) / faceMultiplicity D)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc ∫⁻ p in s, ENNReal.ofReal |(fderiv ℝ (tubeChart c.parameters D) p).det| *
        ENNReal.ofReal (Real.exp (c.potential 0 (tubeChart c.parameters D p)))
      = ∫⁻ p, s.indicator (fun p => ENNReal.ofReal |(fderiv ℝ (tubeChart c.parameters D) p).det| *
        ENNReal.ofReal (Real.exp (c.potential 0 (tubeChart c.parameters D p)))) p := (lintegral_indicator hs.measurableSet _).symm
    _ ≤ ∫⁻ p : ComplexTwoSpace, ENNReal.ofReal (Real.exp (c.basePotential 0 D p.2)) * modelNormalDensity c D S p.2 p.1 := lintegral_mono hpt
    _ ≤ ∫⁻ w, ∫⁻ ν, ENNReal.ofReal (Real.exp (c.basePotential 0 D w)) * modelNormalDensity c D S w ν :=
        lintegral_swap_le_iterated (fun w ν => ENNReal.ofReal (Real.exp (c.basePotential 0 D w)) * modelNormalDensity c D S w ν)
    _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (c.basePotential 0 D w)) *
          (ENNReal.ofReal (c.lengthOffset ^ 2 / faceMultiplicity D ^ 2) * ENNReal.ofReal (2 * π / ((c.lengthOffset + S) / faceMultiplicity D))) :=
        lintegral_mono fun w => by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_modelNormalDensity_le c D S (by linarith) w
    _ = (∫⁻ w, ENNReal.ofReal (Real.exp (c.basePotential 0 D w))) *
          (ENNReal.ofReal (c.lengthOffset ^ 2 / faceMultiplicity D ^ 2) * ENNReal.ofReal (2 * π / ((c.lengthOffset + S) / faceMultiplicity D))) :=
        lintegral_mul_const' _ _ hM
    _ < ⊤ := ENNReal.mul_lt_top hbase (lt_top_iff_ne_top.2 hM)

end MonopoleEquations.FaceVolumeFiniteness
