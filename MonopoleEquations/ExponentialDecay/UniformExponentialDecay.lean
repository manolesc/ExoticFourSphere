import MonopoleEquations.ExponentialDecay.ExteriorDecayPreliminaries
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ExteriorDecayEstimate
open PlanarFieldEquations

theorem integral_sq_norm_sub_seed_le_defectDensity (hH : CoshWeightedL2LeGradientOnExterior) (t₀ t' : ℝ) (c : ℂ → FieldSpace) (R r CA : ℝ) (hR : 0 ≤ R) (hr : R < r)
    (hc : ContDiffOn ℝ ∞ c (openExterior R))
    (hA : ∀ z ∈ openExterior R, ‖(c z - hyperbolicProductSeed z).fst‖ ^ 2 + ‖derivAlongReal (spinorField c) z‖ ^ 2 + ‖derivAlongImag (spinorField c) z‖ ^ 2 ≤
      CA * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z)
    (hd0 : ∀ z, 0 ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z) (hlim : Tendsto (spinorField c) (cocompact ℂ) (𝓝 basePointSpinor))
    (hint : IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) (openExterior R)) :
    IntegrableOn (fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) (closedExterior r) ∧
    ∫ z in closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z ≤
      3 * max CA 0 * ∫ z in closedExterior r, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z := by
  set K := max CA 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hms : MeasurableSet (closedExterior r) := (isClosed_closedExterior r).measurableSet
  have hsub := closedExterior_subset_openExterior hr
  have hA' : ∀ z ∈ openExterior R, ‖(c z - hyperbolicProductSeed z).fst‖ ^ 2 + ‖derivAlongReal (spinorField c) z‖ ^ 2 + ‖derivAlongImag (spinorField c) z‖ ^ 2 ≤
      K * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z := fun z hz =>
    (hA z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd0 z))
  set f : ℂ → MatterSpace := fun z => spinorField c z - basePointSpinor with hf
  have hph : ContDiffOn ℝ ∞ (spinorField c) (openExterior R) :=
    (WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hf1 : ContDiffOn ℝ 1 f (openExterior R) :=
    (hph.sub contDiffOn_const).of_le (by exact_mod_cast le_top)
  have hdt : ∀ z, derivAlongReal f z = derivAlongReal (spinorField c) z := fun z => by simp only [derivAlongReal, hf]; rw [fderiv_sub_const]
  have hdh : ∀ z, derivAlongImag f z = derivAlongImag (spinorField c) z := fun z => by simp only [derivAlongImag, hf]; rw [fderiv_sub_const]
  have hflim : Tendsto f (cocompact ℂ) (𝓝 0) := by
    have := hlim.sub_const basePointSpinor; simpa using this
  have hintK : IntegrableOn (fun z => K * (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z)) (closedExterior r) :=
    (hint.mono_set hsub).const_mul K
  letI : MeasurableSpace MatterSpace := borel MatterSpace
  haveI : BorelSpace MatterSpace := ⟨rfl⟩
  have hmd : Measurable (fun z => (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) := by
    have m1 : Measurable (fun z => derivAlongReal f z) := measurable_fderiv_apply_const (𝕜 := ℝ) (f := f) 1
    have m2 : Measurable (fun z => derivAlongImag f z) := measurable_fderiv_apply_const (𝕜 := ℝ) (f := f) Complex.I
    exact ((m1.norm.pow_const 2).add (m2.norm.pow_const 2)).mul continuous_coshWeight.measurable
  have hpt : ∀ z ∈ closedExterior r, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z ≤ K * (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) := by
    intro z hz
    have h := hA' z (hsub hz)
    rw [hdt, hdh, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (c z - hyperbolicProductSeed z).fst]) (coshWeight_pos z).le
  have hintD : IntegrableOn (fun z => (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) (closedExterior r) := by
    refine Integrable.mono' hintK hmd.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hms).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (coshWeight_pos z).le)]
    exact hpt z hz
  obtain ⟨hI, hHle⟩ := hH MatterSpace f R r hR hr hf1 hflim hintD
  have hsnd : ∀ z, ‖c z - hyperbolicProductSeed z‖ ^ 2 = ‖(c z - hyperbolicProductSeed z).fst‖ ^ 2 + ‖f z‖ ^ 2 := fun z => by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hcont : ContinuousOn (fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) (closedExterior r) :=
    ((((hc.continuousOn.sub contDiff_hyperbolicProductSeed.continuous.continuousOn).mono hsub).norm).pow 2).mul
      continuous_coshWeight.continuousOn
  have hpt2 : ∀ z ∈ closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z ≤
      K * (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) + ‖f z‖ ^ 2 * coshWeight z := by
    intro z hz
    have h := hA' z (hsub hz)
    rw [hsnd, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (derivAlongReal (spinorField c) z), norm_nonneg (derivAlongImag (spinorField c) z)])
      (coshWeight_pos z).le
  have hintU : IntegrableOn (fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) (closedExterior r) := by
    refine Integrable.mono' (hintK.add hI) (hcont.aestronglyMeasurable hms) ?_
    refine (ae_restrict_iff' hms).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (coshWeight_pos z).le)]
    exact hpt2 z hz
  refine ⟨hintU, ?_⟩
  have e1 : ∫ z in closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z ≤
      ∫ z in closedExterior r, (K * (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) + ‖f z‖ ^ 2 * coshWeight z) :=
    setIntegral_mono_on hintU (hintK.add hI) hms hpt2
  have e2 := setIntegral_mono_on hintD hintK hms hpt
  rw [integral_add hintK hI, integral_const_mul] at e1
  rw [integral_const_mul] at e2
  linarith

end ExteriorDecayEstimate

open PlanarFieldEquations ExteriorDecayEstimate in
theorem uniformExpDecayInUnitaryGauge_of_estimates [Fact ExteriorDerivBoundsOfSlice] [Fact DeviationLeDefectDensityInSlice] [Fact CoshWeightedL2LeGradientOnExterior] [Fact DefectIntegralLeAnnulusDeviation] [Fact ExpWeightedBoundOfTailDecay] [Fact CutoffSeedEquationEstimate] :
    UniformExpDecayInUnitaryGauge := by
  intro t₀ t' ht₀ ht'
  obtain ⟨δF, hδF, hF⟩ := (Fact.out : ExteriorDerivBoundsOfSlice) t₀ t' ht₀ ht'
  obtain ⟨δA, hδA, CA, hA⟩ := (Fact.out : DeviationLeDefectDensityInSlice) t₀ t' ht₀ ht'
  obtain ⟨-, -, -, hd0, -⟩ := (Fact.out : CutoffSeedEquationEstimate) t₀ t' ht₀ ht'
  refine ⟨min δF δA, lt_min hδF hδA, fun M => ?_⟩
  obtain ⟨M0, hM0⟩ := hF 0 M 0
  obtain ⟨Cdef, hdefect⟩ := (Fact.out : DefectIntegralLeAnnulusDeviation) t₀ t' ht₀ ht' M0
  set K1 := 3 * max CA 0 with hK1
  have hK1 : 0 ≤ K1 := by positivity
  set L := K1 * max Cdef 0 with hL
  have hL0 : 0 ≤ L := mul_nonneg hK1 (le_max_right _ _)
  set θ := (L + 1) / (L + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hc₁ : 0 < -Real.log θ := by linarith [Real.log_neg hθ0 hθ1]
  obtain ⟨d, hd, hD⟩ := (Fact.out : ExpWeightedBoundOfTailDecay) (-Real.log θ) hc₁
  refine ⟨d, hd, fun E R j hR => ?_⟩
  choose CF hCF using fun k => hF k M 0
  obtain ⟨C, hC⟩ := hD j CF (K1 * |E| * Real.exp (-Real.log θ * (R + 1 / 4 + 1))) (R + 1) (by linarith)
  refine ⟨C, fun c hc hsol hlim hint hE => ?_⟩
  have hslF : ∀ z ∈ openExterior R, InSlice δF (spinorField c z) := fun z hz =>
    ⟨(hsol z hz).2.1.1.trans (min_le_left _ _), (hsol z hz).2.1.2⟩
  have hslA : ∀ z ∈ openExterior R, InSlice δA (spinorField c z) := fun z hz =>
    ⟨(hsol z hz).2.1.1.trans (min_le_right _ _), (hsol z hz).2.1.2⟩
  have hfar : ∀ z ∈ openExterior R, (0 : BoundedPolynomialMap).IsEquivariant ∧
      perturbedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (fun _ => (0 : BoundedPolynomialMap)) c z = 0 ∧ InSlice δF (spinorField c z) ∧ ‖firstFiberPotential c z‖ ≤ M ∧ ‖secondFiberPotential c z‖ ≤ M :=
    fun z hz => ⟨isEquivariant_zero, by rw [perturbedEquations_zero_eq_fieldEquations]; exact (hsol z hz).1, hslF z hz, (hsol z hz).2.2.1,
      (hsol z hz).2.2.2⟩
  have hck : ∀ k, IteratedFDerivBoundedOn k (CF k) (c - hyperbolicProductSeed) (closedExterior (R + 1 / 4)) := fun k =>
    hCF k R c (fun _ => 0) hc contDiffOn_const (iteratedFDerivBoundedOn_zero _ _) hfar
  have hbd : ∀ z ∈ closedExterior (R + 1 / 4), ‖c z - hyperbolicProductSeed z‖ ≤ M0 := fun z hz => by
    have := hM0 R c (fun _ => 0) hc contDiffOn_const (iteratedFDerivBoundedOn_zero _ _) hfar 0 le_rfl z hz
    rwa [norm_iteratedFDeriv_zero] at this
  have hTA := hA (openExterior R) c (isOpen_openExterior R) hc hslA
  have hP1 : ∀ r, R < r → IntegrableOn (fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) (closedExterior r) ∧
      ∫ z in closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z ≤ K1 * ∫ z in closedExterior r, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z :=
    fun r hr => integral_sq_norm_sub_seed_le_defectDensity (Fact.out : CoshWeightedL2LeGradientOnExterior) t₀ t' c R r CA hR hr hc hTA (hd0 hyperbolicPlaneProductMetric c) hlim hint
  have hT : ∀ r, R < r → ∫ z in closedExterior r, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z ≤ E := fun r hr => by
    refine le_trans ?_ hE
    exact setIntegral_mono_set hint (ae_of_all _ fun z => mul_nonneg (hd0 hyperbolicPlaneProductMetric c z) (coshWeight_pos z).le)
      (ae_of_all _ (closedExterior_subset_openExterior hr))
  set G : ℝ → ℝ := fun r => ∫ z in closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z with hG
  have hG0 : ∀ r, 0 ≤ G r := fun r =>
    setIntegral_nonneg (isClosed_closedExterior r).measurableSet fun z _ => mul_nonneg (by positivity) (coshWeight_pos z).le
  have hstep : ∀ r ≥ R + 1 / 4, G (r + 1) ≤ θ * G r := by
    intro r hr
    have hr' : R < r := by linarith
    show (∫ z in closedExterior (r + 1), ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) ≤ θ * ∫ z in closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z
    obtain ⟨-, hTC⟩ := hdefect R r c hR hr' hc (fun z hz => (hsol z hz).1)
      (fun z hz => hbd z (closedExterior_anti hr hz)) (hP1 r hr').1
    have hms1 : MeasurableSet (closedExterior (r + 1)) := (isClosed_closedExterior _).measurableSet
    have hdiff := integral_diff hms1 (hP1 r hr').1 (closedExterior_anti (by linarith : r ≤ r + 1))
    have hI0 : 0 ≤ ∫ z in closedExterior r \ closedExterior (r + 1), ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z :=
      setIntegral_nonneg ((isClosed_closedExterior r).measurableSet.diff hms1) fun z _ =>
        mul_nonneg (by positivity) (coshWeight_pos z).le
    have h3 := hTC.trans (mul_le_mul_of_nonneg_right (le_max_left Cdef 0) hI0)
    rw [hdiff] at h3
    have h4 := (hP1 (r + 1) (by linarith)).2
    have h6 := mul_le_mul_of_nonneg_left h3 hK1
    have hGr : 0 ≤ ∫ z in closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z := hG0 r
    have h5 : (∫ z in closedExterior (r + 1), ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) ≤ L * ((∫ z in closedExterior r, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) -
        ∫ z in closedExterior (r + 1), ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) := by
      rw [hL, mul_assoc]; exact h4.trans h6
    rw [hθ, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hbase : ∀ r ≥ R + 1 / 4, G r ≤ K1 * |E| := by
    intro r hr
    have h1 := (hP1 r (by linarith)).2
    have h2 := hT r (by linarith)
    calc G r ≤ K1 * ∫ z in closedExterior r, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z := h1
      _ ≤ K1 * |E| := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self E)) hK1
  have hdec := le_mul_exp_of_le_mul_add_one G (R + 1 / 4) θ (K1 * |E|) hθ0 hθ1 hstep hbase (by positivity)
  have hres := hC FieldSpace (c - hyperbolicProductSeed) ((hc.mono (openExterior_anti (by linarith))).sub contDiff_hyperbolicProductSeed.contDiffOn)
    (fun k i hi x hx => hck k i hi x (openExterior_subset_closedExterior (by linarith) hx))
    (((hP1 (R + 1) (by linarith)).1).mono_set (openExterior_subset_closedExterior le_rfl))
    (fun ρ hρ => hdec ρ (by linarith))
  rwa [show R + 1 + 2 = R + 3 by ring] at hres

instance instFactUniformExpDecayInUnitaryGauge
    [Fact ExteriorDerivBoundsOfSlice] [Fact DeviationLeDefectDensityInSlice] [Fact CoshWeightedL2LeGradientOnExterior] [Fact DefectIntegralLeAnnulusDeviation] [Fact ExpWeightedBoundOfTailDecay] [Fact CutoffSeedEquationEstimate] : Fact UniformExpDecayInUnitaryGauge :=
  ⟨uniformExpDecayInUnitaryGauge_of_estimates⟩

end MonopoleEquations
