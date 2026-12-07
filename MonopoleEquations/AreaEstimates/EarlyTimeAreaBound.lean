import MonopoleEquations.AreaEstimates.LatticeReductionMeasurability
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.EarlyTimeAreaBound
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem continuousOn_density (P : LengthIndependentData) (hP : P.StandardHypotheses) : ContinuousOn (fun q : ℝ × ℝ × ℂ => P.density q.1 q.2.1 P.baseBound q.2.2)
    {q | |q.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2.2 ∈ P.densityDomain q.1} := by
  have hsm := hP.densityProperties.contDiffOn_density.continuousOn
  have he : Continuous fun q : ℝ × ℝ × ℂ => (((q.1, q.2.1, P.baseBound), q.2.2) : (ℝ × ℝ × ℝ) × ℂ) := by fun_prop
  have hm : MapsTo (fun q : ℝ × ℝ × ℂ => (((q.1, q.2.1, P.baseBound), q.2.2) : (ℝ × ℝ × ℝ) × ℂ))
      {q | |q.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2.2 ∈ P.densityDomain q.1}
      {q | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1} := by
    intro q hq
    exact ⟨by linarith, hq.1, hq.2⟩
  have h2 := hsm.comp he.continuousOn hm
  exact h2.congr fun q _ => rfl

theorem continuous_abs_det_fderiv_complexCoordinate (P : LengthIndependentData) (hP : P.StandardHypotheses) :
    Continuous (fun q : ℝ × ℝ × ℂ => |(fderiv ℝ (P.complexCoordinate q.2.1 P.baseBound) q.2.2).det|) := by
  obtain ⟨g, hg⟩ := hP.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hc : ContDiff ℝ ∞ fun p : (ℝ × ℝ × ℂ) × ℂ => (((p.1.2.1, P.baseBound), p.2) : (ℝ × ℝ) × ℂ) := by fun_prop
  have hZ0 := hg.contDiffOn_map.comp_contDiff hc fun p => ⟨show P.baseBound - 1 < P.baseBound by linarith, mem_univ _⟩
  have hZ : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × ℝ × ℂ) (y : ℂ) => P.complexCoordinate q.2.1 P.baseBound y) := by
    convert hZ0 using 1
    funext p; rfl
  have hd := hZ.fderiv (g := fun q : ℝ × ℝ × ℂ => q.2.2) (n := 0) (by fun_prop) (by simp)
  exact continuous_abs.comp (ContinuousLinearMap.continuous_det.comp hd.continuous)

theorem boundedAreaEarlyTime (P : LengthIndependentData) (hP : P.StandardHypotheses) : P.BoundedAreaEarlyTime := by
  intro b
  have ok := hP.isAdmissible
  have hl0 : 0 < P.baseModulus := by have := ten_lt_baseModulus P ok; linarith
  have hT : 0 < scaleOfModulus P.constants P.baseModulus := by unfold scaleOfModulus; have := ok.one_le_lengthOffset; positivity
  have hbeC : ContinuousOn P.cuspDepthOfData (offPunctures P.baseModulus) := hP.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn
  have hKbc : IsCompact {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b} := hP.cuspDepthProperties.isCompact_cuspDepth_sublevel b
  have hK0 : IsCompact (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ (Icc (0:ℝ) 6 ×ˢ
      {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b})) :=
    isCompact_Icc.prod (isCompact_Icc.prod hKbc)
  have hh : ContinuousOn (fun q : ℝ × ℝ × ℂ => q.1 * (P.constants.lengthOffset + P.cuspDepthOfData q.2.2)) (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ
      (Icc (0:ℝ) 6 ×ˢ {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b})) := by
    refine continuous_fst.continuousOn.mul (continuousOn_const.add ?_)
    exact hbeC.comp continuous_snd.snd.continuousOn (fun q hq => hq.2.2.1)
  have hK := hK0.of_isClosed_subset
    (hh.preimage_isClosed_of_isClosed hK0.isClosed (isClosed_Iic (a := (1 / 2 : ℝ)))) inter_subset_left
  have hsub : (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ (Icc (0:ℝ) 6 ×ˢ
      {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b})) ∩
      (fun q : ℝ × ℝ × ℂ => q.1 * (P.constants.lengthOffset + P.cuspDepthOfData q.2.2)) ⁻¹' Iic (1 / 2) ⊆
      {q | |q.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2.2 ∈ P.densityDomain q.1} := by
    rintro q ⟨⟨⟨ht0, ht1⟩, -, hx, -⟩, hq⟩
    have hq' : q.1 * (P.constants.lengthOffset + P.cuspDepthOfData q.2.2) ≤ 1 / 2 := hq
    refine ⟨?_, hx, ?_⟩
    · rw [abs_of_nonneg ht0]; linarith
    · rw [abs_of_nonneg ht0]; linarith
  have hdens : ContinuousOn (fun q : ℝ × ℝ × ℂ =>
      Real.exp (P.density q.1 q.2.1 P.baseBound q.2.2) * |(fderiv ℝ (P.complexCoordinate q.2.1 P.baseBound) q.2.2).det|) _ :=
    (Real.continuous_exp.comp_continuousOn ((continuousOn_density P hP).mono hsub)).mul (continuous_abs_det_fderiv_complexCoordinate P hP).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdens
  refine ⟨max M 0 * (volume {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b}).toReal, ?_⟩
  intro t ht τ hτ
  have hS : P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b} ⊆ {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b} := by
    rintro x ⟨⟨⟨hF, hSf⟩, -⟩, hb⟩
    have := abs_re_le_and_abs_im_le_of_mem_fundamentalRectangle hl0 hF
    exact ⟨hSf, this.1, this.2, hb⟩
  calc ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b}, P.areaDensity t τ P.baseBound x
      ≤ ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b}, ENNReal.ofReal (max M 0) := by
        refine setLIntegral_mono' (measurableSet_densityRegion_inter_cuspDepth_le P hbeC t b) fun x hx => ?_
        apply ENNReal.ofReal_le_ofReal
        have hq := hM (t, τ, x) ⟨⟨ht, hτ, hS hx⟩, hx.1.2⟩
        rw [Real.norm_eq_abs] at hq
        exact (le_abs_self _).trans (hq.trans (le_max_left _ _))
    _ = ENNReal.ofReal (max M 0) * volume (P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b}) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (max M 0) *
        volume {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b} := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal hKbc.measure_lt_top.ne]

end MonopoleEquations.EarlyTimeAreaBound
