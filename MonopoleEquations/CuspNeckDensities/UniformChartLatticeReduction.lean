import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.UniformChartAssembly
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem hasUniformChart_of_const_le [Fact HasUniformChartSpec] {A : ℝ} {S : Set ℂ} {lat : ℤ → ℤ → ℂ} {be : ℂ → ℝ} {D : ℝ → HolomorphicFibreData}
    {C C' σ₀ : ℝ} {Wd : Set ℝ} {z₀ : ℂ} {m : ℝ} (h : HasUniformChart A S lat be D C σ₀ Wd z₀ m) (hC : 1 ≤ C)
    (hC_le : C ≤ C') : HasUniformChart A S lat be D C' σ₀ Wd z₀ m :=
  (Fact.out : HasUniformChartSpec).mono h (by linarith) hC_le le_rfl subset_rfl subset_rfl (fun _ _ => rfl)

theorem le_baseModulus_of_standardHypotheses (P : LengthIndependentData) (hs : P.StandardHypotheses) : (2300 : ℝ) ≤ P.baseModulus := by
  have h1 := hs.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have h2 := hs.isAdmissible.initialDepth_add_two_le_terminalDepth; have h3 := hs.isAdmissible.twenty_le_initialDepth; have h4 := hs.isAdmissible.one_le_lengthOffset
  nlinarith

theorem le_thickRadius_of_standardHypotheses (P : LengthIndependentData) (hs : P.StandardHypotheses) : (32 : ℝ) ≤ P.thickRadius := by
  have h2 := hs.isAdmissible.initialDepth_add_two_le_terminalDepth; have h3 := hs.isAdmissible.twenty_le_initialDepth
  simp only [LengthIndependentData.thickRadius]; linarith

theorem isSmoothNear_complexCoordinate (P : LengthIndependentData) (hs : P.StandardHypotheses) [Fact SmoothDiffeoFamilyClosure] (τ B : ℝ) (hB : P.baseBound - 1 < B) (z : ℂ) :
    IsSmoothNear (P.complexCoordinate τ B) z := by
  obtain ⟨g, hg⟩ := hs.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hop : IsOpen P.admissibleParams := isOpen_lt continuous_const continuous_snd
  have hd := @Fact.out SmoothDiffeoFamilyClosure _
  have := (@hd (ℝ × ℝ) ℝ ℂ _ _ _ _ _ _ P.admissibleParams (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g
    (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g).2.2.2 hop hg (τ, B) hB
  exact Filter.Eventually.of_forall fun y => this.1.contDiffAt

theorem hasUniformChart_add_latticePoint (P : LengthIndependentData) (hs : P.StandardHypotheses) [Fact HasUniformChartSpec] [Fact SmoothDiffeoFamilyClosure] [Fact PunctureEstimatesHold] {t C σ₀ m : ℝ}
    {Wd : Set ℝ} {Dd : ℝ → HolomorphicFibreData} (hD : ∀ σ ∈ Wd, ∃ τ B, P.baseBound - 1 < B ∧ Dd σ = P.fibreData t τ B)
    (h0 : σ₀ ∈ Wd) {y : ℂ} (j k : ℤ)
    (h : HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData Dd C σ₀ Wd y m) :
    HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData Dd C σ₀ Wd (y + rectangularLatticePoint P.baseModulus j k) m := by
  have hl : (10 : ℝ) < P.baseModulus := by linarith [le_baseModulus_of_standardHypotheses P hs]
  have hpun := (Fact.out : PunctureEstimatesHold) P.baseModulus hl
  refine (Fact.out : HasUniformChartSpec).translate_latticePoint P.baseModulus j k h0 h ?_
  intro z hz
  refine ⟨(hpun.isOpen_offPunctures_and_invariant.2 z j k).1.mpr hz, hs.cuspDepthProperties.cuspDepth_add_latticePoint z j k, fun σ hσ => ?_⟩
  obtain ⟨τ, B, hB, hD_eq⟩ := hD σ hσ
  rw [hD_eq]
  exact ⟨isSmoothNear_complexCoordinate P hs τ B hB z, hs.phaseFormProperties.carriesHolomorphicallyAt_add_latticePoint t τ B hB z hz j k⟩

theorem latticePoint_neg (l : ℝ) (j k : ℤ) : rectangularLatticePoint l (-j) (-k) = -rectangularLatticePoint l j k := by
  simp only [rectangularLatticePoint]; push_cast; ring

theorem latticeReduce_add_latticePoint (l : ℝ) (x : ℂ) : latticeReduce l x + rectangularLatticePoint l (realLatticeIndex l x) (imagLatticeIndex x) = x := by
  simp only [latticeReduce]; ring

theorem three_mul_exp_neg_two_mul_baseModulus_lt_one (P : LengthIndependentData) (hs : P.StandardHypotheses) : 3 * Real.exp (-(2 * P.baseModulus)) < 1 := by
  have h := Real.add_one_le_exp (2 * P.baseModulus)
  have hl := le_baseModulus_of_standardHypotheses P hs
  have h2 : Real.exp (-(2 * P.baseModulus)) * Real.exp (2 * P.baseModulus) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-(2 * P.baseModulus))]

theorem latticeReduce_mem_and_cuspDepth_eq (P : LengthIndependentData) (hs : P.StandardHypotheses) [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] {x₀ : ℂ} (hx₀ : x₀ ∈ offPunctures P.baseModulus) :
    latticeReduce P.baseModulus x₀ ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData (latticeReduce P.baseModulus x₀) = P.cuspDepthOfData x₀ ∧ |(latticeReduce P.baseModulus x₀).re| ≤ P.baseModulus / 2 ∧
      |(latticeReduce P.baseModulus x₀).im| ≤ π := by
  have hl := le_baseModulus_of_standardHypotheses P hs
  have hpun := (Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)
  have hr := (Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce P.baseModulus (by linarith) x₀
  have e := latticeReduce_add_latticePoint P.baseModulus x₀
  refine ⟨?_, ?_, hr.1, hr.2.1⟩
  · have := (hpun.isOpen_offPunctures_and_invariant.2 (latticeReduce P.baseModulus x₀) (realLatticeIndex P.baseModulus x₀) (imagLatticeIndex x₀)).1
    rw [e] at this; exact this.mp hx₀
  · have := hs.cuspDepthProperties.cuspDepth_add_latticePoint (latticeReduce P.baseModulus x₀) (realLatticeIndex P.baseModulus x₀) (imagLatticeIndex x₀)
    rw [e] at this; exact this.symm

theorem cuspDepth_eq_zero_of_thickRadius_le_abs_re (P : LengthIndependentData) (hs : P.StandardHypotheses) {x₀ : ℂ} (hx₀ : x₀ ∈ offPunctures P.baseModulus)
    (hre : P.thickRadius ≤ |(latticeReduce P.baseModulus x₀).re|) : P.cuspDepthOfData x₀ = 0 := by
  by_contra h
  have h1 := (hs.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x₀ hx₀ h).1
  have h2 := Complex.abs_re_le_norm (latticeReduce P.baseModulus x₀)
  have h3 := three_mul_exp_neg_two_mul_baseModulus_lt_one P hs
  have h4 := le_thickRadius_of_standardHypotheses P hs
  linarith

theorem cuspDepth_eq_zero_of_norm_latticeReduce_lt_one (P : LengthIndependentData) (hs : P.StandardHypotheses) [Fact PunctureEstimatesHold] {x₀ : ℂ} (hx₀ : x₀ ∈ offPunctures P.baseModulus)
    (hn : ‖latticeReduce P.baseModulus x₀‖ < 1) (h1 : logNorm (localCoordAtOne (exp (latticeReduce P.baseModulus x₀))) < -P.thickRadius)
    (h2 : -logNorm (localCoordAtOne (exp (latticeReduce P.baseModulus x₀))) ≤ 2 * P.baseModulus - P.thickRadius) : P.cuspDepthOfData x₀ = 0 := by
  by_contra h
  have hsup := (hs.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x₀ hx₀ h).2.2
  have hl := le_baseModulus_of_standardHypotheses P hs
  have ha := le_thickRadius_of_standardHypotheses P hs
  have hpun := (Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)
  set y := latticeReduce P.baseModulus x₀
  have hX : localCoordAtOne (exp y) ≠ 0 := by
    intro h0; rw [h0] at h1; simp [logNorm] at h1; linarith
  have hpos : 0 < ‖localCoordAtOne (exp y)‖ := norm_pos_iff.mpr hX
  have hbig : 3 * Real.exp (-(2 * P.baseModulus)) ≤ ‖localCoordAtOne (exp y)‖ := by
    have e1 : ‖localCoordAtOne (exp y)‖ = Real.exp (logNorm (localCoordAtOne (exp y))) := by
      simp only [logNorm]; rw [Real.exp_log hpos]
    have e2 : Real.exp (-(2 * P.baseModulus) + P.thickRadius) ≤ Real.exp (logNorm (localCoordAtOne (exp y))) :=
      Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp (-(2 * P.baseModulus) + P.thickRadius) = Real.exp (-(2 * P.baseModulus)) * Real.exp P.thickRadius := Real.exp_add _ _
    have e4 := Real.add_one_le_exp P.thickRadius
    have e5 := Real.exp_pos (-(2 * P.baseModulus))
    nlinarith
  have hm := hpun.abs_logNorm_le_two_of_between y (by linarith) (Or.inr hbig)
  have hs1 := hs.isAdmissible.twenty_le_initialDepth
  linarith

end MonopoleEquations.UniformChartAssembly
