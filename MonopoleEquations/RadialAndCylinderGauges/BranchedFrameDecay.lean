import MonopoleEquations.RadialAndCylinderGauges.BranchedFrameFieldExponentialBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations BranchedFrameRegularity

theorem branchedFrameDecayBounds [Fact WeightedVariationCharacterization] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOIffExpBound]
    [Fact GaugeActionCoordFormulas] : BranchedFrameDecayBounds := by
  intro y hy c s₁ hc hA0
  obtain ⟨hsm, heq, -, -, -, -, -, -, -, -, -, ha1, ha3, hph, C0, -, hCAh⟩ :=
    ((Fact.out : WeightedVariationCharacterization) 0 ⟨le_rfl, zero_le_one⟩).2.2 y c hc
  set s₀ : ℝ := min (-6) (s₁ - 2) with hs₀
  have hs0a : s₀ ≤ -6 := min_le_left _ _
  have hs0b : s₀ ≤ s₁ - 2 := min_le_right _ _
  have hlogQuarter : -6 ≤ Real.log (1 / 4) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  obtain ⟨C1, hAhG⟩ := expBounded_potentialIm_toCylinderFrameOfBranched hy hsm heq (s₀ := s₀) (by linarith) hCAh
  obtain ⟨⟨CA, hCA⟩, CB, hCB⟩ := expBounded_potentialRe_and_potentialIm_branchedCoverMetric hy hsm heq (show s₀ < s₁ by linarith) hA0 hAhG
  obtain ⟨C3, hC3⟩ := expBounded_firstFiberPotential_toBranchedFrame_exp hy hsm heq (s₀ := s₀) (by linarith) ha1
  obtain ⟨C4, hC4⟩ := expBounded_secondFiberPotential_toBranchedFrame_exp hy hsm heq (s₀ := s₀) (by linarith) ha3
  obtain ⟨C5, hC5⟩ := expBounded_spinorField_toBranchedFrame_exp hy hsm heq (s₀ := s₀) (by linarith) hph
  set ρ := Real.exp (s₀ / (3 / 2)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hlogρ : Real.log ρ = s₀ / (3 / 2) := Real.log_exp _
  have hρ8 : ρ ≤ 1 / 8 := by
    have h1 : Real.exp (s₀ / (3 / 2)) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h3 : Real.exp (-4) * (Real.exp 2 * Real.exp 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h4 : Real.exp (-4) * 9 ≤ 1 := by
      nlinarith [mul_le_mul h2 h2 (by norm_num) (by positivity), Real.exp_pos (-4)]
    linarith
  have hFs := (toBranchedFrame_contDiffOn_and_eq_gaugeAction hy hsm heq).1
  have hsub : puncturedDisc (2 * ρ) ⊆ puncturedPlane := fun u hu => hu.2
  have hσ : ContDiffOn ℝ ∞ branchedCoverMetric.logConformalFactor puncturedPlane := branchedCoverMetric_isSmoothPositiveOn_univ.contDiffOn_logConformalFactor.mono (Set.subset_univ _)
  have P := (Fact.out : ScaledDerivBigOIffExpBound)
  refine ⟨ρ, hρ0, hρ8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (P GaugeAlgebra _ ρ _ hρ0 ((contDiffOn_potentialRe hσ hFs).mono hsub)).2 ⟨CA, by rw [hlogρ]; exact hCA⟩
  · exact (P GaugeAlgebra _ ρ _ hρ0 ((contDiffOn_potentialIm hσ hFs).mono hsub)).2 ⟨CB, by rw [hlogρ]; exact hCB⟩
  · exact (P GaugeAlgebra _ ρ _ hρ0 ((contDiffOn_firstFiberPotential hFs).mono hsub)).2 ⟨C3, by rw [hlogρ]; exact hC3⟩
  · exact (P GaugeAlgebra _ ρ _ hρ0 ((contDiffOn_secondFiberPotential hFs).mono hsub)).2 ⟨C4, by rw [hlogρ]; exact hC4⟩
  · exact (P MatterSpace _ ρ _ hρ0 ((contDiffOn_spinorField hFs).mono hsub)).2 ⟨C5, by rw [hlogρ]; exact hC5⟩
  · intro u hu
    have hu0 : u ≠ 0 := hu.2
    have hun : ‖u‖ < 2 * ρ := by simpa using hu.1
    have hwu : expTwoThirds (((3 / 2 : ℝ) : ℂ) * Complex.log u) = u := by rw [expTwoThirds_three_halves_mul, Complex.exp_log hu0]
    have hwre : (((3 / 2 : ℝ) : ℂ) * Complex.log u).re < s₁ := by
      have e : (((3 / 2 : ℝ) : ℂ) * Complex.log u).re = 3 / 2 * Real.log ‖u‖ := by
        simp [Complex.log_re]
      rw [e]
      have h1 : Real.log ‖u‖ < Real.log (2 * ρ) := Real.log_lt_log (norm_pos_iff.2 hu0) hun
      rw [Real.log_mul (by norm_num) hρ0.ne', hlogρ] at h1
      have h2 := Real.log_two_lt_d9
      linarith
    have hP0 : potentialRe (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) (((3 / 2 : ℝ) : ℂ) * Complex.log u) = 0 := by
      rw [(components_toBranchedFrame_eq_adjointAction hy hsm heq _).1, hA0 _ hwre, map_zero]
    have hP := (potential_toCylinderFrameOfBranched_eq_branchedCoverMetric (y := y) (c := c) (((3 / 2 : ℝ) : ℂ) * Complex.log u)).1
    rw [hP0, hwu] at hP
    exact (smul_eq_zero.1 hP.symm).resolve_left (by norm_num)

instance instFactBranchedFrameDecayBounds
    [Fact WeightedVariationCharacterization] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact GaugeActionCoordFormulas] :
    Fact BranchedFrameDecayBounds := ⟨branchedFrameDecayBounds⟩

end MonopoleEquations
