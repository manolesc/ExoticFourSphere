import MonopoleEquations.ExponentialDecay.SpinorSliceIntegralBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay

lemma re_bounds_of_mem_ball {w z : ℂ} {r : ℝ} (hz : z ∈ ball w r) : w.re - r < z.re ∧ z.re < w.re + r := by
  rw [mem_ball, dist_eq_norm] at hz
  have h1 := Complex.abs_re_le_norm (z - w)
  rw [Complex.sub_re] at h1
  have := abs_le.1 (h1.trans hz.le)
  constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt h1 hz)]

lemma iteratedFDerivNorm_const_zero (i : ℕ) (z : ℂ) : iteratedFDerivNorm i (fun _ : ℂ => (0 : MatterSpace)) z = 0 := by
  have h := iteratedFDerivNorm_const_le (0 : MatterSpace) i z
  rw [norm_zero] at h
  exact le_antisymm h (norm_nonneg _)

end SpinorFieldDecay
open SpinorFieldDecay

theorem spinorBoundedOnHalfCylinder [Fact FieldEquationsCoordFormulas] [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] [Fact ConnectionDecayOnHalfCylinder] [Fact SpinorSpectralGap]
    [Fact SharpDecayOnHalfCylinder] [Fact LinearDbarInteriorEstimates] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact RepresentationBracketIdentities] : SpinorBoundedOnHalfCylinder := by
  intro t₀ t' ht₀ ht' τ y u hG hu
  have hE : FieldEquationsCoordFormulas := Fact.out
  have hC : CylinderChartProperties := Fact.out
  have hCF : CylinderFrameFormulas := Fact.out
  have hτ := hG.mem_unitInterval
  obtain ⟨hκ1, hκ2⟩ := two_div_three_le_coneExponent_and_le_one hτ
  obtain ⟨C0, -, -, hph⟩ := hu.exists_expBoundedOnLeftHalfPlane
  obtain ⟨CA, hA⟩ := ((Fact.out : ConnectionDecayOnHalfCylinder) t₀ t' ht₀ ht' τ hτ y u hu).1
  obtain ⟨hTw, -⟩ := isCompatibleTwist_and_twistOperator_comm_imaginaryUnitAction (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (Fact.out : RepresentationBracketIdentities) (Fact.out : FrameChangeActionProperties) y
  obtain ⟨Cd, hCd⟩ := exists_sliceSqNormIntegral_spinorField_le hE hC hCF Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out hτ hu hG hA
  set g : ℂ → ℝ := fun z => ‖spinorField u z‖ ^ 2 with hg
  have hgc : ContinuousOn g {w | w.re < -2} :=
    ((contDiffOn_spinorField hu).continuousOn.mono (fun w (hw : w.re < -2) => show w.re < 1 / 2 by linarith)).norm.pow 2
  have hgper : ∀ w : ℂ, w.re < -2 → g (w + Real.pi * Complex.I) = g w := by
    intro w hw
    have hw' : w ∈ leftHalfPlane (1 / 2) := show w.re < 1 / 2 by linarith
    simp only [hg]
    rw [spinorField_eq_twistOperator_spinorField_add_pi_mul_I hCF hτ hu hw', norm_twistOperator Fact.out Fact.out Fact.out]
  have hL2 : ∀ z₀ : ℂ, z₀.re ≤ -4 →
      IntegrableOn g (ball z₀ (1 / 2)) ∧ ∫ z in ball z₀ (1 / 2), g z ≤ 2 * Cd := fun z₀ hz =>
    integrableOn_ball_and_integral_le_of_periodic hgc (fun w => by positivity) hgper (fun s hs => hCd s hs.le) z₀ (by linarith)
  have hZp : ∀ i, ∃ K, ∀ w : ℂ, w.re < -1 → iteratedFDerivNorm i (spinorPotential τ u) w ≤ K := exists_bound_iteratedFDerivNorm_spinorPotential hC hτ hu hA
  choose Kz hKz using hZp
  set M : ℝ := 2 * |Cd| + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hMsq : 2 * Cd ≤ M ^ 2 := by nlinarith [abs_nonneg Cd, le_abs_self Cd]
  have hLL : ∀ j : ℕ, ∃ C, ∀ w : ℂ, w.re ≤ -4 → iteratedFDerivNorm j (spinorField u) w ≤ C * M := by
    intro j
    set Kp : ℝ := ∑ i ∈ Finset.range (j + 2), |Kz i|
    obtain ⟨C, hC'⟩ := (Fact.out : LinearDbarInteriorEstimates) j (1 / 4) (1 / 2) Kp (by norm_num) (by norm_num)
    refine ⟨C, fun w hw => ?_⟩
    have hball : ∀ z ∈ ball w (1 / 2), z.re < -1 := fun z hz => by linarith [(re_bounds_of_mem_ball hz).2]
    have hball' : ball w (1 / 2) ⊆ leftHalfPlane (1 / 2) := fun z hz => show z.re < 1 / 2 by linarith [hball z hz]
    have hCk : IteratedFDerivBoundedOn (j + 1) Kp (spinorPotential τ u) (ball w (1 / 2)) := by
      intro i hi z hz
      refine (hKz i z (hball z hz)).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i => |Kz i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have heq : ∀ z ∈ ball w (1 / 2), dbar (imaginaryUnitAction 1) (spinorField u) z = spinorPotential τ u z (spinorField u z) + (fun _ : ℂ => (0 : MatterSpace)) z := by
      intro z hz
      rw [add_zero]
      exact derivAlongReal_spinorField_sub_eq_spinorPotential hE hC hτ hu (hball' hz)
    obtain ⟨hi2, hint⟩ := hL2 w hw
    have h := hC' MatterSpace (imaginaryUnitAction 1) hTw.isOrthogonalComplexStructure w (spinorField u) (fun _ => 0) (spinorPotential τ u) M
      ((contDiffOn_spinorField hu).mono hball') contDiffOn_const ((contDiffOn_spinorPotential hC hτ hu).mono hball') hCk heq
      ⟨hi2, hint.trans hMsq⟩ hM0
      (fun i _ => by
        simp only [iteratedFDerivNorm_const_zero]
        refine ⟨?_, ?_⟩
        · simp
        · simp; positivity)
    exact h.1 j le_rfl w (mem_ball_self (by norm_num))
  choose CL hCL using hLL
  refine ⟨fun j => max (CL j * M) (|C0 j| * Real.exp 2), fun j w hw => ?_⟩
  simp only [zero_mul, Real.exp_zero, mul_one]
  by_cases h4 : w.re ≤ -4
  · exact (hCL j w h4).trans (le_max_left _ _)
  · replace h4 := not_le.1 h4
    refine ((hph j w hw).trans ?_).trans (le_max_right _ _)
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (abs_nonneg _)

instance instFactSpinorBoundedOnHalfCylinder
    [Fact FieldEquationsCoordFormulas] [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] [Fact ConnectionDecayOnHalfCylinder] [Fact SpinorSpectralGap]
    [Fact SharpDecayOnHalfCylinder] [Fact LinearDbarInteriorEstimates] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact RepresentationBracketIdentities] : Fact SpinorBoundedOnHalfCylinder :=
  ⟨spinorBoundedOnHalfCylinder⟩

end MonopoleEquations
