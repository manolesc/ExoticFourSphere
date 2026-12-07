import MonopoleEquations.ThinTubeGluing.CutoffModelSolution
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions BranchedCoverPerturbedEquations
namespace CutoffModelSolution

variable {R₁ R₂ δ R ρ : ℝ} {e : ℂ → BoundedPolynomialMap} {y : Fin 4 → ℝ} {zU c' : ℂ → FieldSpace}

theorem contDiffOn_and_equivariant_of_weightedConfiguration [Fact WeightedGaugeGroupAction] (hW : WeightedConfiguration 0 y c') : ContDiffOn ℝ ∞ c' puncturedPlane ∧ ∀ z ∈ puncturedPlane, c' z = fieldSymmetryAction negationLift (c' (-z)) := by
  have h := ((Fact.out : WeightedGaugeGroupAction) 0 ⟨le_rfl, zero_le_one⟩ y).2.2.2.2.2.2.2.1 c' hW
  exact ⟨h.1, h.2.1⟩

theorem positiveAction_one [Fact FrameChangeActionProperties] (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction 1 w = w := by
  have h := congrArg Prod.snd (congrArg WithLp.ofLp ((Fact.out : FrameChangeActionProperties).2.1 (WithLp.toLp 2 (0, w) : FieldSpace)))
  simpa [fieldSymmetryAction_snd] using h

theorem polynomialToBranchedFrame_eq_zero_of_le_norm (hM : IsNormalizedModelSolution R₁ R₂ e y δ R zU) {u : ℂ} (h : R₂ ≤ ‖threeHalvesPow u‖) : polynomialToBranchedFrame e u = 0 := by
  rw [polynomialToBranchedFrame, hM.perturbation_admissible.eq_zero_of_norm_le_or_ge _ (Or.inr h), boundedPolynomialMap_conjugate_zero]

theorem fieldEquations_eq_zero_of_le_norm [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] (hM : IsNormalizedModelSolution R₁ R₂ e y δ R zU) (hW : WeightedConfiguration 0 y c') (hX : IsBranchedExtension y c' zU)
    {ζ : ℂ} (hζ : R₂ ≤ ‖ζ‖) (hζ0 : ζ ≠ 0) : fieldEquations firstRepCouplings (warpedMetric 0) c' ζ = 0 := by
  obtain ⟨hzu, hu0⟩ := threeHalvesPow_cpow_two_thirds_and_ne_zero hζ0
  set u := ζ ^ (2 / 3 : ℂ)
  have hc := contDiffOn_and_equivariant_of_weightedConfiguration hW
  have h0 := hM.isEquivariantFiniteDefectSolution.eqn_eq_zero u
  rw [perturbedEquations_eq_fieldEquations_of_eq_zero (polynomialToBranchedFrame_eq_zero_of_le_norm hM (by rw [hzu]; exact hζ))] at h0
  have hl : zU =ᶠ[𝓝 u] toBranchedFrame y c' := by
    filter_upwards [isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane_of_ne_zero hu0)] with v hv
    exact hX.2 v hv
  have h1 : fieldEquations firstRepCouplings branchedCoverMetric (toBranchedFrame y c') u = 0 := by rw [← fieldEquations_congr_of_eventuallyEq hl]; exact h0
  rw [fieldEquations_toBranchedFrame_eq hM.type_mem_typical hc.1 hc.2 hu0, hzu] at h1
  exact equationSymmetryAction_injective (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)) (h1.trans (map_zero _).symm)

theorem six_le_and_add_four_le_of_isNormalizedModelSolution (hM : IsNormalizedModelSolution R₁ R₂ e y δ R zU) : 6 ≤ R ∧ R₂ + 4 ≤ R ∧ 2 ≤ R₂ := by
  obtain ⟨h1, h2, h3⟩ := hM.radius_bounds; exact ⟨by linarith, h3, by linarith⟩

theorem cutoffError_eq_fieldEquations_of_le_norm [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] [Fact DeformationOperatorCalculus] [Fact WarpedFrameFormulas] [Fact ExactTubeSeedProperties] [Fact InterpolatedMetricFamilyProperties]
    (hM : IsNormalizedModelSolution R₁ R₂ e y δ R zU) (hW : WeightedConfiguration 0 y c') (hX : IsBranchedExtension y c' zU) (hρ : R ≤ ρ) {ζ : ℂ}
    (hζ : ρ + 1 / 4 ≤ ‖ζ‖) : cutoffError ρ (tipCutoffDeviation c') ζ = fieldEquations firstRepCouplings (warpedMetric 0) (cutoffConfiguration ρ c') ζ := by
  obtain ⟨h6, h4, h2⟩ := six_le_and_add_four_le_of_isNormalizedModelSolution hM
  have hn : 2 < ‖ζ‖ := by linarith
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
  exact (fieldEquations_cutoffConfiguration_eq_cutoffError (contDiffOn_and_equivariant_of_weightedConfiguration hW).1 ρ hn (fieldEquations_eq_zero_of_le_norm hM hW hX (by linarith) hζ0)).symm

theorem cutoffError_eq_equationSymmetryAction_neg [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] [Fact DeformationOperatorCalculus] [Fact WarpedFrameFormulas] [Fact ExactTubeSeedProperties] [Fact InterpolatedMetricFamilyProperties] [Fact ConformalCoordChangeCovariance]
    (hM : IsNormalizedModelSolution R₁ R₂ e y δ R zU) (hW : WeightedConfiguration 0 y c') (hX : IsBranchedExtension y c' zU) (hρ : R ≤ ρ) (z : ℂ) :
    cutoffError ρ (tipCutoffDeviation c') z = equationSymmetryAction negationLift (cutoffError ρ (tipCutoffDeviation c') (-z)) := by
  obtain ⟨h6, h4, h2⟩ := six_le_and_add_four_le_of_isNormalizedModelSolution hM
  have hρ0 : 0 ≤ ρ := by linarith
  by_cases h : ‖z‖ < ρ + 1 / 4 ∨ ρ + 3 / 4 < ‖z‖
  · rw [cutoffError_eq_zero hρ0 _ h, cutoffError_eq_zero hρ0 _ (by rwa [norm_neg]), map_zero]
  · push_neg at h
    have hz0 : z ≠ 0 := by intro h'; rw [h', norm_zero] at h; linarith [h.1]
    rw [cutoffError_eq_fieldEquations_of_le_norm hM hW hX hρ h.1, cutoffError_eq_fieldEquations_of_le_norm hM hW hX hρ (by rw [norm_neg]; exact h.1)]
    have hc := contDiffOn_and_equivariant_of_weightedConfiguration hW
    exact fieldEquations_eq_equationSymmetryAction_neg (contDiffOn_cutoffConfiguration ρ hc.1) (cutoffConfiguration_eq_fieldSymmetryAction_neg ρ hc.2) (mem_puncturedPlane_of_ne_zero hz0)

def cutoffPerturbation (Fr : MatterSpace → EquationSpace →L[ℝ] EquationSpace) (ρ : ℝ) (c' : ℂ → FieldSpace) (z : ℂ) (v : MatterSpace) : EquationSpace := Fr v (cutoffError ρ (tipCutoffDeviation c') z)

theorem branchedFrameChange_eq_spinFrameChange_mul (y : Fin 4 → ℝ) (u : ℂ) [Fact FrameChangeActionProperties] :
    branchedFrameChange y u = spinFrameChange u * ((1 : ℍ), (1 : ℍ), torusExp (-(3 / 2 : ℝ) • y) (Complex.arg u)) := by
  rw [branchedFrameChange, spinFrameChange, ← rotationLift_zero, ← rotationLift_add, add_zero, one_mul]

theorem perturbedEquations_cutoffModelSolution_eq_rhsFromZetaFrame [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] [Fact DeformationOperatorCalculus] [Fact WarpedFrameFormulas] [Fact ExactTubeSeedProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BranchedCoverMetricProperties]
    (hM : IsNormalizedModelSolution R₁ R₂ e y δ R zU) (hW : WeightedConfiguration 0 y c') (hX : IsBranchedExtension y c' zU) (hρ : R ≤ ρ)
    {Fr : MatterSpace → EquationSpace →L[ℝ] EquationSpace} {δ₀ : ℝ} (hδ : δ ≤ δ₀ / 2)
    (hFeqv : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v w, Fr (bifundamentalDoubletFirstRep.groupAction g v) w = equationSymmetryAction (1, 1, g) (Fr v w))
    (hFsl : ∀ φ ∈ normalSlice, ‖φ‖ < δ₀ / 2 → ∀ w, Fr (firstRepBasePointAtOne + φ) w = w) (x : RealFourSpace) :
    perturbedEquations firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) (cutoffModelSolution ρ y zU) (planeComplexCoord x) = rhsFromZetaFrame (cutoffPerturbation Fr ρ c') x (cutoffModelSolution ρ y zU (planeComplexCoord x)).snd := by
  obtain ⟨h6, h4, h2⟩ := six_le_and_add_four_le_of_isNormalizedModelSolution hM
  have hρ0 : 0 ≤ ρ := by linarith
  set u := planeComplexCoord x with hu
  by_cases hA : ‖threeHalvesPow u‖ < ρ + 1 / 4
  · have h1 : perturbedEquations firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) (cutoffModelSolution ρ y zU) u = perturbedEquations firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) zU u := by
      simp only [perturbedEquations]
      rw [fieldEquations_congr_of_eventuallyEq (cutoffModelSolution_eventuallyEq_self_of_norm_lt hρ0 hA), cutoffModelSolution_eq_self_of_norm_le hρ0 (le_of_lt hA)]
    rw [h1]
    have h2 : perturbedEquations firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) zU u = 0 := hM.isEquivariantFiniteDefectSolution.eqn_eq_zero u
    rw [h2]
    simp only [rhsFromZetaFrame, cutoffPerturbation]
    rw [← hu, cutoffError_eq_zero hρ0 _ (Or.inl hA), map_zero, map_zero]
  · push_neg at hA
    have hu0 : u ≠ 0 := ne_zero_of_norm_threeHalvesPow_pos (by linarith)
    rw [perturbedEquations_eq_fieldEquations_of_eq_zero (polynomialToBranchedFrame_eq_zero_of_le_norm hM (by linarith)), fieldEquations_congr_of_eventuallyEq (cutoffModelSolution_eventuallyEq_toBranchedFrame hX hu0),
      fieldEquations_toBranchedFrame_eq hM.type_mem_typical (contDiffOn_cutoffConfiguration ρ (contDiffOn_and_equivariant_of_weightedConfiguration hW).1) (cutoffConfiguration_eq_fieldSymmetryAction_neg ρ (contDiffOn_and_equivariant_of_weightedConfiguration hW).2) hu0, ← cutoffError_eq_fieldEquations_of_le_norm hM hW hX hρ hA]
    have hx : R - 2 ≤ threeHalvesRadius x := by show R - 2 ≤ ‖threeHalvesPow (planeComplexCoord x)‖; linarith
    obtain ⟨⟨φ, hφs, hφn, hφe⟩, -⟩ := isUnitaryGauge_pullback_cutoffModelSolution (ρ := ρ) hρ0 (hM.isUnitaryGauge_far x hx)
    have hS : (cutoffModelSolution ρ y zU u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) (firstRepBasePointAtOne + φ) := hφe
    set T := torusExp (-(3 / 2 : ℝ) • y) (Complex.arg u)
    have hT : T ∈ unitary (GaugeAmbientAlgebra 2 2) := torusExp_mem_unitary _ _
    have hkS : spinFrameChange u ∈ unitary (SpinGaugeMonoid 2 2) := rotationLift_mem_unitary _ (one_mem _)
    have hT1 : ((1 : ℍ), (1 : ℍ), T) ∈ unitary (SpinGaugeMonoid 2 2) := by rw [← rotationLift_zero]; exact rotationLift_mem_unitary 0 hT
    have hz : toZetaFrame x (cutoffModelSolution ρ y zU u).snd = bifundamentalDoubletFirstRep.groupAction T (firstRepBasePointAtOne + φ) := by
      show bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u)) (cutoffModelSolution ρ y zU u).snd = _
      rw [hS, branchedFrameChange_eq_spinFrameChange_mul, bifundamentalDoubletFirstRep_positiveAction_mul hkS hT1, ← bifundamentalDoubletFirstRep_positiveAction_mul (Unitary.star_mem hkS) hkS,
        Unitary.star_mul_self_of_mem hkS, positiveAction_one, positiveAction_one_one_eq_groupAction]
    simp only [rhsFromZetaFrame, cutoffPerturbation]
    rw [← hu, hz, hFeqv T hT, hFsl φ hφs (by linarith), ← equationSymmetryAction_mul hkS hT1, ← branchedFrameChange_eq_spinFrameChange_mul]

end CutoffModelSolution
end MonopoleEquations
