import MonopoleEquations.WeightedAnalysis.ScaledConfigurationAdditivity
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem linearizedEquations_add (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) (c v w : ℂ → FieldSpace) {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    linearizedEquations t m c (v + w) z = linearizedEquations t m c v z + linearizedEquations t m c w z := by
  have h2 := (hLF m U hm t c (v + w) z hz hc (hv.add hw)).2.1
  have h2v := (hLF m U hm t c v z hz hc hv).2.1
  have h2w := (hLF m U hm t c w z hz hc hw).2.1
  have hL := deformationFirstOrderPart_add hLF hm c v w hz hc hv hw
  refine equationSpace_ext (fun k => ?_) ?_
  · have a := congrArg (fun x : DeformationTarget => x.fst.snd k) h2
    change (linearizedEquations t m c (v + w) z).fst k = (deformationFirstOrderPart m c (v + w) z + deformationMassPart t (spinorField c z) ((v + w) z)).fst.snd k at a
    have b := congrArg (fun x : DeformationTarget => x.fst.snd k) h2v
    change (linearizedEquations t m c v z).fst k = (deformationFirstOrderPart m c v z + deformationMassPart t (spinorField c z) (v z)).fst.snd k at b
    have b' := congrArg (fun x : DeformationTarget => x.fst.snd k) h2w
    change (linearizedEquations t m c w z).fst k = (deformationFirstOrderPart m c w z + deformationMassPart t (spinorField c z) (w z)).fst.snd k at b'
    rw [orthogonalSum_fst_add, PiLp.add_apply, a, b, b', hL, Pi.add_apply, deformationMassPart_add]
    simp only [orthogonalSum_fst_add, orthogonalSum_snd_add, PiLp.add_apply]; abel
  · have a := congrArg (fun x : DeformationTarget => x.snd) h2
    change (linearizedEquations t m c (v + w) z).snd = (deformationFirstOrderPart m c (v + w) z + deformationMassPart t (spinorField c z) ((v + w) z)).snd at a
    have b := congrArg (fun x : DeformationTarget => x.snd) h2v
    change (linearizedEquations t m c v z).snd = (deformationFirstOrderPart m c v z + deformationMassPart t (spinorField c z) (v z)).snd at b
    have b' := congrArg (fun x : DeformationTarget => x.snd) h2w
    change (linearizedEquations t m c w z).snd = (deformationFirstOrderPart m c w z + deformationMassPart t (spinorField c z) (w z)).snd at b'
    rw [orthogonalSum_snd_add, a, b, b', hL, Pi.add_apply, deformationMassPart_add]
    simp only [orthogonalSum_snd_add]; abel

theorem exists_continuousLinear_equationQuadraticPart : ∃ L : (GaugeFactor 2 2 → ℝ) → FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace, ∀ c u v, L c u v = bifundamentalDoubletFirstRep.equationQuadraticPart c u v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨L, -, hL⟩, -⟩ := fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  exact ⟨L, hL⟩

theorem linearizedEquations_add_background (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) (c v w : ℂ → FieldSpace) {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    linearizedEquations t m (c + v) w z = linearizedEquations t m c w z + bifundamentalDoubletFirstRep.equationQuadraticPart t (v z) (w z) + bifundamentalDoubletFirstRep.equationQuadraticPart t (w z) (v z) := by
  have e1 := (hLF m U hm t c (v + w) z hz hc (hv.add hw)).1
  have e2 := (hLF m U hm t (c + v) w z hz (hc.add hv) hw).1
  have e3 := (hLF m U hm t c v z hz hc hv).1
  obtain ⟨L, hL⟩ := exists_continuousLinear_equationQuadraticPart
  rw [add_assoc] at e2
  have : linearizedEquations t m (c + v) w z = fieldEquations t m (c + (v + w)) z - fieldEquations t m (c + v) z - quadraticPart t (w z) := by
    rw [e2]; abel
  rw [this, e1, e3, linearizedEquations_add hLF hm t c v w hz hc hv hw]
  simp only [quadraticPart, Pi.add_apply, ← hL, map_add, ContinuousLinearMap.add_apply]; abel

theorem gaugeFixingCondition_add_background (hLF : LinearizationCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) (c v w : ℂ → FieldSpace) {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    gaugeFixingCondition t m (c + v) w z = gaugeFixingCondition t m c w z - ∑ i, InfinitesimalGaugeAlgebra.bracket ((v z).fst i) ((w z).fst i) -
      (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual (v z).snd (w z).snd) := by
  obtain ⟨-, h2, p3, -⟩ := hLF m U hm t (c + v) w z hz (hc.add hv) hw
  obtain ⟨-, h2', q3, -⟩ := hLF m U hm t c w z hz hc hw
  have a := congrArg (fun x : DeformationTarget => x.fst.fst) h2
  change gaugeFixingCondition t m (c + v) w z = (deformationFirstOrderPart m (c + v) w z + deformationMassPart t (spinorField (c + v) z) (w z)).fst.fst at a
  have b := congrArg (fun x : DeformationTarget => x.fst.fst) h2'
  change gaugeFixingCondition t m c w z = (deformationFirstOrderPart m c w z + deformationMassPart t (spinorField c z) (w z)).fst.fst at b
  have key : (deformationFirstOrderPart m (c + v) w z).fst.fst = (deformationFirstOrderPart m c w z).fst.fst - ∑ i, InfinitesimalGaugeAlgebra.bracket ((v z).fst i) ((w z).fst i) := by
    apply eq_of_exp_smul_eq (2 * m.logConformalFactor z)
    rw [smul_sub, p3, q3, adjointCovDerivRe_add_background, adjointCovDerivIm_add_background, firstFiberPotential_add, secondFiberPotential_add]
    simp only [Pi.add_apply, potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, Fin.sum_univ_four, exp_two_mul_eq_mul_self, smul_smul]
    module
  rw [a, b, orthogonalSum_fst_add, orthogonalSum_fst_add, key, spinorField_add, Pi.add_apply, deformationMassPart_fst_fst_add_spinor, orthogonalSum_fst_add, orthogonalSum_fst_add]
  simp only [spinorField]; abel

end MonopoleEquations.ScaledConfigurationCalculus
