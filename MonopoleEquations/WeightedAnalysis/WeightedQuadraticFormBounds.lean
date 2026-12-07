import MonopoleEquations.WeightedAnalysis.WeightedQuadraticFormBilinear
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations.WeightedQuadraticForm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem isScaledDerivBoundedFamily_sum_sum_sum {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fact ScaledDerivBoundedCalculus]
    (f : Fin 3 → Fin 3 → Fin 3 → ℝ → ℂ → X) (h : ∀ k i j, IsScaledDerivBoundedFamily 0 (f k i j)) :
    IsScaledDerivBoundedFamily 0 (fun t z => ∑ k, ∑ i, ∑ j, f k i j t z) :=
  isScaledDerivBoundedFamily_sum _ (fun k t z => ∑ i, ∑ j, f k i j t z) fun k _ =>
    isScaledDerivBoundedFamily_sum _ (fun i t z => ∑ j, f k i j t z) fun i _ => isScaledDerivBoundedFamily_sum _ (fun j => f k i j) fun j _ => h k i j

theorem isScaledDerivBoundedFamily_sum_sum {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fact ScaledDerivBoundedCalculus]
    (f : Fin 3 → Fin 3 → ℝ → ℂ → X) (h : ∀ i j, IsScaledDerivBoundedFamily 0 (f i j)) :
    IsScaledDerivBoundedFamily 0 (fun t z => ∑ i, ∑ j, f i j t z) :=
  isScaledDerivBoundedFamily_sum _ (fun i t z => ∑ j, f i j t z) fun i _ => isScaledDerivBoundedFamily_sum _ (fun j => f i j) fun j _ => h i j

variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] [Fact FrameChangeActionProperties]

theorem isScaledDerivBoundedFamily_weightedQuadraticBilinear (D : CouplingPath) (hD : D.IsAdmissible) : IsScaledDerivBoundedFamily 0 (weightedQuadraticBilinear D) := by
  obtain ⟨-, -, -, -, -, -, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hr, -⟩ := hMD D hD
  refine isScaledDerivBoundedFamily_sum_sum_sum (fun k i j s z => if ExceptionalIndexTriple k i j then 0 else (dualWeightComponent D k s z * weightComponent D i s z * weightComponent D j s z) • blockQuadraticBilinear D k i j)
    fun k i j => ?_
  by_cases hb : ExceptionalIndexTriple k i j
  · simp only [hb, ite_true]; exact isScaledDerivBoundedFamily_zero
  · simp only [hb, ite_false]
    exact isScaledDerivBoundedFamily_smul_const (isScaledDerivBoundedFamily_weightComponent_product D hD k i j fun s => one_tenth_le_exponent_sum_of_not_exceptionalIndexTriple D s (hr s).2.1 (hr s).2.2 k i j hb) _

theorem isScaledDerivBoundedFamily_weightedGaugeFixingBilinear (D : CouplingPath) (hD : D.IsAdmissible) : IsScaledDerivBoundedFamily 0 (weightedGaugeFixingBilinear D) := by
  obtain ⟨-, -, -, -, -, -, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hr, -⟩ := hMD D hD
  exact isScaledDerivBoundedFamily_sum_sum (fun i j s z => (dualWeightComponent D 0 s z * weightComponent D i s z * weightComponent D j s z) • blockGaugeFixingBilinear D i j) fun i j =>
    isScaledDerivBoundedFamily_smul_const (isScaledDerivBoundedFamily_weightComponent_product D hD 0 i j fun s => one_tenth_le_exponent_sum_zero D s (hr s).2.1 (hr s).2.2 i j) _

theorem normalizations_neg (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.fieldNormalization s (-z) = D.fieldNormalization s z ∧ D.equationNormalization s (-z) = D.equationNormalization s z ∧
    D.gaugeNormalization s (-z) = D.gaugeNormalization s z := by
  obtain ⟨-, -, -, -, -, -, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := hMD D hD
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hev s z
  refine ⟨?_, ?_, ?_⟩
  · simp only [ModelDeformationComplex.CouplingPath.fieldNormalization, h1, h2, h3]
  · simp only [ModelDeformationComplex.CouplingPath.equationNormalization, h4, h5, h6]
  · simp only [ModelDeformationComplex.CouplingPath.gaugeNormalization, h4]

theorem weightedQuadraticBilinear_fieldNegationSymmetry (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (u v : FieldSpace) :
    weightedQuadraticBilinear D s z (fieldNegationSymmetry u) (fieldNegationSymmetry v) = equationNegationSymmetry (weightedQuadraticBilinear D s (-z) u v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX, hY, -, hdg, -, -, -, -, -, hsc, -⟩ :=
    (Fact.out : FieldComponentProperties)
  obtain ⟨-, -, -, -, -, -, -, -, hn, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hω : ∀ w, D.fieldNormalization s z (fieldNegationSymmetry w) = fieldNegationSymmetry (D.fieldNormalization s (-z) w) := fun w => by
    rw [(normalizations_neg D hD s z).1]
    have e1 := congrArg (fun L => L w) (hsc D.sqrtTwiceCoupling).1
    have e2 := congrArg (fun L => L (fieldCouplingScale D.sqrtTwiceCoupling w)) (hdg (D.baseConnectionWeight s z) (D.fiberConnectionWeight s z) (D.spinorWeight s z)).1
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    simp only [ModelDeformationComplex.CouplingPath.fieldNormalization, ContinuousLinearMap.comp_apply, e1, e2]
  have hν : ∀ y, D.equationNormalization s z (equationNegationSymmetry y) = equationNegationSymmetry (D.equationNormalization s (-z) y) := fun y => by
    rw [(normalizations_neg D hD s z).2.1]
    have e1 := congrArg (fun L => L y) (hsc D.invSqrtTwiceCoupling).2.1
    have e2 := congrArg (fun L => L (equationCouplingScale D.invSqrtTwiceCoupling y)) (hdg (D.baseConnectionDualWeight s z) (D.fiberConnectionDualWeight s z) (D.spinorDualWeight s z)).2.1
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    simp only [ModelDeformationComplex.CouplingPath.equationNormalization, ContinuousLinearMap.comp_apply, e1, e2]
  rw [weightedQuadraticBilinear_apply, weightedQuadraticBilinear_apply, hω, hω, equationQuadraticPart_fieldNegationSymmetry hn hX hY, hν]

theorem weightedGaugeFixingBilinear_fieldNegationSymmetry (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (u v : FieldSpace) :
    weightedGaugeFixingBilinear D s z (fieldNegationSymmetry u) (fieldNegationSymmetry v) = gaugeNegationSymmetry (weightedGaugeFixingBilinear D s (-z) u v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX, -, -, hdg, -, -, -, -, -, hsc, -⟩ :=
    (Fact.out : FieldComponentProperties)
  obtain ⟨-, -, -, -, -, -, -, -, hn, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hω : ∀ w, D.fieldNormalization s z (fieldNegationSymmetry w) = fieldNegationSymmetry (D.fieldNormalization s (-z) w) := fun w => by
    rw [(normalizations_neg D hD s z).1]
    have e1 := congrArg (fun L => L w) (hsc D.sqrtTwiceCoupling).1
    have e2 := congrArg (fun L => L (fieldCouplingScale D.sqrtTwiceCoupling w)) (hdg (D.baseConnectionWeight s z) (D.fiberConnectionWeight s z) (D.spinorWeight s z)).1
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    simp only [ModelDeformationComplex.CouplingPath.fieldNormalization, ContinuousLinearMap.comp_apply, e1, e2]
  have hν : ∀ y, D.gaugeNormalization s z (gaugeNegationSymmetry y) = gaugeNegationSymmetry (D.gaugeNormalization s (-z) y) := fun y => by
    rw [(normalizations_neg D hD s z).2.2]
    have e1 := congrArg (fun L => L y) (hsc D.invSqrtTwiceCoupling).2.2.1
    simp only [ContinuousLinearMap.comp_apply] at e1
    simp only [ModelDeformationComplex.CouplingPath.gaugeNormalization, ContinuousLinearMap.smul_apply, e1, map_smul]
  rw [weightedGaugeFixingBilinear_apply, weightedGaugeFixingBilinear_apply, hω, hω, gaugeFixingQuadratic_fieldNegationSymmetry D hn hX, hν]

end MonopoleEquations.WeightedQuadraticForm
