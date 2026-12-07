import MonopoleEquations.WeightedAnalysis.WeightedQuadraticFormBlocks
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations.WeightedQuadraticForm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem isScaledDerivBoundedFamily_zero [Fact ScaledDerivBoundedCalculus] : IsScaledDerivBoundedFamily 0 (fun (_ : ℝ) (_ : ℂ) => (0 : X)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) X X X).2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ => 0) contDiff_const
theorem isScaledDerivBoundedFamily_add [Fact ScaledDerivBoundedCalculus] {f g : ℝ → ℂ → X} (hf : IsScaledDerivBoundedFamily 0 f) (hg : IsScaledDerivBoundedFamily 0 g) :
    IsScaledDerivBoundedFamily 0 (fun t z => f t z + g t z) :=
  (((Fact.out : ScaledDerivBoundedCalculus) X X X).2.2.2.2.2.2.2.2.2.2.2.1 0 f hf).2.2.2.2.1 g hg
theorem isScaledDerivBoundedFamily_sum [Fact ScaledDerivBoundedCalculus] {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ → X)
    (h : ∀ n ∈ s, IsScaledDerivBoundedFamily 0 (f n)) : IsScaledDerivBoundedFamily 0 (fun t z => ∑ n ∈ s, f n t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isScaledDerivBoundedFamily_zero (X := X))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isScaledDerivBoundedFamily_add (h a (Finset.mem_insert_self a s)) (ih fun n hn => h n (Finset.mem_insert_of_mem hn))
theorem isScaledDerivBoundedFamily_smul_const [Fact ScaledDerivBoundedCalculus] {c : ℝ → ℂ → ℝ} (hc : IsScaledDerivBoundedFamily 0 c) (B : X) :
    IsScaledDerivBoundedFamily 0 (fun t z => c t z • B) := by
  have h13 := ((Fact.out : ScaledDerivBoundedCalculus) X X X).2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ => B) contDiff_const
  have h := (((Fact.out : ScaledDerivBoundedCalculus) ℝ X X).2.2.2.2.2.2.2.2.2.2.2.1 0 c hc).2.2.2.2.2.2
    (ContinuousLinearMap.lsmul ℝ ℝ) 0 (fun _ _ => B) h13
  rw [add_zero] at h
  exact h
end

def weightedQuadraticBilinear (D : CouplingPath) (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace :=
  ∑ k, ∑ i, ∑ j, if ExceptionalIndexTriple k i j then 0 else (dualWeightComponent D k s z * weightComponent D i s z * weightComponent D j s z) • blockQuadraticBilinear D k i j
def weightedGaugeFixingBilinear (D : CouplingPath) (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra :=
  ∑ i, ∑ j, (dualWeightComponent D 0 s z * weightComponent D i s z * weightComponent D j s z) • blockGaugeFixingBilinear D i j

theorem equationNormalization_equationQuadraticPart_eq_sum [Fact FieldComponentProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) (u v : FieldSpace) :
    D.equationNormalization s z (bifundamentalDoubletFirstRep.equationQuadraticPart D.couplings (D.fieldNormalization s z u) (D.fieldNormalization s z v)) =
      ∑ k, ∑ i, ∑ j, (dualWeightComponent D k s z * weightComponent D i s z * weightComponent D j s z) • blockQuadraticBilinear D k i j u v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLX, hLY, -⟩ := (Fact.out : FieldComponentProperties)
  rw [fieldNormalization_eq_sum hLX, equationNormalization_eq_sum hLY, ← contDiff_quadraticBilinear_and_apply.2]
  simp only [blockQuadraticBilinear, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply, mul_assoc]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring
theorem weightedQuadraticBilinear_apply [Fact FieldComponentProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) (u v : FieldSpace) :
    weightedQuadraticBilinear D s z u v = D.equationNormalization s z (bifundamentalDoubletFirstRep.equationQuadraticPart D.couplings (D.fieldNormalization s z u) (D.fieldNormalization s z v)) := by
  rw [equationNormalization_equationQuadraticPart_eq_sum]
  simp only [weightedQuadraticBilinear, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hb : ExceptionalIndexTriple k i j
  · simp [hb, blockQuadraticBilinear_eq_zero_of_exceptionalIndexTriple D k i j hb]
  · simp [hb]
theorem weightedGaugeFixingBilinear_apply [Fact FieldComponentProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) (u v : FieldSpace) :
    weightedGaugeFixingBilinear D s z u v = D.gaugeNormalization s z (D.gaugeFixingQuadratic (D.fieldNormalization s z u) (D.fieldNormalization s z v)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLX, -, -⟩ := (Fact.out : FieldComponentProperties)
  rw [fieldNormalization_eq_sum hLX, ← gaugeFixingBilinear_apply]
  simp only [weightedGaugeFixingBilinear, blockGaugeFixingBilinear, ModelDeformationComplex.CouplingPath.gaugeNormalization, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; simp only [dualWeightComponent, Matrix.cons_val_zero]; ring
end MonopoleEquations.WeightedQuadraticForm
