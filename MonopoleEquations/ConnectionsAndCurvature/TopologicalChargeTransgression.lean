import MonopoleEquations.ConnectionsAndCurvature.ParallelContractionTensors
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransgressionLocalFormula
open InfinitesimalGaugeAlgebra

variable {r s : ℕ}

def transgressionTensor (e : Frame) (A a : GaugePotential r s) (y : RealFourSpace) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  (2:ℝ) • fieldStrength e A y + antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a y) + (2/3:ℝ) • bracketTensor (a y) (a y)

theorem transgressionVectorField_eq_alternatingContraction (f : GaugeFactor r s) (e : Frame) (A a : GaugePotential r s) :
    transgressionVectorField f e A a = fun y => alternatingContractionToVector (factorInnerTripleTensor f (a y) (transgressionTensor e A a y)) := by
  funext y
  refine PiLp.ext fun i => ?_
  simp only [transgressionVectorField, alternatingContraction_apply, factorInnerTripleTensor_apply, transgressionTensor, PiLp.add_apply, PiLp.smul_apply, bracketTensor_apply,
    factorInner_add_right, factorInner_smul_right, smul_eq_mul, PiLp.toLp_apply]

end TransgressionLocalFormula
open TransgressionLocalFormula

theorem topologicalChargeDensityTransgression [Fact TopologicalChargeDensityFormulas] [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact FieldStrengthIdentities]
    [Fact BilinearProductRule] [Fact ParallelMapProperties] [Fact GaugeConnectionIdentities] : TopologicalChargeDensityTransgression := by
  intro r s f e U A a he hA ha
  have hG := (Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA
  have hΓ : ContDiffOn ℝ ∞ (adjointConnection A) U := hG.1.contDiffOn
  have hΓT : ContDiffOn ℝ ∞ ((adjointConnection A).cotangentTensor e) U := contDiffOn_cotangentTensor he hΓ
  have hcov : ContDiffOn ℝ ∞ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a) U := contDiffOn_covariantDeriv he hΓT ha
  have hF : ContDiffOn ℝ ∞ (fieldStrength e A) U := hG.2.1
  have h1 : ContDiffOn ℝ ∞ (fun y => (2:ℝ) • fieldStrength e A y) U := hF.const_smul _
  have h2 : ContDiffOn ℝ ∞ (fun y => antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a y)) U :=
    (ContinuousLinearMap.contDiff (antisymmetrize (InfinitesimalGaugeAlgebra r s))).comp_contDiffOn hcov
  have h3 : ContDiffOn ℝ ∞ (fun y => (2/3:ℝ) • bracketTensor (a y) (a y)) U :=
    ((bracketTensor.contDiff.comp_contDiffOn ha).clm_apply ha).const_smul _
  have hH : ContDiffOn ℝ ∞ (transgressionTensor e A a) U := (h1.add h2).add h3
  have hT : ContDiffOn ℝ ∞ (fun y => factorInnerTripleTensor f (a y) (transgressionTensor e A a y)) U :=
    ((factorInnerTripleTensor f).contDiff.comp_contDiffOn ha).clm_apply hH
  refine ⟨?_, fun x hx => ?_⟩
  · rw [transgressionVectorField_eq_alternatingContraction]
    exact alternatingContractionToVector.contDiff.comp_contDiffOn hT
  have hdA : DifferentiableAt ℝ A x := he.differentiableAt hA hx
  have hda : DifferentiableAt ℝ a x := he.differentiableAt ha hx
  have hdH : DifferentiableAt ℝ (transgressionTensor e A a) x := he.differentiableAt hH hx
  have hdT : DifferentiableAt ℝ (fun y => factorInnerTripleTensor f (a y) (transgressionTensor e A a y)) x := he.differentiableAt hT hx
  have hd1 := he.differentiableAt h1 hx
  have hd2 := he.differentiableAt h2 hx
  have hd3 := he.differentiableAt h3 hx
  have hdcov := he.differentiableAt hcov hx
  have hG' := (Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he (hA.add ha)
  have hCW : TopologicalChargeDensityFormulas := @Fact.out TopologicalChargeDensityFormulas _
  have cw := hCW f (fieldStrength e A x) (hG.2.2.2.1 x)
  have cw' := hCW f (fieldStrength e (fun y => A y + a y) x) (hG'.2.2.2.1 x)
  have hadd : ∀ i j, fieldStrength e (fun y => A y + a y) x i j = fieldStrength e A x i j +
      (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x i j - covariantDeriv e ((adjointConnection A).cotangentTensor e) a x j i) + InfinitesimalGaugeAlgebra.bracket (a x i) (a x j) :=
    fun i j => by
      have h := (Fact.out : FieldStrengthIdentities).fieldStrength_add (e := e) hdA hda i j
      rw [antisymmetrize_apply] at h; exact h
  rw [cw.2.1, cw'.2.1]
  simp only [hadd]
  rw [transgressionVectorField_eq_alternatingContraction]
  have step1 : ∀ i, covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) (fun y => alternatingContractionToVector (factorInnerTripleTensor f (a y) (transgressionTensor e A a y))) x i =
      alternatingContractionToVector (covariantDerivAlong e ((((0 : Connection ℝ).cotangentTensor e).cotangentTensor e).cotangentTensor e) i (fun y => factorInnerTripleTensor f (a y) (transgressionTensor e A a y)) x) :=
    fun i => (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq he.isOpen (isParallel_alternatingContraction e U) x hx hdT i
  have step2 : ∀ i, covariantDerivAlong e ((((0 : Connection ℝ).cotangentTensor e).cotangentTensor e).cotangentTensor e) i (fun y => factorInnerTripleTensor f (a y) (transgressionTensor e A a y)) x =
      factorInnerTripleTensor f (covariantDerivAlong e ((adjointConnection A).cotangentTensor e) i a x) (transgressionTensor e A a x) +
        factorInnerTripleTensor f (a x) (covariantDerivAlong e (((adjointConnection A).cotangentTensor e).cotangentTensor e) i (transgressionTensor e A a) x) :=
    fun i => (Fact.out : BilinearProductRule).covariantDerivAlong_bilinear (isParallelBilinear_factorInnerTripleTensor f U A e) x hx hda hdH i
  have step3 : ∀ i, covariantDerivAlong e (((adjointConnection A).cotangentTensor e).cotangentTensor e) i (transgressionTensor e A a) x =
      (2:ℝ) • covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x i + antisymmetrize _ (iteratedCovariantDerivTwo e ((adjointConnection A).cotangentTensor e) a x i) +
        (2/3:ℝ) • (bracketTensor (covariantDerivAlong e ((adjointConnection A).cotangentTensor e) i a x) (a x) +
          bracketTensor (a x) (covariantDerivAlong e ((adjointConnection A).cotangentTensor e) i a x)) := by
    intro i
    have hal := (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq he.isOpen ((Fact.out : ParallelMapProperties).isParallel_trace_transpose_antisymmetrize e U
      (adjointConnection A)).2.2 x hx hdcov i
    have hbr := (Fact.out : BilinearProductRule).covariantDerivAlong_bilinear (e := e) (isParallelBilinear_bracketTensor U A e) x hx hda hda i
    beta_reduce at hal hbr
    unfold transgressionTensor
    have hd12 : DifferentiableAt ℝ (fun y => (2:ℝ) • fieldStrength e A y +
        antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a y)) x := hd1.add hd2
    have e1 := covariantDerivAlong_add (e := e) (Γ := ((adjointConnection A).cotangentTensor e).cotangentTensor e) hd12 hd3 i
    have e2 := covariantDerivAlong_add (e := e) (Γ := ((adjointConnection A).cotangentTensor e).cotangentTensor e) hd1 hd2 i
    have e3 := covariantDerivAlong_const_smul (e := e) (Γ := ((adjointConnection A).cotangentTensor e).cotangentTensor e) (x := x) (u := fieldStrength e A)
      (2:ℝ) i
    have e4 := covariantDerivAlong_const_smul (e := e) (Γ := ((adjointConnection A).cotangentTensor e).cotangentTensor e) (x := x)
      (u := fun y => bracketTensor (a y) (a y)) (2/3:ℝ) i
    beta_reduce at e1 e2 e3 e4
    rw [e1, e2, e3, e4, hal, hbr]
    rfl
  have hDF : ∀ i j k, covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x i j k +
      covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x j k i +
      covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x k i j = 0 :=
    fun i j k => (Fact.out : FieldStrengthIdentities).covariantDeriv_fieldStrength_cyclic he hA x hx i j k
  have hDD : ∀ i j l, iteratedCovariantDerivTwo e ((adjointConnection A).cotangentTensor e) a x i j l - iteratedCovariantDerivTwo e ((adjointConnection A).cotangentTensor e) a x j i l =
      InfinitesimalGaugeAlgebra.bracket (fieldStrength e A x i j) (a x l) - ∑ m, e.curvatureTensor x i j l m • a x m := by
    intro i j l
    have e1 := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature he hΓT ha x hx i j
    have e2 := (Fact.out : CurvatureOfInducedConnections).curvature_cotangentTensor_apply he hΓ x hx i j (a x) l
    have e3 := hG.2.2.1 x hx i j
    rw [← PiLp.sub_apply, e1, e2, e3]
  have hR : ∀ i j k l, e.curvatureTensor x i j k l + e.curvatureTensor x j k i l + e.curvatureTensor x k i j l = 0 :=
    fun i j k l => (Fact.out : CurvatureTensorSymmetries).curvatureTensor_cyclic_sum_eq_zero he x hx i j k l
  have key := half_sub_alternatingContraction_curvature_eq f (fun j => a x j) (fun i j => covariantDeriv e ((adjointConnection A).cotangentTensor e) a x i j)
    (fun i j => fieldStrength e A x i j) (fun i j k => covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x i j k)
    (fun i j k => iteratedCovariantDerivTwo e ((adjointConnection A).cotangentTensor e) a x i j k) (fun i j k l => e.curvatureTensor x i j k l) hDF hDD hR
  simp only [alternatingContraction] at key
  rw [← sub_div, key]
  unfold divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step1 i, step2 i, step3 i]
  simp only [alternatingContraction_apply, map_add, PiLp.add_apply, factorInnerTripleTensor_apply, transgressionTensor, PiLp.smul_apply, antisymmetrize_apply,
    bracketTensor_apply, covariantDeriv_apply]
  simp only [factorInner_add_right, mul_add, Finset.sum_add_distrib]

instance instFactTopologicalChargeDensityTransgression
    [Fact TopologicalChargeDensityFormulas] [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact FieldStrengthIdentities]
    [Fact BilinearProductRule] [Fact ParallelMapProperties] [Fact GaugeConnectionIdentities] : Fact TopologicalChargeDensityTransgression := ⟨topologicalChargeDensityTransgression⟩

end MonopoleEquations
