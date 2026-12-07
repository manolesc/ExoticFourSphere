import MonopoleEquations.WeightedAnalysis.CompletedGaugeAlgebraMultiplication
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace CompletedGaugeAlgebraEvaluation

section
variable {D : CouplingPath} (𝒮 : D.GaugeSliceSystem) {s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)} (m : ℕ) [Fact ContinuousExtensionProperties]
  (hσ : 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s)
include hσ

theorem bilinearExtension_mul_toCompletedLevel (hB : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul) (g h : D.FibreAlgebraSectionSpace) :
    𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m g) (𝒮.algebraScale.toCompletedLevel m h) = 𝒮.algebraScale.toCompletedLevel m (𝒮.mul g h) :=
  (((Fact.out : ContinuousExtensionProperties) D.FibreAlgebraSectionSpace 𝒮.algebraScale D.FibreAlgebraSectionSpace 𝒮.algebraScale m m).2.2.2.2.2.2.2.2.2.2.2 D.FibreAlgebraSectionSpace 𝒮.algebraScale m).2.1 𝒮.mul hB g h

set_option maxHeartbeats 1600000 in
theorem continuousScalarPart_mul (hB : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul) (hM : D.IsConcreteRealization 𝒮) (x y : 𝒮.algebraScale.CompletedLevel m) :
    limitScalarComponent 𝒮 m (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = limitScalarComponent 𝒮 m x * limitScalarComponent 𝒮 m y := by
  have hT := (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul).continuous
  have hc := (limitScalarComponent 𝒮 m).continuous
  refine (denseRange_toCompletedLevel 𝒮 m).induction_on₂
    (p := fun x y => limitScalarComponent 𝒮 m (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = limitScalarComponent 𝒮 m x * limitScalarComponent 𝒮 m y)
    (isClosed_eq (hc.comp ((hT.comp continuous_fst).clm_apply continuous_snd))
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))) (fun g h => ?_) x y
  show limitScalarComponent 𝒮 m (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m g) (𝒮.algebraScale.toCompletedLevel m h)) =
    limitScalarComponent 𝒮 m (𝒮.algebraScale.toCompletedLevel m g) * limitScalarComponent 𝒮 m (𝒮.algebraScale.toCompletedLevel m h)
  have a1 := congrArg (limitScalarComponent 𝒮 m) (bilinearExtension_mul_toCompletedLevel 𝒮 m hσ hB g h)
  have a2 := limitScalarComponent_toCompletedLevel 𝒮 m hσ (𝒮.mul g h)
  have a3 := limitScalarComponent_toCompletedLevel 𝒮 m hσ g
  have a4 := limitScalarComponent_toCompletedLevel 𝒮 m hσ h
  have a5 := (hM.mul_eq g h).1
  calc _ = limitScalarComponent 𝒮 m (𝒮.algebraScale.toCompletedLevel m (𝒮.mul g h)) := a1
    _ = scalarPart (𝒮.mul g h) := a2
    _ = scalarPart g * scalarPart h := a5
    _ = _ := by rw [a3, a4]

set_option maxHeartbeats 1600000 in
theorem evaluation_mul [Fact StandardScaleEvaluation] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (hs : IsStandardScale s) (hm : 4 ≤ m)
    (hB : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul) (hM : D.IsConcreteRealization 𝒮) (z : ℂ) (hz : z ∈ originComplement)
    (x y : 𝒮.algebraScale.CompletedLevel m) :
    evalCompletedAt 𝒮 s m z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = (evalCompletedAt 𝒮 s m z x).mul (evalCompletedAt 𝒮 s m z y) := by
  have hT := (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul).continuous
  have hE := (evalCompletedAt 𝒮 s m z).continuous
  have key : evalCompletedAt 𝒮 s m z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = mulBilinear (evalCompletedAt 𝒮 s m z x) (evalCompletedAt 𝒮 s m z y) := by
    refine (denseRange_toCompletedLevel 𝒮 m).induction_on₂
      (p := fun x y => evalCompletedAt 𝒮 s m z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = mulBilinear (evalCompletedAt 𝒮 s m z x) (evalCompletedAt 𝒮 s m z y))
      (isClosed_eq (hE.comp ((hT.comp continuous_fst).clm_apply continuous_snd))
        ((mulBilinear.continuous.comp (hE.comp continuous_fst)).clm_apply (hE.comp continuous_snd))) (fun g h => ?_) x y
    have a3 := evalAt_toCompletedLevel 𝒮 m hσ hs hm z hz g
    have a4 := evalAt_toCompletedLevel 𝒮 m hσ hs hm z hz h
    have a1 : evalCompletedAt 𝒮 s m z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m g) (𝒮.algebraScale.toCompletedLevel m h)) =
        evalCompletedAt 𝒮 s m z (𝒮.algebraScale.toCompletedLevel m (𝒮.mul g h)) := congrArg _ (bilinearExtension_mul_toCompletedLevel 𝒮 m hσ hB g h)
    have a2 : mulBilinear (fibreAlgebraFunction g z) (fibreAlgebraFunction h z) = mulBilinear (evalCompletedAt 𝒮 s m z (𝒮.algebraScale.toCompletedLevel m g)) (evalCompletedAt 𝒮 s m z (𝒮.algebraScale.toCompletedLevel m h)) :=
      congrArg₂ (fun a b => mulBilinear a b) a3.symm a4.symm
    exact a1.trans ((evalAt_toCompletedLevel 𝒮 m hσ hs hm z hz _).trans (((hM.mul_eq g h).2.2 z hz).trans ((mulCLM_apply _ _).symm.trans a2)))
  exact key.trans (mulCLM_apply _ _)

set_option maxHeartbeats 1600000 in
theorem evaluation_ofInfinitesimal_toInfinitesimal [Fact StandardScaleEvaluation] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact RealizationAlgebraicIdentities] (hD : D.IsAdmissible) (hM : D.IsConcreteRealization 𝒮)
    (hs : IsStandardScale s) (hm : 4 ≤ m) (hj : 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge) (hjl : 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge)
    (x : 𝒮.algebraScale.CompletedLevel m) (z : ℂ) (hz : z ∈ originComplement) :
    evalCompletedAt 𝒮 s m z (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge x)) =
      bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (evalCompletedAt 𝒮 s m z x).gaugePart) := by
  have e1 : ∀ ξ : D.GaugeAlgebraSectionSpace, 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.infinitesimalScale.toCompletedLevel m ξ) = 𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ) :=
    ((Fact.out : ContinuousExtensionProperties) D.GaugeAlgebraSectionSpace 𝒮.infinitesimalScale D.FibreAlgebraSectionSpace 𝒮.algebraScale m m).2.2.2.2.2.2.2.1 𝒮.ofInfinitesimalGauge hj
  have e2 : ∀ g : D.FibreAlgebraSectionSpace, 𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge (𝒮.algebraScale.toCompletedLevel m g) = 𝒮.infinitesimalScale.toCompletedLevel m (𝒮.toInfinitesimalGauge g) :=
    ((Fact.out : ContinuousExtensionProperties) D.FibreAlgebraSectionSpace 𝒮.algebraScale D.GaugeAlgebraSectionSpace 𝒮.infinitesimalScale m m).2.2.2.2.2.2.2.1 𝒮.toInfinitesimalGauge hjl
  have hA := ((Fact.out : RealizationAlgebraicIdentities) D hD 𝒮 hM).2.1 z hz
  have hjA := hA.2.2.1
  have hjlA := hA.2.2.2
  have hE := (evalCompletedAt 𝒮 s m z).continuous
  have key : evalCompletedAt 𝒮 s m z (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge x)) =
      infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugePartCLM (evalCompletedAt 𝒮 s m z x))) := by
    refine (denseRange_toCompletedLevel 𝒮 m).induction_on
      (p := fun x => evalCompletedAt 𝒮 s m z (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge x)) =
        infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugePartCLM (evalCompletedAt 𝒮 s m z x)))) x
      (isClosed_eq (hE.comp ((𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge).continuous.comp (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge).continuous))
        (infinitesimalToFibreAlgebraCLM.continuous.comp (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.comp (gaugePartCLM.continuous.comp hE)))) (fun g => ?_)
    have a3 := evalAt_toCompletedLevel 𝒮 m hσ hs hm z hz g
    have b1 : evalCompletedAt 𝒮 s m z (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge (𝒮.algebraScale.toCompletedLevel m g))) =
        evalCompletedAt 𝒮 s m z (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge (𝒮.toInfinitesimalGauge g))) :=
      (congrArg (evalCompletedAt 𝒮 s m z) (congrArg (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge) (e2 g))).trans (congrArg (evalCompletedAt 𝒮 s m z) (e1 _))
    have b2 : bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugeTransformation g z)) = infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugePartCLM (fibreAlgebraFunction g z))) :=
      (infinitesimalToFibreAlgebraCLM_apply _).symm.trans (congrArg (fun w => infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w)) (gaugePartCLM_apply (fibreAlgebraFunction g z)).symm)
    have b3 : infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugePartCLM (fibreAlgebraFunction g z))) = infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugePartCLM (evalCompletedAt 𝒮 s m z (𝒮.algebraScale.toCompletedLevel m g)))) :=
      congrArg (fun w => infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugePartCLM w))) a3.symm
    exact b1.trans ((evalAt_toCompletedLevel 𝒮 m hσ hs hm z hz _).trans ((hjA _).trans ((congrArg _ (hjlA g)).trans (b2.trans b3))))
  exact key.trans ((infinitesimalToFibreAlgebraCLM_apply _).trans (congrArg (fun w => bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w)) (gaugePartCLM_apply _)))
end

end CompletedGaugeAlgebraEvaluation

open CompletedGaugeAlgebraEvaluation in
set_option maxHeartbeats 1600000 in
theorem exists_evaluation_of_isConcreteRealization [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] [Fact RealizationAlgebraicIdentities] [Fact AlgebraOperationsBounded]
    [Fact StandardScaleEvaluation] [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮)
    (m : ℕ) (hm : 7 ≤ m) (s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)) (hs : IsStandardScale s)
    (hσ : 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s) :
    ∃ (E : ℂ → 𝒮.algebraScale.CompletedLevel m →L[ℝ] ModelFibreAlgebra) (c : 𝒮.algebraScale.CompletedLevel m →L[ℝ] ℝ) (C : ℝ),
  (∀ g, c (𝒮.algebraScale.toCompletedLevel m g) = scalarPart g ∧ ∀ z ∈ originComplement, E z (𝒮.algebraScale.toCompletedLevel m g) = fibreAlgebraFunction g z) ∧ (∀ z ∈ originComplement, ‖E z‖ ≤ C) ∧
  (∀ x, (∀ z ∈ originComplement, E z x = 0) → x = 0) ∧
  (∀ x y, c (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = c x * c y ∧
    ∀ z ∈ originComplement, E z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = (E z x).mul (E z y)) ∧
  ∀ x, ∀ z ∈ originComplement, E z (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge x)) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (E z x).gaugePart) := by
  have hm4 : 4 ≤ m := by omega
  have hBA := (Fact.out : AlgebraOperationsBounded) D hD 𝒮 hM
  have hB := (hBA.2.2.1 m m hm le_rfl).1
  have hbd := exists_norm_evalAt_le 𝒮 m hσ hD hs hm4
  exact ⟨evalCompletedAt 𝒮 s m, limitScalarComponent 𝒮 m, Classical.choose hbd,
    fun g => ⟨limitScalarComponent_toCompletedLevel 𝒮 m hσ g, fun z hz => evalAt_toCompletedLevel 𝒮 m hσ hs hm4 z hz g⟩, Classical.choose_spec hbd,
    fun x hx => eq_zero_of_forall_evalAt_eq_zero 𝒮 m hσ hD hs hm4 x hx,
    fun x y => ⟨continuousScalarPart_mul 𝒮 m hσ hB hM x y, fun z hz => evaluation_mul 𝒮 m hσ hs hm4 hB hM z hz x y⟩,
    fun x z hz => evaluation_ofInfinitesimal_toInfinitesimal 𝒮 m hσ hD hM hs hm4 (hBA.2.2.2.2.2.1 m) (hBA.2.2.2.2.2.2 m) x z hz⟩

theorem fibreAlgebraEvaluation_holds [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] [Fact RealizationAlgebraicIdentities] [Fact AlgebraOperationsBounded]
    [Fact StandardScaleEvaluation] [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ExistsCompletedEvaluation := fun D hD 𝒮 hM m hm =>
  exists_evaluation_of_isConcreteRealization D hD 𝒮 hM m hm (Classical.choose hM.exists_algebraScale_eq_prod) (Classical.choose_spec hM.exists_algebraScale_eq_prod).1
    (Classical.choose_spec hM.exists_algebraScale_eq_prod).2

instance instFactExistsCompletedEvaluation
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] [Fact RealizationAlgebraicIdentities] [Fact AlgebraOperationsBounded]
    [Fact StandardScaleEvaluation] [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact ExistsCompletedEvaluation := ⟨fibreAlgebraEvaluation_holds⟩

end MonopoleEquations
