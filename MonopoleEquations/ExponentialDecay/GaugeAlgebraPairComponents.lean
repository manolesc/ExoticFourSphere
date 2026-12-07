import MonopoleEquations.ExponentialDecay.SelfAndTwistedDerivativeExpBound
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

abbrev GaugeAlgebraPair : Type := OrthogonalSum GaugeAlgebra GaugeAlgebra
def mkPair (x y : GaugeAlgebra) : GaugeAlgebraPair := WithLp.toLp 2 (x, y)
def pairFst : GaugeAlgebraPair →L[ℝ] GaugeAlgebra := orthogonalSumFst GaugeAlgebra GaugeAlgebra
def pairSnd : GaugeAlgebraPair →L[ℝ] GaugeAlgebra := orthogonalSumSnd GaugeAlgebra GaugeAlgebra

@[simp] lemma pairFst_mkPair (x y : GaugeAlgebra) : pairFst (mkPair x y) = x := rfl
@[simp] lemma pairSnd_mkPair (x y : GaugeAlgebra) : pairSnd (mkPair x y) = y := rfl

lemma gaugeAlgebraPair_ext {v w : GaugeAlgebraPair} (h1 : pairFst v = pairFst w) (h2 : pairSnd v = pairSnd w) : v = w :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

lemma inner_eq_pairFst_add_pairSnd (v w : GaugeAlgebraPair) : ⟪v, w⟫ = ⟪pairFst v, pairFst w⟫ + ⟪pairSnd v, pairSnd w⟫ := rfl

lemma norm_sq_eq_pairFst_add_pairSnd (v : GaugeAlgebraPair) : ‖v‖ ^ 2 = ‖pairFst v‖ ^ 2 + ‖pairSnd v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v

def diagonalMap (L : GaugeAlgebra →L[ℝ] GaugeAlgebra) : GaugeAlgebraPair →L[ℝ] GaugeAlgebraPair := orthogonalSumProd (L ∘L pairFst) (L ∘L pairSnd)
def complexStructure : GaugeAlgebraPair →L[ℝ] GaugeAlgebraPair := orthogonalSumProd (-pairSnd) pairFst

@[simp] lemma pairFst_diagonalMap (L : GaugeAlgebra →L[ℝ] GaugeAlgebra) (v : GaugeAlgebraPair) : pairFst (diagonalMap L v) = L (pairFst v) := rfl
@[simp] lemma pairSnd_diagonalMap (L : GaugeAlgebra →L[ℝ] GaugeAlgebra) (v : GaugeAlgebraPair) : pairSnd (diagonalMap L v) = L (pairSnd v) := rfl
@[simp] lemma pairFst_complexStructure (v : GaugeAlgebraPair) : pairFst (complexStructure v) = -pairSnd v := rfl
@[simp] lemma pairSnd_complexStructure (v : GaugeAlgebraPair) : pairSnd (complexStructure v) = pairFst v := rfl

lemma isCompatibleTwist_torusVector (y : Fin 4 → ℝ) (hnG : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    IsCompatibleTwist complexStructure (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (diagonalMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge)) := by
  refine ⟨⟨fun v => gaugeAlgebraPair_ext (by simp) (by simp), fun v w => ?_⟩, fun v w => ?_, fun v w => ?_, fun v => ?_⟩
  · rw [inner_eq_pairFst_add_pairSnd, inner_eq_pairFst_add_pairSnd]; simp [inner_neg_left, inner_neg_right]
  · rw [inner_eq_pairFst_add_pairSnd, inner_eq_pairFst_add_pairSnd]; simp only [pairFst_diagonalMap, pairSnd_diagonalMap, InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket]; ring
  · rw [inner_eq_pairFst_add_pairSnd, inner_eq_pairFst_add_pairSnd]; simp only [pairFst_diagonalMap, pairSnd_diagonalMap, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hnG]
  · exact gaugeAlgebraPair_ext (by simp) (by simp)

lemma diagonalMap_adjointAction_comm_complexStructure (v : GaugeAlgebraPair) : diagonalMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) (complexStructure v) = complexStructure (diagonalMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) v) := gaugeAlgebraPair_ext (by simp) (by simp)

lemma diagonalMap_adjointAction_comm_bracket_torusVector (y : Fin 4 → ℝ) (hnG : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2)) (hy : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (torusVector y) = torusVector y) (v : GaugeAlgebraPair) :
    diagonalMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y)) v) = diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (diagonalMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) v) :=
  gaugeAlgebraPair_ext (by simp [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hnG, hy]) (by simp [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hnG, hy])

def connectionFirstThirdComponents : FieldSpace →L[ℝ] GaugeAlgebraPair := orthogonalSumProd (piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)
def connectionComponentOne : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def connectionComponentThree : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def connectionComponentTwo : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra 2 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def matterComponent : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace
def connectionPairOf (u : ℂ → FieldSpace) (w : ℂ) : GaugeAlgebraPair := connectionFirstThirdComponents (u w)

@[simp] lemma pairFst_connectionPairOf (u : ℂ → FieldSpace) (w : ℂ) : pairFst (connectionPairOf u w) = firstFiberPotential u w := rfl
@[simp] lemma pairSnd_connectionPairOf (u : ℂ → FieldSpace) (w : ℂ) : pairSnd (connectionPairOf u w) = secondFiberPotential u w := rfl
@[simp] lemma pairFst_connectionFirstThirdComponents (v : FieldSpace) : pairFst (connectionFirstThirdComponents v) = connectionComponentOne v := rfl
@[simp] lemma pairSnd_connectionFirstThirdComponents (v : FieldSpace) : pairSnd (connectionFirstThirdComponents v) = connectionComponentThree v := rfl
lemma firstFiberPotential_eq_connectionComponentOne (u : ℂ → FieldSpace) : firstFiberPotential u = fun w => connectionComponentOne (u w) := rfl
lemma secondFiberPotential_eq (u : ℂ → FieldSpace) : secondFiberPotential u = fun w => connectionComponentThree (u w) := rfl
lemma spinorField_eq (u : ℂ → FieldSpace) : spinorField u = fun w => matterComponent (u w) := rfl
lemma fiberPotentials_eq (u : ℂ → FieldSpace) (w : ℂ) : fiberPotentials u w = (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra) (connectionPairOf u w) := rfl
lemma connectionPairOf_eq (u : ℂ → FieldSpace) (w : ℂ) : connectionPairOf u w = (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra).symm (fiberPotentials u w) := rfl

lemma fderiv_connectionPairOf {u : ℂ → FieldSpace} {w : ℂ} (hu : DifferentiableAt ℝ u w) (v : ℂ) :
    fderiv ℝ (connectionPairOf u) w v = connectionFirstThirdComponents (fderiv ℝ u w v) := fderiv_continuousLinearMap_comp_apply connectionFirstThirdComponents hu v
lemma fderiv_firstFiberPotential {u : ℂ → FieldSpace} {w : ℂ} (hu : DifferentiableAt ℝ u w) (v : ℂ) :
    fderiv ℝ (firstFiberPotential u) w v = connectionComponentOne (fderiv ℝ u w v) := fderiv_continuousLinearMap_comp_apply connectionComponentOne hu v
lemma fderiv_secondFiberPotential {u : ℂ → FieldSpace} {w : ℂ} (hu : DifferentiableAt ℝ u w) (v : ℂ) :
    fderiv ℝ (secondFiberPotential u) w v = connectionComponentThree (fderiv ℝ u w v) := fderiv_continuousLinearMap_comp_apply connectionComponentThree hu v

lemma pairFst_twistedDerivAlongImag_connectionPairOf {u : ℂ → FieldSpace} {w : ℂ} (hu : DifferentiableAt ℝ u w) (y : Fin 4 → ℝ) :
    pairFst (twistedDerivAlongImag (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u) w) = twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (firstFiberPotential u) w := by
  simp only [twistedDerivAlongImag, derivAlongImag, map_sub, fderiv_connectionPairOf hu, fderiv_firstFiberPotential hu, pairFst_connectionFirstThirdComponents, pairFst_diagonalMap, pairFst_connectionPairOf]
lemma pairSnd_twistedDerivAlongImag_connectionPairOf {u : ℂ → FieldSpace} {w : ℂ} (hu : DifferentiableAt ℝ u w) (y : Fin 4 → ℝ) :
    pairSnd (twistedDerivAlongImag (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u) w) = twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (secondFiberPotential u) w := by
  simp only [twistedDerivAlongImag, derivAlongImag, map_sub, fderiv_connectionPairOf hu, fderiv_secondFiberPotential hu, pairSnd_connectionFirstThirdComponents, pairSnd_diagonalMap, pairSnd_connectionPairOf]

lemma pairFst_sourceTerm_connectionPairOf {u : ℂ → FieldSpace} {w : ℂ} (hu : DifferentiableAt ℝ u w) (y : Fin 4 → ℝ) :
    pairFst (sourceTerm complexStructure (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u) w) = derivAlongReal (firstFiberPotential u) w + twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (secondFiberPotential u) w := by
  have := pairSnd_twistedDerivAlongImag_connectionPairOf hu y
  simp only [sourceTerm, map_sub, pairFst_complexStructure, sub_neg_eq_add, this]
  simp only [derivAlongReal, fderiv_connectionPairOf hu, fderiv_firstFiberPotential hu, pairFst_connectionFirstThirdComponents]
lemma pairSnd_sourceTerm_connectionPairOf {u : ℂ → FieldSpace} {w : ℂ} (hu : DifferentiableAt ℝ u w) (y : Fin 4 → ℝ) :
    pairSnd (sourceTerm complexStructure (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u) w) = derivAlongReal (secondFiberPotential u) w - twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (firstFiberPotential u) w := by
  have := pairFst_twistedDerivAlongImag_connectionPairOf hu y
  simp only [sourceTerm, map_sub, pairSnd_complexStructure, this]
  simp only [derivAlongReal, fderiv_connectionPairOf hu, fderiv_secondFiberPotential hu, pairSnd_connectionFirstThirdComponents]

end CylinderHigherDerivBounds
end MonopoleEquations
