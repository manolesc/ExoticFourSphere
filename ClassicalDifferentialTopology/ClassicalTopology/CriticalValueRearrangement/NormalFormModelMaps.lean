import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.AlteredTransitionMap
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ModelVectorField

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} {Fr : T.NormalFormData lam k}

def toChartCoord (Fr : T.NormalFormData lam k) (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ :=
  tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp m.1, m.2.1, WithLp.ofLp m.2.2)

lemma toChartCoord_apply (Fr : T.NormalFormData lam k) (y : EuclideanSpace ℝ (Fin lam)) (u : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    Fr.toChartCoord (y, u, z) = tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp y, u, WithLp.ofLp z) := rfl

lemma lowerSliceEmbedding_eq_toChartCoord (Fr : T.NormalFormData lam k) (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.lowerSliceEmbedding v = Fr.lowerChart.chart.symm (Fr.toChartCoord (v.1, 2 * Fr.sliceParameter, v.2)) := rfl

lemma upperSliceEmbedding_eq_toChartCoord (Fr : T.NormalFormData lam k) (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.upperSliceEmbedding v = Fr.upperChart.chart.symm (Fr.toChartCoord (v.1, -(2 * Fr.sliceParameter), v.2)) := rfl

section

variable (Fr : T.NormalFormData lam k)

def lowerShearLinearMap : EuclideanSpace ℝ (Fin lam) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (Fr.derivBlockStableToStableEquiv.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).comp Fr.derivBlockUnstableToStable

def lowerSliceShear (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) := (v.1, v.2 - Fr.lowerShearLinearMap v.1)

lemma lowerSliceShear_apply (y : EuclideanSpace ℝ (Fin lam)) (z : EuclideanSpace ℝ (Fin k)) :
    Fr.lowerSliceShear (y, z) = (y, z - Fr.lowerShearLinearMap y) := rfl

@[simp] lemma lowerSliceShear_zero : Fr.lowerSliceShear 0 = 0 := by
  change ((0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)).1,
    (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)).2 -
      Fr.lowerShearLinearMap (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)).1) = 0
  simp

def blockComplementEquiv : EuclideanSpace ℝ (Fin lam) ≃L[ℝ] EuclideanSpace ℝ (Fin lam) :=
  BlockOperator.equivOfBijective (BlockOperator.blockComplement Fr.derivBlockUnstableToUnstable Fr.derivBlockStableToUnstable Fr.derivBlockUnstableToStable Fr.derivBlockStableToStableEquiv)
    (BlockOperator.bijective_blockComplement Fr.derivBlockUnstableToUnstable Fr.derivBlockStableToUnstable Fr.derivBlockUnstableToStable Fr.derivBlockStableToStable Fr.derivBlockStableToStableEquiv
      (by rw [Fr.blockMap_derivBlocks]; exact Fr.lowerToUpperTransitionDerivEquiv.bijective) (BlockOperator.coe_equivOfBijective _ _))

def smoothStep (u : ℝ) : ℝ := Real.smoothTransition ((u - 2 * Fr.sliceParameter) / (1 - 4 * Fr.sliceParameter))

end

namespace LinearizationData

variable (L : Fr.LinearizationData)

section

variable [SigmaCompactSpace M]

def modelTransitTime : ℝ := L.alteredTransitTime 0

lemma modelTransitTime_pos : 0 < L.modelTransitTime := L.alteredTransitTime_zero_pos

def modelSpeed : ℝ → ℝ := (exists_isAdmissibleSpeed_integral_inv_eq Fr.sliceParameter_pos Fr.four_mul_sliceParameter_lt_one L.modelTransitTime_pos).choose

def modelFirstIntegrals (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) :=
  (lowerExpFactor Fr.sliceParameter L.modelSpeed m.2.1 • m.1, (lowerExpFactor Fr.sliceParameter L.modelSpeed m.2.1)⁻¹ • m.2.2)

lemma modelFirstIntegrals_apply (y : EuclideanSpace ℝ (Fin lam)) (u : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    L.modelFirstIntegrals (y, u, z) = (lowerExpFactor Fr.sliceParameter L.modelSpeed u • y, (lowerExpFactor Fr.sliceParameter L.modelSpeed u)⁻¹ • z) := rfl

def middlePieceTime (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) : ℝ :=
  lowerModelTime Fr.sliceParameter L.modelSpeed m.2.1 + Fr.smoothStep m.2.1 * (L.alteredTransitTime (Fr.lowerSliceShear (L.modelFirstIntegrals m)) - L.modelTransitTime)

lemma middlePieceTime_apply (y : EuclideanSpace ℝ (Fin lam)) (u : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    L.middlePieceTime (y, u, z) = lowerModelTime Fr.sliceParameter L.modelSpeed u + Fr.smoothStep u * (L.alteredTransitTime (Fr.lowerSliceShear (L.modelFirstIntegrals (y, u, z))) - L.modelTransitTime) := rfl

def middlePiece (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) : M :=
  L.alteredGradientSlabData.cutoffFlow (L.middlePieceTime m) (Fr.lowerSliceEmbedding (Fr.lowerSliceShear (L.modelFirstIntegrals m)))

def lowerPiece (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) : M :=
  Fr.lowerChart.chart.symm (Fr.toChartCoord (lowerShear (lowerGrowthFactor Fr.sliceParameter L.modelSpeed) Fr.lowerShearLinearMap m))

def upperModelMap (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k) :=
  (Real.exp L.modelTransitTime • Fr.blockComplementEquiv m.1 + (Real.exp (-L.modelTransitTime) * upperGrowthFactor Fr.sliceParameter L.modelSpeed m.2.1) • Fr.derivBlockStableToUnstable m.2.2, m.2.1 - 1,
    Real.exp (-L.modelTransitTime) • Fr.derivBlockStableToStable m.2.2)

lemma upperModelMap_apply (y : EuclideanSpace ℝ (Fin lam)) (u : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    L.upperModelMap (y, u, z) = (Real.exp L.modelTransitTime • Fr.blockComplementEquiv y + (Real.exp (-L.modelTransitTime) * upperGrowthFactor Fr.sliceParameter L.modelSpeed u) • Fr.derivBlockStableToUnstable z, u - 1,
      Real.exp (-L.modelTransitTime) • Fr.derivBlockStableToStable z) := rfl

def upperPiece (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) : M :=
  Fr.upperChart.chart.symm (Fr.toChartCoord (L.upperModelMap m))

end

end LinearizationData

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
