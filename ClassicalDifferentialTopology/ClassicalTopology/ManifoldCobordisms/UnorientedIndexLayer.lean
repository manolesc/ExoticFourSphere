import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.SphereTransversality
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.LowestIndexLayer
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.TransversalityByIsotopy
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationFrameSign

open scoped Manifold Topology ContDiff
open Set Function Metric

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
  ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData

variable {n : ℕ} {C : ManifoldTriad.{u} n}

structure UnorientedIndexLayerData (T : C.NondegenerateHeightFunction) (ξ : C.GradientLikeInteriorVectorField T.toFun) (lam0 : ℕ) where
  slabData : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)
  slabData_heightFunction_eq : slabData.heightFunction = T.toFun ∘ Subtype.val
  slabData_vectorField_eq : slabData.vectorField = ξ.vectorField
  regularLevel : ℝ
  [instIsRegularValue : RegularValuePreimage.IsRegularValue n slabData.heightFunction regularLevel]
  regularLevel_separates_minimal_index : ∀ z (hz : z ∈ T.criticalSet), lam0 ≤ T.index z hz ∧ (T.index z hz = lam0 → T.toFun z < regularLevel) ∧
    (T.index z hz ≠ lam0 → regularLevel < T.toFun z)
  apply_lt_apply_of_index_lt : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z'
  nonempty_criticalPointOfIndex : Nonempty (T.CriticalPointOfIndex lam0)
  unstableSphereDim : ℕ
  index_add_unstableSphereDim_succ_eq_finrank : lam0 + (unstableSphereDim + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  index_succ_add_unstableSphereDim_eq_finrank : (lam0 + 1) + unstableSphereDim = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  unstableSphereDim_add_index_eq : unstableSphereDim + lam0 = n
  criticalPointBelowLevel : ∀ p : T.CriticalPointOfIndex lam0, slabData.CriticalPointBelowLevel p.toInterior regularLevel
  lowerAdaptedChart : ∀ p : T.CriticalPointOfIndex lam0, slabData.AdaptedChart p.toInterior lam0
  lowerChartRadius : T.CriticalPointOfIndex lam0 → ℝ
  lowerInnerRadius : T.CriticalPointOfIndex lam0 → ℝ
  lower_unstableSphereRadii : ∀ p, (lowerAdaptedChart p).UnstableSphereRadii regularLevel (lowerChartRadius p) (lowerInnerRadius p)
  criticalPointAboveLevel : ∀ q : T.CriticalPointOfIndex (lam0 + 1), slabData.CriticalPointAboveLevel q.toInterior regularLevel
  upperAdaptedChart : ∀ q : T.CriticalPointOfIndex (lam0 + 1), slabData.AdaptedChart q.toInterior (lam0 + 1)
  upperChartRadius : T.CriticalPointOfIndex (lam0 + 1) → ℝ
  upperInnerRadius : T.CriticalPointOfIndex (lam0 + 1) → ℝ
  upper_stableSphereRadii : ∀ q, (upperAdaptedChart q).StableSphereRadii regularLevel (upperChartRadius q) (upperInnerRadius q)
  isTransverse_unstableSphere_stableSphere : ∀ p q, IsTransverse (𝓡 unstableSphereDim) (𝓡 lam0) (𝓡 n) ((criticalPointBelowLevel p).unstableSphere (lowerAdaptedChart p) index_add_unstableSphereDim_succ_eq_finrank (lower_unstableSphereRadii p))
    ((criticalPointAboveLevel q).stableSphere (upperAdaptedChart q) index_succ_add_unstableSphereDim_eq_finrank (upper_stableSphereRadii q))

attribute [instance] UnorientedIndexLayerData.instIsRegularValue

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
