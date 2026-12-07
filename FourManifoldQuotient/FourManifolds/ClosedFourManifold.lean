import FourManifoldQuotient.FourManifolds.FourSphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Contractible

open scoped Manifold ContDiff ContinuousMap
open Set Metric

namespace FourManifoldQuotient

abbrev RealFourSpace : Type := EuclideanSpace ℝ (Fin 4)
abbrev CircleProdCircle : Type := Circle × Circle
noncomputable abbrev modelWithCornersTorusComplex := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)

structure BranchedDoubleCover {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (X Sg : Type) [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg] where
  projection : X → Sg
  deckInvolution : X → X
  coverTube : CircleProdCircle × ℂ → X
  baseTube : CircleProdCircle × ℂ → Sg
  continuous_projection : Continuous projection
  projection_surjective : Function.Surjective projection
  projection_eq_iff : ∀ x y, projection x = projection y ↔ y = x ∨ y = deckInvolution x
  deckInvolution_eq_self_iff : ∀ x, deckInvolution x = x ↔ ∃ t, coverTube (t, 0) = x
  projection_isLocalDiffeomorphAt_of_ne : ∀ x, deckInvolution x ≠ x → IsLocalDiffeomorphAt I (𝓡 4) ∞ projection x
  injOn_coverTube : InjOn coverTube (univ ×ˢ ball 0 1)
  coverTube_isLocalDiffeomorphAt : ∀ t z, ‖z‖ < 1 → IsLocalDiffeomorphAt modelWithCornersTorusComplex I ∞ coverTube (t, z)
  injOn_baseTube : InjOn baseTube (univ ×ˢ ball 0 1)
  baseTube_isLocalDiffeomorphAt : ∀ t z, ‖z‖ < 1 → IsLocalDiffeomorphAt modelWithCornersTorusComplex (𝓡 4) ∞ baseTube (t, z)
  projection_coverTube_eq_baseTube_sq : ∀ t z, ‖z‖ < 1 → projection (coverTube (t, z)) = baseTube (t, z ^ 2)

class ClosedFourManifold (M : Type) [TopologicalSpace M] [ChartedSpace RealFourSpace M] : Prop
    extends IsManifold (𝓡 4) ∞ M, T2Space M, CompactSpace M

end FourManifoldQuotient
