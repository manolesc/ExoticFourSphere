import MonopoleEquations.SectionSpacesAndFibreAlgebras.NeckAndEndConditionInstances

open scoped Manifold ContDiff ContinuousMap

namespace MonopoleEquations

theorem existsExoticFourSphere :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M) (_ : IsManifold (𝓡 4) ∞ M),
      Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) ∧
        IsEmpty (M ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
  (Fact.out : MonopoleEquations.ExistsExoticFourSphere)

end MonopoleEquations
