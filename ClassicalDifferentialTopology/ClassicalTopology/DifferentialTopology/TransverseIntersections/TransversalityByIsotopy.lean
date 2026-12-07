import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.ParametricTransversality
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.CompositeFlow

open scoped Manifold Topology ContDiff
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

universe u v w

theorem transversePositionByIsotopy_of_add_le {r s n : ℕ} (hrs : r + s ≤ n) : TransversePositionByIsotopy.{u, v, w} r s n := by
  intro P _ _ _ _ _ Q _ _ _ _ _ V _ _ _ _ _ φ ψ hφ _ hψ _
  have : SecondCountableTopology P := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin r)) P
  have : SecondCountableTopology Q := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin s)) Q
  have : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) V
  obtain ⟨N, X, hX, hspan⟩ := exists_fin_vectorFields_span (𝓡 n) V
  set Φ : P × EuclideanSpace ℝ (Fin N) → V := fun pb => multiFlow X hX pb.2 (φ pb.1) with hΦdef
  have hΦ : ContMDiff ((𝓡 r).prod (𝓡 N)) (𝓡 n) ∞ Φ :=
    (contMDiff_multiFlow X hX).comp ((hφ.comp contMDiff_fst).prodMk contMDiff_snd)
  have h0 : ∀ v, Surjective (mfderiv (𝓡 N) (𝓡 n) (fun b => multiFlow X hX b v) 0) :=
    surjective_mfderiv_multiFlow_zero X hX hspan
  obtain ⟨ε, hε, hball⟩ := exists_ball_surjective_mfderiv_right (J := 𝓡 n) (I := 𝓡 n)
    (Φ := fun vb : V × EuclideanSpace ℝ (Fin N) => multiFlow X hX vb.2 vb.1) ((contMDiff_multiFlow X hX).of_le (by simp)) h0
  have hsub : ∀ p, ∀ b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε,
      Surjective (mfderiv (𝓡 N) (𝓡 n) (fun b' => Φ (p, b')) b) := fun p b hb => hball (φ p) b hb
  obtain ⟨b, -, htr⟩ := ParametricTransversality.exists_mem_isTransverse hΦ hψ Metric.isOpen_ball hsub hrs ⟨0, Metric.mem_ball_self hε⟩
  refine ⟨multiFlowDiffeotopy X hX b, ?_⟩
  first
  | exact htr
  | (convert htr using 1; funext p; exact multiFlowDiffeotopy_one X hX b (φ p))
  | (simp only [multiFlowDiffeotopy_one]; exact htr)

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
