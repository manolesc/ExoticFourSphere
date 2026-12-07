import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierConvolutionBounds
open scoped Topology RealInnerProductSpace ContDiff BoundedContinuousFunction
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCompactness

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_subseq_uniformly_close_of_bounded_slope_bounded {Kb : Set RealFourSpace} (hKb : IsCompact Kb) (h : ℕ → ℕ → RealFourSpace → W) (M : ℕ → ℝ)
    (L : ℕ → NNReal) (hb : ∀ m n x, ‖h m n x‖ ≤ M m) (hL : ∀ m n, LipschitzWith (L m) (h m n))
    (hs : ∀ m n x, x ∉ Kb → h m n x = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∀ δ > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ x,
      ‖h m (φ a) x - h m (φ b) x‖ < δ := by
  have : CompactSpace Kb := isCompact_iff_compactSpace.mp hKb
  let F : ℕ → ℕ → (Kb →ᵇ W) := fun m n => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => h m n x, (hL m n).continuous.comp continuous_subtype_val⟩
  let A : ℕ → Set (Kb →ᵇ W) := fun m => Set.range (F m)
  have hA : ∀ m, IsCompact (closure (A m)) := by
    intro m
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : W) (M m))
      (isCompact_closedBall _ _) (A m) ?_ ?_
    · rintro f x ⟨n, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact hb m n x
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ (L m)
      rintro ⟨f, n, rfl⟩
      exact LipschitzWith.of_dist_le_mul fun x y => (hL m n).dist_le_mul x y
  let X : ℕ → (ℕ → (Kb →ᵇ W)) := fun n m => F m n
  have hX : ∀ n, X n ∈ Set.univ.pi (fun m => closure (A m)) :=
    fun n => Set.mem_univ_pi.mpr fun m => subset_closure ⟨n, rfl⟩
  obtain ⟨a, -, φ, hφ, htend⟩ := (isCompact_univ_pi hA).tendsto_subseq hX
  refine ⟨φ, hφ, fun m δ hδ => ?_⟩
  have hm : Tendsto (fun n => F m (φ n)) atTop (𝓝 (a m)) := tendsto_pi_nhds.mp htend m
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hm.cauchySeq δ hδ
  refine ⟨N, fun a' ha b hb x => ?_⟩
  by_cases hx : x ∈ Kb
  · have := (BoundedContinuousFunction.dist_coe_le_dist (f := F m (φ a')) (g := F m (φ b))
      ⟨x, hx⟩).trans_lt (hN a' ha b hb)
    rw [dist_eq_norm] at this
    exact this
  · rw [hs _ _ x hx, hs _ _ x hx, sub_zero, norm_zero]
    exact hδ

end JetNormCompactness
end MonopoleEquations
