import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
import MonopoleEquations.NeckSplicingLimits.StabilizedOperatorFiniteKernel
open scoped ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace StabilizedOperatorSplitting
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isSmoothSection_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) :
    κ.IsSmoothSection (fun _ _ => (0 : W)) := ⟨fun _ => contDiffOn_const, fun a b x _ => by simp⟩

theorem orthogonalSumMk_zero {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] :
    orthogonalSumMk (0 : W) (0 : W') = 0 := rfl

theorem orthogonalSumMk_fst {W W' : Type} (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
theorem orthogonalSumMk_snd {W W' : Type} (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl

theorem inner_orthogonalSumMk_fst {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (u : OrthogonalSum W W') (w : W) :
    ⟪u, orthogonalSumMk w (0 : W')⟫ = ⟪u.fst, w⟫ := by
  rw [WithLp.prod_inner_apply]; simp [orthogonalSumMk_fst, orthogonalSumMk_snd]

theorem inner_orthogonalSumMk_snd {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (u : OrthogonalSum W W') (w : W') :
    ⟪u, orthogonalSumMk (0 : W) w⟫ = ⟪u.snd, w⟫ := by
  rw [WithLp.prod_inner_apply]; simp [orthogonalSumMk_fst, orthogonalSumMk_snd]

theorem sum_smul_orthogonalSumMk_add {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {N : ℕ} (γ δ : Fin N → ℝ) (w : Fin N → OrthogonalSum W W') :
    ∑ i, γ i • orthogonalSumMk (w i).fst (0 : W') + ∑ i, δ i • orthogonalSumMk (0 : W) (w i).snd =
      orthogonalSumMk (∑ i, γ i • w i).fst (∑ i, δ i • w i).snd := by
  apply WithLp.ofLp_injective
  ext <;> simp only [orthogonalSumMk, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
    Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · show _ = orthogonalSumFst W W' _; rw [map_sum]; simp [orthogonalSumFst]
  · show _ = orthogonalSumSnd W W' _; rw [map_sum]; simp [orthogonalSumSnd]

end StabilizedOperatorSplitting
end MonopoleEquations
