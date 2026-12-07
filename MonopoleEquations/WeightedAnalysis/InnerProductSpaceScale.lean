import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations.FiniteDimensionalScale
open InnerProductScale

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem inner_ofInnerProductSpace (k : ℕ) (u v : Z) : (InnerProductScale.ofInnerProductSpace Z).innerForm k u v = ⟪u, v⟫ := rfl

theorem levelNorm_ofInnerProductSpace (k : ℕ) (z : Z) : (InnerProductScale.ofInnerProductSpace Z).levelNorm k z = ‖z‖ := by
  rw [InnerProductScale.levelNorm, inner_ofInnerProductSpace, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem isFundamentalSeq_ofInnerProductSpace_iff (k : ℕ) (u : ℕ → Z) : (InnerProductScale.ofInnerProductSpace Z).IsFundamentalSeq k u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff, InnerProductScale.IsFundamentalSeq]
  simp only [levelNorm_ofInnerProductSpace, dist_eq_norm]

theorem isAdmissible_ofInnerProductSpace : (InnerProductScale.ofInnerProductSpace Z).IsAdmissible where
  hasCompactEmbedding k u C h := by
    have hb : Bornology.IsBounded (Metric.closedBall (0 : Z) C) := Metric.isBounded_closedBall
    obtain ⟨a, -, φ, hφ, ht⟩ := tendsto_subseq_of_bounded hb (x := u)
      (fun n => by simpa [levelNorm_ofInnerProductSpace] using h n)
    exact ⟨φ, hφ, (isFundamentalSeq_ofInnerProductSpace_iff k _).2 ht.cauchySeq⟩
  hasInjectiveInclusion k u _ h := by simpa [levelNorm_ofInnerProductSpace] using h
  isCompleteAllLevels u h := by
    obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete ((isFundamentalSeq_ofInnerProductSpace_iff 0 u).1 (h 0))
    exact ⟨s, fun k => by simpa [levelNorm_ofInnerProductSpace] using (tendsto_iff_norm_sub_tendsto_zero.1 hs)⟩

def extensionOfLinearMap (σ : InnerProductScale S) (j k : ℕ) (N : Z →ₗ[ℝ] S) : (InnerProductScale.ofInnerProductSpace Z).CompletedLevel j →L[ℝ] σ.CompletedLevel k :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ _ _
    (innerSL ℝ ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel j (stdOrthonormalBasis ℝ Z i))) (σ.toCompletedLevel k (N (stdOrthonormalBasis ℝ Z i)))

theorem extensionOfLinearMap_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (j k : ℕ) (N : Z →ₗ[ℝ] S) (u : Z) :
    extensionOfLinearMap σ j k N ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel j u) = σ.toCompletedLevel k (N u) := by
  have hi : ∀ v w : Z, ⟪(InnerProductScale.ofInnerProductSpace Z).toCompletedLevel j v, (InnerProductScale.ofInnerProductSpace Z).toCompletedLevel j w⟫ = ⟪v, w⟫ := fun v w =>
    ((hE Z (InnerProductScale.ofInnerProductSpace Z) Z (InnerProductScale.ofInnerProductSpace Z) j j).2.1 v w).trans (inner_ofInnerProductSpace j v w)
  simp only [extensionOfLinearMap, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRightL_apply_apply]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ Z).sum_repr' u]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  exact congrArg (fun c : ℝ => c • σ.toCompletedLevel k (N (stdOrthonormalBasis ℝ Z i))) (hi _ _)

theorem isBoundedLinear_and_continuousExtension_eq (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (j k : ℕ) (N : Z →ₗ[ℝ] S) :
    (InnerProductScale.ofInnerProductSpace Z).IsBoundedLinear σ j k N ∧ (InnerProductScale.ofInnerProductSpace Z).continuousExtension σ j k N = extensionOfLinearMap σ j k N :=
  (hE Z (InnerProductScale.ofInnerProductSpace Z) S σ j k).2.2.2.2.2.2.2.2.2.1 N _ (extensionOfLinearMap_toCompletedLevel hE σ j k N)

theorem contDiff_extensionOfLinearMap (σ : InnerProductScale S) (j k : ℕ) (N : ℝ → Z →ₗ[ℝ] S)
    (h : ∀ z, ContDiff ℝ ∞ fun t => σ.toCompletedLevel k (N t z)) : ContDiff ℝ ∞ fun t => extensionOfLinearMap σ j k (N t) := by
  unfold extensionOfLinearMap
  exact ContDiff.sum fun i _ => (ContinuousLinearMap.contDiff _).comp (h _)

end MonopoleEquations.FiniteDimensionalScale
