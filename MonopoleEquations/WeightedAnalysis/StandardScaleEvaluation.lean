import MonopoleEquations.WeightedAnalysis.PointEvaluationContinuity
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane

namespace PuncturedPlanePointEvaluation
theorem exists_evalAt_toCompletedLevel_and_norm_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact ContinuousExtensionProperties] {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {σ : W →L[ℝ] W}
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s) (m : ℕ) (hm : 4 ≤ m) : ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement,
      (∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z) ∧ ‖evalAt s m z‖ ≤ C * slowWeight z ^ (-(m : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le_slowWeight_rpow_mul_levelNorm hs m hm
  obtain ⟨hEn, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ) s m m
  refine ⟨C, hC0, fun z hz => ?_⟩
  have hr : 0 ≤ slowWeight z ^ (-(m : ℝ)) := Real.rpow_nonneg (by linarith [(lengthScale_pos_and_one_le_slowWeight z).2]) _
  exact evalAt_toCompletedLevel_and_norm_le_of_le m z _ (mul_nonneg hC0 hr) hEn hd (hC z hz)
end PuncturedPlanePointEvaluation

open PuncturedPlanePointEvaluation in
theorem standardScaleEvaluation [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact StandardScaleCompactInjective]
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : StandardScaleEvaluation := by
  intro W _ _ _ σ s hs m hm
  obtain ⟨C, hC0, hC⟩ := exists_evalAt_toCompletedLevel_and_norm_le hs m hm
  have hspec : ∀ z ∈ originComplement, ∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z := fun z hz => (hC z hz).1
  have hev : ∀ z ∈ originComplement, ‖evalAt s m z‖ ≤ C * slowWeight z ^ (-(m : ℝ)) := fun z hz => (hC z hz).2
  have hev1 : ∀ z ∈ originComplement, ‖evalAt s m z‖ ≤ C := fun z hz => by
    have hg := lengthScale_pos_and_one_le_slowWeight z
    have : slowWeight z ^ (-(m : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hg.2 (by simp)
    exact (hev z hz).trans (by nlinarith)
  refine ⟨hspec, ⟨C, hev⟩, fun y hy => eq_zero_of_evalAt_eq_zero hs m hm C hC0 hev hspec y hy,
    fun y => continuousOn_evalAt_apply m C hev1 hspec y, fun m' hmm z hz y => ?_⟩
  obtain ⟨C', -, hC'⟩ := exists_evalAt_toCompletedLevel_and_norm_le hs m' (hm.trans hmm)
  exact evalAt_inclusion m m' hmm z (hspec z hz) (hC' z hz).1 y

instance instFactStandardScaleEvaluation
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact StandardScaleCompactInjective] [Fact ContinuousExtensionProperties]
    [Fact InclusionProperties] : Fact StandardScaleEvaluation := ⟨standardScaleEvaluation⟩

end MonopoleEquations
