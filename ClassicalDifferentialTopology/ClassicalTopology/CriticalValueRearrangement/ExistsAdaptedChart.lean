import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ScaledSphereEmbeddings

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace GradientSlabData

variable (S : GradientSlabData I M)

theorem nonempty_adaptedChart_of_isCriticalPoint {p : M} (hp : IsCriticalPoint I S.heightFunction p)
    (hpw : S.heightFunction p ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)) :
    Nonempty (S.AdaptedChart p (negativeIndex (secondDeriv I S.heightFunction p))) := by
  obtain ⟨Ψ₀, hΨ₀⟩ := S.isGradientLike.exists_normalFormChart p hp
  set U : Set M := S.heightFunction ⁻¹' Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage S.contMDiff_heightFunction.continuous
  refine ⟨{ toQuadraticFormChart := Ψ₀.restrOpen U hUo hpw, mfderiv_vectorField_eq := fun x hx => ?_, source_subset_preimage_Icc := ?_ }⟩
  · rw [QuadraticFormChart.restrOpen_chart_source] at hx
    rw [QuadraticFormChart.restrOpen_chart_coe]
    exact hΨ₀ x hx.1
  · intro x hx
    rw [QuadraticFormChart.restrOpen_chart_source] at hx
    exact Ioo_subset_Icc_self hx.2

lemma AdaptedChart.exists_closedBall_subset_target {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) :
    ∃ R > 0, closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 Ψ.chart.open_target 0 Ψ.zero_mem_target
  exact ⟨R / 2, by linarith, (closedBall_subset_ball (by linarith)).trans hball⟩

namespace IsolatedCriticalPair

variable {S} {b : ℝ} {p q : M} (T : S.IsolatedCriticalPair p q b)
include T

theorem exists_isAdmissibleRadiusBelow {lam : ℕ} (Ψ : S.AdaptedChart p lam) : ∃ R ε, T.IsAdmissibleRadiusBelow Ψ R ε := by
  obtain ⟨R, hR, hball⟩ := Ψ.exists_closedBall_subset_target
  obtain ⟨ε, hε, hεR, hεb⟩ : ∃ ε, 0 < ε ∧ ε < R ∧ ε ^ 2 < b - S.heightFunction p := by
    have hgap : 0 < b - S.heightFunction p := by linarith [T.lower_lt_level]
    refine ⟨min (R / 2) (min 1 ((b - S.heightFunction p) / 2)), ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min one_pos (by linarith))
    · exact (min_le_left _ _).trans_lt (by linarith)
    · have h1 : min (R / 2) (min 1 ((b - S.heightFunction p) / 2)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : min (R / 2) (min 1 ((b - S.heightFunction p) / 2)) ≤ (b - S.heightFunction p) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h0 : 0 ≤ min (R / 2) (min 1 ((b - S.heightFunction p) / 2)) :=
        le_min (by linarith) (le_min zero_le_one (by linarith))
      nlinarith
  exact ⟨R, ε, ⟨hε, hεR, hball, by linarith⟩⟩

theorem exists_isAdmissibleRadiusAbove {lam : ℕ} (Ψ : S.AdaptedChart q lam) : ∃ R ε, T.IsAdmissibleRadiusAbove Ψ R ε := by
  obtain ⟨R, hR, hball⟩ := Ψ.exists_closedBall_subset_target
  obtain ⟨ε, hε, hεR, hεb⟩ : ∃ ε, 0 < ε ∧ ε < R ∧ ε ^ 2 < S.heightFunction q - b := by
    have hgap : 0 < S.heightFunction q - b := by linarith [T.level_lt_upper]
    refine ⟨min (R / 2) (min 1 ((S.heightFunction q - b) / 2)), ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min one_pos (by linarith))
    · exact (min_le_left _ _).trans_lt (by linarith)
    · have h1 : min (R / 2) (min 1 ((S.heightFunction q - b) / 2)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : min (R / 2) (min 1 ((S.heightFunction q - b) / 2)) ≤ (S.heightFunction q - b) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h0 : 0 ≤ min (R / 2) (min 1 ((S.heightFunction q - b) / 2)) :=
        le_min (by linarith) (le_min zero_le_one (by linarith))
      nlinarith
  exact ⟨R, ε, ⟨hε, hεR, hball, by linarith⟩⟩

theorem nonempty_adaptedChart_lower : Nonempty (S.AdaptedChart p (negativeIndex (secondDeriv I S.heightFunction p))) :=
  S.nonempty_adaptedChart_of_isCriticalPoint T.isCriticalPoint_lower T.lower_mem_innerWindow

theorem nonempty_adaptedChart_upper : Nonempty (S.AdaptedChart q (negativeIndex (secondDeriv I S.heightFunction q))) :=
  S.nonempty_adaptedChart_of_isCriticalPoint T.isCriticalPoint_upper T.upper_mem_innerWindow

end IsolatedCriticalPair

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
