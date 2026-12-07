import MonopoleEquations.BubblingCompactness.PuncturedBallEnergyIntegral
import MonopoleEquations.BubblingCompactness.PuncturedBallJetBoundInduction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallJetBounds
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_forall_jetNormSq_le_of_onPuncturedBall [Fact NeckJetPowerDecay] [Fact GradientInteriorEstimate] [Fact RemovablePointSingularitySqNorm] [Fact JetNormSqSecondDerivLowerBound]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (D : LocalConfiguration r s V)
    (R : ℝ) (hD : D.OnPuncturedBall P τ R) (k : ℕ) :
    ∃ ρ, 0 < ρ ∧ ∃ M, ∀ j ≤ k, ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, D.jetNormSq P j y ≤ M := by
  induction k with
  | zero =>
    obtain ⟨ρ, hρ, M, hM⟩ := exists_jetNormSq_zero_le_of_onPuncturedBall P τ hP D R hD
    exact ⟨ρ, hρ, M, fun j hj y hy => by rw [Nat.le_zero.1 hj]; exact hM y hy⟩
  | succ k ih =>
    obtain ⟨ρ, hρ, M, hM⟩ := ih
    obtain ⟨ρ', hρ', M', hM'⟩ := exists_jetNormSq_succ_le_of_forall_le P τ hP D R hD k ρ hρ M hM
    refine ⟨min ρ ρ', lt_min hρ hρ', max M M', fun j hj y hy => ?_⟩
    have hy1 : y ∈ ball (0 : RealFourSpace) ρ \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _)) hy
    have hy2 : y ∈ ball (0 : RealFourSpace) ρ' \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _)) hy
    rcases Nat.le_succ_iff.1 hj with h | h
    · exact (hM j h y hy1).trans (le_max_left _ _)
    · subst h; exact (hM' y hy2).trans (le_max_right _ _)

end PuncturedBallJetBounds

theorem puncturedJetBounded [Fact NeckJetPowerDecay] [Fact RemovablePointSingularitySqNorm] [Fact GradientInteriorEstimate] [Fact JetNormSqSecondDerivLowerBound] :
    PuncturedJetBounded := by
  intro r s V _ _ _ P τ hP D R hD k
  obtain ⟨ρ, hρ, M, hM⟩ := PuncturedBallJetBounds.exists_forall_jetNormSq_le_of_onPuncturedBall P τ hP D R hD k
  have hR := hD.radius_pos
  have hU : D.domain = ball 0 R \ {0} := hD.domain_eq
  have hKc : IsCompact (closedBall (0 : RealFourSpace) (R / 2) \ ball 0 ρ) :=
    (isCompact_closedBall 0 _).diff isOpen_ball
  have hsub : closedBall (0 : RealFourSpace) (R / 2) \ ball 0 ρ ⊆ D.domain := by
    rw [hU]
    rintro y ⟨hy1, hy2⟩
    refine ⟨closedBall_subset_ball (by linarith) hy1, fun h0 => hy2 ?_⟩
    rw [mem_singleton_iff.1 h0]
    exact mem_ball_self hρ
  obtain ⟨CB, -, hJB⟩ := (Fact.out : JetNormSqSecondDerivLowerBound) r s V P τ hP k 1 one_pos
  have hc : ContinuousOn (D.jetNormSq P k) (closedBall 0 (R / 2) \ ball 0 ρ) :=
    (hJB D hD.isSmooth).1.continuousOn.mono hsub
  obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn hc
  refine ⟨max M M₂, fun y hy => ?_⟩
  by_cases hyρ : y ∈ ball (0 : RealFourSpace) ρ
  · exact (hM k le_rfl y ⟨hyρ, hy.2⟩).trans (le_max_left _ _)
  · have h := hM₂ y ⟨ball_subset_closedBall hy.1, hyρ⟩
    have h' : |D.jetNormSq P k y| ≤ M₂ := by simpa [Real.norm_eq_abs] using h
    exact ((le_abs_self _).trans h').trans (le_max_right _ _)

instance instFactPuncturedJetBounded
    [Fact NeckJetPowerDecay] [Fact RemovablePointSingularitySqNorm] [Fact GradientInteriorEstimate] [Fact JetNormSqSecondDerivLowerBound] :
    Fact PuncturedJetBounded := ⟨puncturedJetBounded⟩

end MonopoleEquations
