import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open Set TopologicalSpace
noncomputable section
namespace MonopoleEquations

theorem secondCountableCompletedLevel_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] : SecondCountableCompletedLevel := by
  intro S _ _ σ hR k
  have hd : DenseRange (σ.inclusion (k + 1) k) :=
    (((Fact.out : ContinuousExtensionProperties) S σ S σ (k + 1) k).2.2.2.2.2.1 (Nat.le_succ k)).2.2
  have hc : IsFiniteRankLimit (σ.inclusion (k + 1) k) :=
    ((Fact.out : InclusionProperties) S σ).2.1 hR (k + 1) k (Nat.lt_succ_self k)
  have hk : IsCompactOperator (σ.inclusion (k + 1) k) :=
    ((Fact.out : ApproximableIsClosedIdeal) (σ.CompletedLevel (k + 1)) (σ.CompletedLevel k) (σ.CompletedLevel k)).2.2.2.2.2.2.2.1 _ hc
  have hsep : IsSeparable (range (σ.inclusion (k + 1) k)) := by
    have hU : range (σ.inclusion (k + 1) k) ⊆
        ⋃ n : ℕ, closure (σ.inclusion (k + 1) k '' Metric.closedBall 0 (n : ℝ)) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact mem_iUnion.2 ⟨n, subset_closure ⟨x, by simpa using hn, rfl⟩⟩
    refine IsSeparable.mono (IsSeparable.iUnion fun n : ℕ => ?_) hU
    exact (hk.isCompact_closure_image_closedBall (n : ℝ)).isSeparable
  obtain ⟨c, hcc, hcs⟩ := hsep
  have hdense : Dense c := by
    intro x
    have h1 : closure (range (σ.inclusion (k + 1) k)) ⊆ closure c :=
      closure_minimal hcs isClosed_closure
    exact h1 (hd x)
  have : SeparableSpace (σ.CompletedLevel k) := ⟨⟨c, hcc, hdense⟩⟩
  exact UniformSpace.secondCountable_of_separable _

instance instFactSecondCountableCompletedLevel [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] :
    Fact SecondCountableCompletedLevel := ⟨secondCountableCompletedLevel_holds⟩

end MonopoleEquations
