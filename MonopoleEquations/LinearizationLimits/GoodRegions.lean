import MonopoleEquations.LinearizationLimits.EventualSurjectivityOfRegularParameters
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GoodRegionSelection
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

def regularTimeNorms (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) : Set (ℝ × (Fin p.extension.numBlocks → ℝ)) :=
  {q | ∃ B' z, MemThickenedRegion 𝒟 p b ε B' z ∧ z.time ∈ Icc (-ε) (1 + ε) ∧ q = (z.time, p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration)}

def IsGoodRegion (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) : Prop :=
  (∀ B' z, MemThickenedRegion 𝒟 p b ε B' z → z.time ∈ Icc (-ε) (1 + ε) → (B'.metric 𝒟.metric z.time).StabilizerActsTrivially z.configuration ∧
    p.IsBlockwiseSurjective (B'.metric 𝒟.metric z.time) z.configuration ∧ z.LinearizationSurjective (B'.metric 𝒟.metric z.time) (𝒟.coupling z.time)) ∧
  closure (regularTimeNorms 𝒟 p b ε) ⊆ p.extension.domain

theorem eventually_good_one_div_succ [Fact ExistsSolutionFamilyLimit] [Fact TrueSolutionsCorrespond] [Fact StabilizerActsTriviallyIsOpen] [Fact BlockwiseSurjectiveIsOpen] [Fact LinearizedSurjectivityIsOpen]
    [Fact LinearizationMapsSections] [Fact ThickeningSurjectiveOfSubset] (hB : GaugeEquivalentOffFinite B B) (hS : StandingHypotheses 𝒟) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P)
    (hW : SolutionsAvoidDomainBoundary 𝒟 E) {b m κ : ℝ} (hm : IsLargeShift 𝒟.metric (b + 1) m) {F : List (OperatorWord 𝒜 r s V)} (hF : ∀ w ∈ F, w.IsAdmissible B)
    (hFg : ∀ (B' : B.EquivalentOffFinite), ∀ t ∈ Icc (0 : ℝ) 1, ∀ c,
      E.IsSolution (B'.metric 𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c → c.matterField ∈ B'.1.positiveActionCocycle.smoothSections → TopologicalChargeGE 𝒟 B' t c.potential →
      (t, E.blockSqNorms (B'.metric 𝒟.metric t) c) ∈ E.domain → 𝒜.IsNormBoundedBy c.matterField (b + 1) → 𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature c.potential) (b + 1) →
      (thickeningOfWords E m F).IsBlockwiseSurjective (B'.metric 𝒟.metric t) c ∧
        StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ (B'.metric 𝒟.metric t) (𝒟.coupling t))
    (hκE : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) A, (B'.metric 𝒟.metric t).IsConnection A → TopologicalChargeGE 𝒟 B' t A →
      𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature A) (b + 1) → (𝒟.metric t).l2NormSq ((𝒟.metric t).localCurvature A) ≤ κ)
    (hκc : ∀ t ∈ Icc (-1 : ℝ) 2, ‖𝒟.coupling t‖ ≤ κ) :
    ∀ᶠ (j : ℕ) in atTop, IsGoodRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1)) := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  have hw : ∀ j : ℕ, ¬ IsGoodRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1)) →
      ∃ (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V (thickeningOfWords E m F).numWords) (q : ℝ × (Fin E.numBlocks → ℝ)),
        (MemThickenedRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1)) B' z ∧
          z.time ∈ Icc (-(1 / ((j : ℝ) + 1))) (1 + 1 / ((j : ℝ) + 1))) ∧
        dist q (z.time, E.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) < 1 / ((j : ℝ) + 1) ∧
        (¬ ((B'.metric 𝒟.metric z.time).StabilizerActsTrivially z.configuration ∧ (thickeningOfWords E m F).IsBlockwiseSurjective (B'.metric 𝒟.metric z.time) z.configuration ∧
          z.LinearizationSurjective (B'.metric 𝒟.metric z.time) (𝒟.coupling z.time)) ∨ q ∉ E.domain) := by
    intro j hj
    by_cases h1 : ∀ B' z, MemThickenedRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1)) B' z →
        z.time ∈ Icc (-(1 / ((j : ℝ) + 1))) (1 + 1 / ((j : ℝ) + 1)) → (B'.metric 𝒟.metric z.time).StabilizerActsTrivially z.configuration ∧
        (thickeningOfWords E m F).IsBlockwiseSurjective (B'.metric 𝒟.metric z.time) z.configuration ∧ z.LinearizationSurjective (B'.metric 𝒟.metric z.time) (𝒟.coupling z.time)
    · have h2 : ¬ closure (regularTimeNorms 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1))) ⊆ E.domain := fun h => hj ⟨h1, h⟩
      obtain ⟨q, hq, hqΩ⟩ := Set.not_subset.1 h2
      obtain ⟨q', ⟨B', z, hz, ht, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hq _ (one_div_natCast_add_one_pos_le j).1
      exact ⟨B', z, q, ⟨hz, ht⟩, hd, Or.inr hqΩ⟩
    · simp only [not_forall] at h1
      obtain ⟨B', z, hz, ht, hbad⟩ := h1
      exact ⟨B', z, _, ⟨hz, ht⟩, by rw [dist_self]; exact (one_div_natCast_add_one_pos_le j).1, Or.inl hbad⟩
  obtain ⟨j0, hj0⟩ := hne.exists
  obtain ⟨B0, z0, -, -⟩ := hw j0 hj0
  have : Nonempty B.EquivalentOffFinite := ⟨B0⟩
  have : Nonempty (StabilizedConfiguration 𝒜 r s V (thickeningOfWords E m F).numWords) := ⟨z0⟩
  choose! Bn z q hwit using hw
  have : ((atTop : Filter ℕ) ⊓ 𝓟 {j | ¬ IsGoodRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1))}).NeBot :=
    frequently_iff_neBot.1 hne
  have hl := Ultrafilter.of_le ((atTop : Filter ℕ) ⊓ 𝓟 {j | ¬ IsGoodRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1))})
  set l := Ultrafilter.of ((atTop : Filter ℕ) ⊓ 𝓟 {j | ¬ IsGoodRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1))})
  have hlA : (l : Filter ℕ) ≤ atTop := hl.trans inf_le_left
  have hbad : ∀ᶠ (j : ℕ) in (l : Filter ℕ), ¬ IsGoodRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1)) :=
    (hl.trans inf_le_right) (mem_principal_self _)
  have hW' := hbad.mono fun j hj => hwit j hj
  obtain ⟨qL, hqLΩ, hlim, hgoodev⟩ :=
    exists_limit_eventually_surjective_of_regular hB hS hE hW hm hF hFg hκE hκc l hlA Bn z (hW'.mono fun j h => h.1)
  have hqlim : Tendsto q (l : Filter ℕ) (𝓝 qL) := by
    refine tendsto_of_tendsto_of_dist hlim ?_
    refine squeeze_zero' (Eventually.of_forall fun j => dist_nonneg) (hW'.mono fun j h => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hlA)
    rw [dist_comm]; exact h.2.1.le
  have hqΩ : ∀ᶠ j in (l : Filter ℕ), q j ∈ E.domain := hqlim (hE.isOpen_domain.mem_nhds hqLΩ)
  obtain ⟨j, ⟨-, -, hb⟩, hg, hqj⟩ := (hW'.and (hgoodev.and hqΩ)).exists
  rcases hb with h | h
  · exact h hg
  · exact h hqj

end GoodRegionSelection
end MonopoleEquations
