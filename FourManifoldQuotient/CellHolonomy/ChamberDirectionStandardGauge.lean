import FourManifoldQuotient.CellHolonomy.PureMappingClassRelations

namespace FourManifoldQuotient

theorem holonomyHasStandardGauge_of_hasChamberDirectionHolonomyGauge [Fact HasChamberDirectionHolonomyGauge] : HolonomyHasStandardGauge := by
  intro G _ H
  obtain ⟨_, hg⟩ := (Fact.out : HasChamberDirectionHolonomyGauge)
  obtain ⟨g, k, hR, h0, h1, htab, hmem⟩ := hg G H
  obtain ⟨v, hpm, hk⟩ := chamberRelationSolutionsEvalWords_holds G k hR h0 h1
  refine ⟨g, v, ⟨hpm, ?_, ?_⟩⟩
  · intro C D D' p q γ hp hq hγ
    rw [htab C D D' γ hp hq hγ, hk, hk]
  · intro p q γ
    refine (Subgroup.closure_le _).mpr ?_ (hmem γ)
    rintro _ ⟨⟨C, D⟩, rfl⟩
    show k C D ∈ v.vertexSubgroup
    rw [hk]
    exact FiveTuple.evalWord_mem_vertexSubgroup v _

instance instFactHolonomyHasStandardGauge [Fact HasChamberDirectionHolonomyGauge] : Fact HolonomyHasStandardGauge := ⟨holonomyHasStandardGauge_of_hasChamberDirectionHolonomyGauge⟩

end FourManifoldQuotient
