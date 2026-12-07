import MonopoleEquations.QuotientGluingModel.FoldMapLocalBranches
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FoldMapLocalBranches

theorem horizontalDeckFoldRelProperties_of_parameterBoundsHold [Fact ParameterBoundsHold] [Fact LocalDiffeomorphCriteria] : HorizontalDeckFoldRelProperties := by
  intro g hg
  have hP : g.CutoffProfileProperties := (Fact.out : ParameterBoundsHold) g hg
  exact ⟨fun p p' _ h => ⟨horizontalDeckFoldRel_symm g h, scaledLogNorm_fst_eq_neg_of_horizontalDeckFoldRel g h, horizontalDeckFoldRel_horizontalDeckPeriodMap_left g h, horizontalDeckFoldRel_horizontalDeckPeriodMap_right g h⟩,
    fun p hp => exists_horizontalDeckFoldRel_mem_tubeStrip g hP hp,
    fun p p' hp' p'' hp'' h1 h2 => horizontalDeckFoldRel_unique_mod_period g hP hp' hp'' h1 h2,
    fun p p' hp1 h => exists_isSmoothLocalDiffeomorphAt_horizontalDeckFoldRel g Fact.out hp1 h,
    fun p _ p' hp' h hn => eq_horizontalNegFoldingMap_of_norm_snd_sub_one_lt g hP hp' h hn⟩

instance instFactHorizontalDeckFoldRelProperties [Fact ParameterBoundsHold] [Fact LocalDiffeomorphCriteria] : Fact HorizontalDeckFoldRelProperties :=
  ⟨horizontalDeckFoldRelProperties_of_parameterBoundsHold⟩

end MonopoleEquations.BubbleGluing
