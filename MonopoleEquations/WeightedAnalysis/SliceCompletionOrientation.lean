import MonopoleEquations.WeightedAnalysis.SliceCompletion
import MonopoleEquations.WeightedAnalysis.InvariantOrientationExistence
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem sliceCompletionOrientable_of_indexZeroPathInvertibleLift [Fact IndexZeroPathInvertibleLift] [Fact IndexCalculus] [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign] [Fact ApproximableIsClosedIdeal]
    [Fact SliceCompletionFiniteIndex] [Fact SliceCompletionGlobalAxioms] [Fact SliceCompletionValues] : SliceCompletionOrientable := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hv k hk J G _ 𝒢 val hR a b r hJ hind hsm
  have hpre : 𝒢.SatisfiesGlobalAxioms := (Fact.out : SliceCompletionGlobalAxioms) SX SY SL SW SA ST 𝒮 hv k hk J G 𝒢 val hR
  have hfr := ((Fact.out : SliceCompletionFiniteIndex) SX SY SL SW SA ST 𝒮 hv k hk J G 𝒢 val hR).1
  have hval := ((Fact.out : SliceCompletionValues) SX SY SL SW SA ST 𝒮 hv k hk J G 𝒢 val hR).1
  refine InvariantOrientationSeparateGauge.exists_invariantOrientation 𝒢 hpre J a b r hJ ?_ hfr hind val
    {γ | ∃ g ∈ 𝒮.gaugeGroup, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g} ?_
    (fun v => 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction
      (𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star v))
    (fun v => 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationAction v)
    (fun v => 𝒮.algebraScale.bilinearExtension 𝒮.sliceScale 𝒮.sliceScale (k + 2) k k 𝒮.gaugeFixingAction v)
    ((𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction).continuous.comp
      (𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star).continuous)
    (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationAction).continuous
    (𝒮.algebraScale.bilinearExtension 𝒮.sliceScale 𝒮.sliceScale (k + 2) k k 𝒮.gaugeFixingAction).continuous ?_ ?_ ?_ ?_
  · intro t x hz
    rw [hR.domain_eq] at hz; exact hz.1
  · intro γ
    have h1 : val γ ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) := by rw [← hR.range_eq_closure]; exact ⟨γ, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨γ', hγ'⟩ := hval g hg
    exact ⟨γ', ⟨g, hg, hγ'⟩, hγ'⟩
  · intro γ
    ext x
    change (𝒢.configurationAction γ)⁻¹ x = _
    rw [← map_inv, hR.configurationAction_eq, hR.val_inv]
  · intro γ; ext y; simp [hR.equationAction_eq]
  · intro γ; ext y; simp [hR.gaugeFixingAction_eq]
  · rintro t γ ⟨g, hg, hγ⟩
    exact hsm t g hg γ hγ

instance instFactSliceCompletionOrientation
    [Fact IndexZeroPathInvertibleLift] [Fact IndexCalculus] [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign] [Fact ApproximableIsClosedIdeal]
    [Fact SliceCompletionFiniteIndex] [Fact SliceCompletionGlobalAxioms] [Fact SliceCompletionValues] : Fact SliceCompletionOrientable := ⟨sliceCompletionOrientable_of_indexZeroPathInvertibleLift⟩

end MonopoleEquations
