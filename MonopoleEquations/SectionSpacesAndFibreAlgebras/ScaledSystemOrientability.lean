import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.InvariantOrientationExistence
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem scaledGaugeSystem_orientable [Fact IndexZeroPathInvertibleLift] [Fact IndexCalculus] [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign] [Fact ApproximableIsClosedIdeal]
    [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] : ScaledSystemOrientable := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hv k hk J G _ 𝒢 val hR a b r hJ hind hsm
  have hpre : 𝒢.SatisfiesGlobalAxioms := (Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR
  have hfr := ((Fact.out : LevelCompletionFiniteIndex) SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR).1
  have hval := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR).1
  refine InvariantOrientationSymmetryValuedGauge.exists_invariantOrientation_of_autSign_eq_one_on_dense 𝒢 hpre J a b r hJ ?_ hfr hind val
    {γ | ∃ g ∈ 𝒮.gaugeGroup, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g} ?_
    (fun v => 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep
      (𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star v))
    (fun v => 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep v)
    (fun v => 𝒮.algebraScale.bilinearExtension 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep v)
    ((𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep).continuous.comp
      (𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star).continuous)
    (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep).continuous
    (𝒮.algebraScale.bilinearExtension 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep).continuous ?_ ?_ ?_ ?_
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
    rw [← map_inv, hR.configurationAction_eq, hR.map_inv]
  · intro γ; ext y; simp [hR.equationAction_eq]
  · intro γ; ext y; simp [hR.gaugeFixingAction_eq]
  · rintro t γ ⟨g, hg, hγ⟩
    exact hsm t g hg γ hγ

instance instFactScaledSystemOrientable
    [Fact IndexZeroPathInvertibleLift] [Fact IndexCalculus] [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign] [Fact ApproximableIsClosedIdeal]
    [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] : Fact ScaledSystemOrientable := ⟨scaledGaugeSystem_orientable⟩

end MonopoleEquations
