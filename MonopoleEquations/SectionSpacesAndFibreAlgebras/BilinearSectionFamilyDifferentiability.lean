import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompletedLevelBilinearExtension
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
open SectionAndBilinearPaths

theorem contDiffFamilyBilinearAndSection [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ChartJetNormBound] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties] :
    ContDiffFamilyBilinearAndSection := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ W' _ _ _ κ' hκ' W'' _ _ _ κ'' hκ'' σ σ' σ'' hσ hσ' hσ''
  have hE : ContinuousExtensionProperties := Fact.out
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  refine ⟨fun Q Bc hB hQ m j hm hj => ?_, fun f hf k => ?_⟩
  · have hJS : IsJointlySmooth Bc := hB
    have hg := bilinearPreservesSections_of_isPointwiseBilinearRepresentedBy Q hQ
    have hBdd : ∀ n s, σ.IsBoundedBilinear σ' σ'' m j j (bilinearSectionMap (IsJointlySmooth.iterate_timeDeriv hJS n) (bilinearPreservesSections_iteratedTimeDeriv hJS hg n) s) :=
      fun n s => ((Fact.out : CoordinateScaleBilinearBounds) X 𝒜 W κ hκ W' κ' hκ' W'' κ'' hκ'' σ σ' σ'' hσ hσ' hσ'' _
        ⟨iteratedTimeDeriv Bc n s, fun a => (IsJointlySmooth.iterate_timeDeriv hJS n).contDiffOn_timeSlice s a, isPointwiseBilinearRepresentedBy_bilinearSectionMap _ _ s⟩ m j hm hj).1
    let g : ℕ → ℝ → σ.CompletedLevel m →L[ℝ] σ'.CompletedLevel j →L[ℝ] σ''.CompletedLevel j := fun n t =>
      σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap (IsJointlySmooth.iterate_timeDeriv hJS n) (bilinearPreservesSections_iteratedTimeDeriv hJS hg n) t)
    have hc := contDiff_of_hasDerivAt_succ g fun n t => hasDerivAt_bilinearExtension_bilinearSectionMap hE Fact.out Fact.out hκ hκ' hσ hσ' hσ'' K hm hj
      (IsJointlySmooth.iterate_timeDeriv hJS n) (bilinearPreservesSections_iteratedTimeDeriv hJS hg n) (hBdd n) (hBdd (n + 1)) t
    have e : g 0 = fun t => σ.bilinearExtension σ' σ'' m j j (Q t) := funext fun t => by
      show σ.bilinearExtension σ' σ'' m j j (bilinearSectionMap hJS (bilinearPreservesSections_iteratedTimeDeriv hJS hg 0) t) = _
      rw [bilinearSectionMap_eq_of_isPointwiseBilinearRepresentedBy hJS Q hQ t]
    rw [← e]
    exact hc
  · have hJS : IsJointlySmooth (fun s => (f s).1) := hf
    have hg := isSectionAtEachTime_coe f
    let g : ℕ → ℝ → σ.CompletedLevel k := fun n t => σ.toCompletedLevel k (sectionPath (IsJointlySmooth.iterate_timeDeriv hJS n) (isSectionAtEachTime_iteratedTimeDeriv hJS hg n) t)
    have hc := contDiff_of_hasDerivAt_succ g fun n t => hasDerivAt_toCompletedLevel_sectionPath hE hσ K k (IsJointlySmooth.iterate_timeDeriv hJS n) (isSectionAtEachTime_iteratedTimeDeriv hJS hg n) t
    have e : g 0 = fun t => σ.toCompletedLevel k (f t) := funext fun t => by
      show σ.toCompletedLevel k (sectionPath hJS (isSectionAtEachTime_iteratedTimeDeriv hJS hg 0) t) = _
      congr 1
      exact Subtype.ext (chartIndicator_coe_eq f t)
    rw [← e]
    exact hc

instance instFactContDiffFamilyBilinearAndSection
    [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ChartJetNormBound] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties] :
    Fact ContDiffFamilyBilinearAndSection := ⟨contDiffFamilyBilinearAndSection⟩

end MonopoleEquations
