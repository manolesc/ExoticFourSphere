import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreMapLevelNormEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ContinuousExtensionDenseRange
open scoped Topology
noncomputable section
namespace MonopoleEquations
open SuperpositionOperatorContinuity

theorem smoothCompositionContinuous [Fact SmoothCompositionNormBound] [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ContinuousExtensionProperties] : SmoothCompositionContinuous := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ W' _ _ _ κ' hκ' σ σ' hσ hσ' n hn
  refine ⟨exists_smoothSection_comp_fibreMap hn, fun m hm => ?_⟩
  have hE : ContinuousExtensionProperties := Fact.out
  have hn1 := (hE _ σ _ σ m m).1
  have hn2 := (hE _ σ' _ σ' m m).1
  have hd := (hE _ σ _ σ m m).2.2.1
  choose N hN using exists_smoothSection_comp_fibreMap hn
  obtain ⟨f, hf, hfe⟩ := exists_continuous_extension_of_denseRange (Prod.map (id : ℝ → ℝ) (σ.toCompletedLevel m)) (denseRange_id.prodMap hd)
    (fun p => σ'.toCompletedLevel m (N p.1 p.2)) fun R => by
      obtain ⟨C, hC⟩ := exists_levelNorm_sub_le_of_fibreMap Fact.out Fact.out Fact.out hσ hσ' hn hm R
      refine ⟨C, fun s hs0 hs1 a b ha hab => ?_⟩
      rw [dist_eq_norm, ← map_sub, hn2]
      rw [Prod.dist_eq, max_le_iff] at hab
      refine hC s hs0 hs1 a.1 b.1 a.2 b.2 _ _ ((norm_fst_le _).trans ha) ?_ hab.1 ?_ (hN _ _) (hN _ _)
      · rw [← hn1]; exact (norm_snd_le _).trans ha
      · rw [← hn1, map_sub, ← dist_eq_norm]; exact hab.2
  refine ⟨fun t y => f (t, y), hf, fun t u u' hu' => ?_⟩
  rw [smoothSections_ext (u := u') (v := N t u) fun a x hx => by rw [hu' a x hx, hN t u a x hx]]
  exact hfe (t, u)

instance instFactSuperpositionContinuous
    [Fact SmoothCompositionNormBound] [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ContinuousExtensionProperties] : Fact SmoothCompositionContinuous := ⟨smoothCompositionContinuous⟩

end MonopoleEquations
