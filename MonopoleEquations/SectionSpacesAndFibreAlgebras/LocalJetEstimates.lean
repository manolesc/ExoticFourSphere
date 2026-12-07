import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormBilinearEstimates
noncomputable section
namespace MonopoleEquations

theorem localJetEstimates_holds : LocalJetEstimates := by
  intro W _ _ _ W' _ _ _ W'' _ _ _ K U k hK hU hKU
  exact ⟨JetNormCalculus.exists_jetNormSq_clm_apply_le k hK hU hKU, JetNormCalculus.exists_jetNormSq_firstOrderOp_le k hK hU hKU,
    JetNormCalculus.exists_jetNormSq_bilinear_le k hK hU hKU,
    fun ψ U' hU' hψ hmap => JetNormCalculus.exists_jetNormSq_comp_le k hK hU hKU ψ U' hU' hψ hmap,
    fun f g hf hg => JetNormCalculus.continuousOn_jetNormSq_and_integralJetNormSq_bounds k hK hU hKU f g hf hg⟩

instance instFactLocalJetEstimates : Fact LocalJetEstimates := ⟨localJetEstimates_holds⟩

end MonopoleEquations
