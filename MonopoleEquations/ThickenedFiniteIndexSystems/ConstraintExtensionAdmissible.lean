import MonopoleEquations.ThickenedFiniteIndexSystems.PerturbAndAugmentAdmissible
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
open PerturbAndAugmentIndex

theorem constraintExtensionIsAdmissible [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] : ConstraintExtensionIsAdmissible := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV q σ κ O hO hσ hκ hκi
  refine ⟨perturbAndAugment_isAdmissible 𝒢 σ κ O hV hO hσ hκ hκi, perturbAndAugment_admitsCutoffPerturbation 𝒢 σ κ O, perturbAndAugment_invariantOrientation 𝒢 σ κ O hV hO hσ hκ,
    fun z hz => (perturbAndAugment_isFiniteIndex_index_sub 𝒢 σ κ O hV hO hσ hκ hz).2.1, ?_⟩
  intro Λ H _ _ _ _ _ _ T r E hT hsub hE
  exact augment_isAdmissible 𝒢 σ κ O T r E hT hsub hE

instance instFactConstraintExtensionIsAdmissible [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] :
    Fact ConstraintExtensionIsAdmissible := ⟨constraintExtensionIsAdmissible⟩

end MonopoleEquations
