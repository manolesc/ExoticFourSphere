import MonopoleEquations.ThickenedFiniteIndexSystems.RealizationExponentialSmoothness
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningInnerProduct
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open ThickeningRealizationConditions

theorem thickeningCompletion_isAdmissible [Fact ThickeningCompletionFiniteIndexProperties] [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexStability] [Fact ScaledSystemAdmissible] :
    ThickeningCompletionIsAdmissible := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h𝒮 k hk J G _ 𝒢 val hR SW SP _ _ _ _ N Θ hΘ O₀ ε r T hT
    hJ hO hε
  have hE : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  have hS : IndexStability := Fact.out
  have hV : 𝒢.IsAdmissible := ((Fact.out : ScaledSystemAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR).2 hJ
  obtain ⟨hcP, hcev, hcip, hfred, hcpt, heq⟩ :=
    (Fact.out : ThickeningCompletionFiniteIndexProperties) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have hPc : Continuous fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => T.kernelOperator z.1 z.2 := hcP.continuous
  have hSopen : IsOpen {z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) | Function.Surjective (T.kernelOperator z.1 z.2) ∧
      Module.finrank ℝ (T.kernelOperator z.1 z.2).ker = r} := by
    rw [isOpen_iff_mem_nhds]
    rintro z₀ ⟨hs₀, hr₀⟩
    have hsu := isOpen_setOf_surjective_of_finiteDimensional_ker (fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => T.kernelOperator z.1 z.2) hPc (fun z => (hfred z.1 z.2).1.finiteDimensional_ker)
    have h1 : ∀ᶠ z in 𝓝 z₀, Function.Surjective (T.kernelOperator z.1 z.2) := hsu.mem_nhds hs₀
    have h2 : ∀ᶠ z in 𝓝 z₀, index (T.kernelOperator z.1 z.2) = index (T.kernelOperator z₀.1 z₀.2) :=
      (hPc.tendsto z₀).eventually
        (((hS _ _ (T.kernelOperator z₀.1 z₀.2) (hfred z₀.1 z₀.2).1).1).mono fun _ h => h.2)
    filter_upwards [h1, h2] with z hz1 hz2
    refine ⟨hz1, ?_⟩
    have e1 := index_eq_finrank_ker_of_surjective _ hz1
    have e2 := index_eq_finrank_ker_of_surjective _ hs₀
    have : (Module.finrank ℝ (T.kernelOperator z.1 z.2).ker : ℤ) = Module.finrank ℝ (T.kernelOperator z₀.1 z₀.2).ker := by
      rw [← e1, ← e2, hz2]
    rw [← hr₀]
    exact_mod_cast this
  exact
  { radius_pos := by rw [hT.radius_eq]; exact hε
    isOpen_domain := by
      rw [hT.domain_eq]
      have : {z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) | z ∈ O₀ ∧ z ∈ 𝒢.domain ∧ Function.Surjective (T.kernelOperator z.1 z.2) ∧
          Module.finrank ℝ (T.kernelOperator z.1 z.2).ker = r} = O₀ ∩ (𝒢.domain ∩ {z | Function.Surjective (T.kernelOperator z.1 z.2) ∧
          Module.finrank ℝ (T.kernelOperator z.1 z.2).ker = r}) := rfl
      rw [this]
      exact hO.1.inter (hV.isOpen_domain.inter hSopen)
    domain_subset := by
      intro z hz
      rw [hT.domain_eq] at hz
      exact hz.2.1
    action_mem_domain := by
      intro t x g h
      rw [hT.domain_eq] at h ⊢
      obtain ⟨h0, hΩ, hs, hr'⟩ := h
      have hs' : Function.Surjective (T.kernelOperator t (𝒢.action t g x)) := by
        intro y
        obtain ⟨ξ, hξ⟩ := hs ((T.targetAction g).symm y)
        refine ⟨T.extensionAction g ξ, ?_⟩
        rw [(heq t x g ξ).1, hξ]
        exact (T.targetAction g).apply_symm_apply y
      refine ⟨hO.2 t x g h0, hV.act_mem_domain t x g hΩ, hs', ?_⟩
      have e1 := index_eq_finrank_ker_of_surjective _ hs'
      have e2 := index_eq_finrank_ker_of_surjective _ hs
      have : (Module.finrank ℝ (T.kernelOperator t (𝒢.action t g x)).ker : ℤ) = Module.finrank ℝ (T.kernelOperator t x).ker := by
        rw [← e1, ← e2, (hfred t _).2, (hfred t x).2]
      show Module.finrank ℝ (T.kernelOperator t (𝒢.action t g x)).ker = r
      rw [← hr']
      exact_mod_cast this
    actions_eq_one_of_actsTrivially := fun g hg => ⟨extensionAction_eq_one_of_actsTrivially hE hI h𝒮 hk hΘ hR hT g hg, targetAction_eq_one_of_actsTrivially hE h𝒮 hk hΘ hR hT g hg⟩
    contDiff_extensionAction_expMap := contDiff_extensionAction_comp_expMap hR hT
    contDiff_targetAction_expMap := contDiff_targetAction_comp_expMap hR hT
    contDiffOn_kernelOperator := hcP.contDiffOn
    contDiffOn_perturbation := hcev.contDiffOn
    contDiff_innerProduct := hcip
    innerProduct_comm := innerProduct_comm hE hΘ hT
    innerProduct_self_pos := innerProduct_self_pos hE hI hΘ hT
    innerProduct_map_action := fun t g ξ η => (heq t 0 g ξ).2.2 η
    kernelOperator_equivariant := fun t x g ξ _ => (heq t x g ξ).1
    perturbation_equivariant := fun t x g ξ _ => (heq t x g ξ).2.1
    surjective_kernelOperator_and_finrank_ker := fun t x h => by
      rw [hT.domain_eq] at h
      exact ⟨h.2.2.1, (hfred t x).1.finiteDimensional_ker, h.2.2.2⟩
    isFiniteRankLimit_perturbation_and_fderiv := fun t x ξ _ => hcpt t x ξ }

instance instFactThickeningCompletionAdmissible
    [Fact ThickeningCompletionFiniteIndexProperties] [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexStability] [Fact ScaledSystemAdmissible] : Fact ThickeningCompletionIsAdmissible :=
  ⟨thickeningCompletion_isAdmissible⟩

end MonopoleEquations
