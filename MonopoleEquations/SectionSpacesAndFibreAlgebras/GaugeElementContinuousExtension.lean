import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeActionFormula
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeActionRealization
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]

theorem exists_gaugeElement_commute_continuousExtension (hE : ContinuousExtensionProperties) {𝒮 𝒮' : ScaledGaugeSystem SX SY SL SA ST} (hV : 𝒮.IsAdmissible) (hV' : 𝒮'.IsAdmissible)
    {J J' : Set ℝ} {G G' : Type} [Group G] [Group G']
    {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G}
    {𝒢' : ParametrizedGaugeSystem (𝒮'.configScale.CompletedLevel (7 + 1)) (𝒮'.equationScale.CompletedLevel 7) (𝒮'.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮'.infinitesimalScale.CompletedLevel 7) G'}
    {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)} {val' : G' → 𝒮'.algebraScale.CompletedLevel (7 + 2)}
    (real : 𝒮.IsLevelCompletion 7 J 𝒢 val) (real' : 𝒮'.IsLevelCompletion 7 J' 𝒢' val') (t t' : ℝ) (u₀ : SX)
    (hBA : 𝒮.algebraScale.IsBoundedLinear 𝒮'.algebraScale (7 + 2) (7 + 2) LinearMap.id)
    (hBX : 𝒮.configScale.IsBoundedLinear 𝒮'.configScale (7 + 1) (7 + 1) LinearMap.id)
    (hBY : 𝒮.equationScale.IsBoundedLinear 𝒮'.equationScale 7 7 LinearMap.id)
    (hGs : ∀ g ∈ 𝒮.gaugeGroup, g ∈ 𝒮'.gaugeGroup) (hρY : ∀ g y, 𝒮'.equationRep g y = 𝒮.equationRep g y)
    (hact : ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮'.gaugeAction t' g (u + u₀) = 𝒮.gaugeAction t g u + u₀) (γ : G) : ∃ γ',
    val' γ' = 𝒮.algebraScale.continuousExtension 𝒮'.algebraScale (7 + 2) (7 + 2) LinearMap.id (val γ) ∧
    (∀ x, 𝒢'.action t' γ' (𝒮.configScale.continuousExtension 𝒮'.configScale (7 + 1) (7 + 1) LinearMap.id x + 𝒮'.configScale.toCompletedLevel (7 + 1) u₀) =
      𝒮.configScale.continuousExtension 𝒮'.configScale (7 + 1) (7 + 1) LinearMap.id (𝒢.action t γ x) + 𝒮'.configScale.toCompletedLevel (7 + 1) u₀) ∧
    ∀ y, 𝒢'.equationAction γ' (𝒮.equationScale.continuousExtension 𝒮'.equationScale 7 7 LinearMap.id y) = 𝒮.equationScale.continuousExtension 𝒮'.equationScale 7 7 LinearMap.id (𝒢.equationAction γ y) := by
  set EA := 𝒮.algebraScale.continuousExtension 𝒮'.algebraScale (7 + 2) (7 + 2) LinearMap.id
  set EX := 𝒮.configScale.continuousExtension 𝒮'.configScale (7 + 1) (7 + 1) LinearMap.id
  set EY := 𝒮.equationScale.continuousExtension 𝒮'.equationScale 7 7 LinearMap.id
  have hEA : ∀ g, EA (𝒮.algebraScale.toCompletedLevel (7 + 2) g) = 𝒮'.algebraScale.toCompletedLevel (7 + 2) g := fun g => continuousExtension_toCompletedLevel hE hBA g
  have hEX : ∀ u, EX (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮'.configScale.toCompletedLevel (7 + 1) u := fun u => continuousExtension_toCompletedLevel hE hBX u
  have hEY : ∀ y, EY (𝒮.equationScale.toCompletedLevel 7 y) = 𝒮'.equationScale.toCompletedLevel 7 y := fun y => continuousExtension_toCompletedLevel hE hBY y
  have hv : val γ ∈ closure (𝒮.algebraScale.toCompletedLevel (7 + 2) '' 𝒮.gaugeGroup) := real.range_eq_closure ▸ mem_range_self γ
  have hv' : EA (val γ) ∈ closure (𝒮'.algebraScale.toCompletedLevel (7 + 2) '' 𝒮'.gaugeGroup) :=
    map_mem_closure EA.continuous hv (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, hGs g hg, (hEA g).symm⟩)
  rw [← real'.range_eq_closure] at hv'
  obtain ⟨γ', hγ'⟩ := hv'
  refine ⟨γ', hγ', fun x => ?_, fun y => ?_⟩
  · rw [action_eq_gaugeActionFormula real', action_eq_gaugeActionFormula real, hγ']
    have c1 : Continuous fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) =>
        gaugeActionFormula 𝒮' t' (EA p.1) (EX p.2 + 𝒮'.configScale.toCompletedLevel (7 + 1) u₀) :=
      (continuous_gaugeActionFormula 𝒮' t').comp ((EA.continuous.comp continuous_fst).prodMk
        ((EX.continuous.comp continuous_snd).add continuous_const))
    have c2 : Continuous fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) =>
        EX (gaugeActionFormula 𝒮 t p.1 p.2) + 𝒮'.configScale.toCompletedLevel (7 + 1) u₀ :=
      (EX.continuous.comp (continuous_gaugeActionFormula 𝒮 t)).add continuous_const
    refine eq_on_closure_prod_of_denseRange c1 c2 (denseRange_toCompletedLevel hE 𝒮.configScale (7 + 1)) ?_ (val γ) hv x
    rintro _ ⟨g, hg, rfl⟩ u
    show gaugeActionFormula 𝒮' t' (EA (𝒮.algebraScale.toCompletedLevel (7 + 2) g)) (EX (𝒮.configScale.toCompletedLevel (7 + 1) u) + 𝒮'.configScale.toCompletedLevel (7 + 1) u₀) =
      EX (gaugeActionFormula 𝒮 t (𝒮.algebraScale.toCompletedLevel (7 + 2) g) (𝒮.configScale.toCompletedLevel (7 + 1) u)) + 𝒮'.configScale.toCompletedLevel (7 + 1) u₀
    rw [hEA, hEX, ← map_add, gaugeActionFormula_toCompletedLevel hE hV', hact g hg, gaugeActionFormula_toCompletedLevel hE hV, hEX, map_add]
  · rw [real'.equationAction_eq, real.equationAction_eq, hγ']
    have c1 : Continuous fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.equationScale.CompletedLevel 7 =>
        𝒮'.algebraScale.bilinearExtension 𝒮'.equationScale 𝒮'.equationScale (7 + 2) 7 7 𝒮'.equationRep (EA p.1) (EY p.2) :=
      ((𝒮'.algebraScale.bilinearExtension 𝒮'.equationScale 𝒮'.equationScale (7 + 2) 7 7 𝒮'.equationRep).continuous.comp
        (EA.continuous.comp continuous_fst)).clm_apply (EY.continuous.comp continuous_snd)
    have c2 : Continuous fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.equationScale.CompletedLevel 7 =>
        EY (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep p.1 p.2) :=
      EY.continuous.comp (((𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep).continuous.comp
        continuous_fst).clm_apply continuous_snd)
    have hall : val γ ∈ closure (range (𝒮.algebraScale.toCompletedLevel (7 + 2))) := by
      rw [(denseRange_toCompletedLevel hE 𝒮.algebraScale (7 + 2)).closure_range]; exact mem_univ _
    refine eq_on_closure_prod_of_denseRange c1 c2 (denseRange_toCompletedLevel hE 𝒮.equationScale 7) ?_ (val γ) hall y
    rintro _ ⟨g, rfl⟩ v
    show 𝒮'.algebraScale.bilinearExtension 𝒮'.equationScale 𝒮'.equationScale (7 + 2) 7 7 𝒮'.equationRep (EA (𝒮.algebraScale.toCompletedLevel (7 + 2) g)) (EY (𝒮.equationScale.toCompletedLevel 7 v)) =
      EY (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep (𝒮.algebraScale.toCompletedLevel (7 + 2) g) (𝒮.equationScale.toCompletedLevel 7 v))
    rw [hEA, hEY, bilinearExtension_toCompletedLevel hE (hV'.equationRep_isTameBilinear (7 + 2) 7 (by norm_num) (by norm_num)).1,
      bilinearExtension_toCompletedLevel hE (hV.equationRep_isTameBilinear (7 + 2) 7 (by norm_num) (by norm_num)).1, hEY, hρY]

end GaugeActionRealization
end MonopoleEquations
