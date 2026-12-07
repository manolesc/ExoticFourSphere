import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedRepresentations
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedRepresentations

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

theorem action_eq_completedAction (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (g : G) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.action t g x = completedAction 𝒮 k t (val g) x := by
  rw [hR.action_eq, hR.configurationAction_eq]; rfl

theorem mem_closure_gaugeGroup (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (g : G) : val g ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) :=
  hR.range_eq_closure ▸ mem_range_self g

theorem continuous_completedConfigRep : Continuous (completedConfigRep 𝒮 k) := by unfold completedConfigRep; exact ContinuousLinearMap.continuous _
theorem continuous_completedInfinitesimalRep : Continuous (completedInfinitesimalRep 𝒮 k) := by unfold completedInfinitesimalRep; exact ContinuousLinearMap.continuous _

theorem continuous_fieldEquation (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) : Continuous (𝒢.fieldEquation t) := by
  rw [show 𝒢.fieldEquation t = _ from funext (hR.fieldEquation_eq t)]
  exact (continuous_const.add (ContinuousLinearMap.continuous _)).add
    ((ContinuousLinearMap.continuous _).clm_apply continuous_id)

theorem continuous_gaugeFixing_uncurry (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) :
    Continuous fun p : 𝒮.configScale.CompletedLevel (k + 1) × 𝒮.configScale.CompletedLevel (k + 1) => 𝒢.gaugeFixing t p.1 p.2 := by
  have h : (fun x => 𝒢.gaugeFixing t x) = _ := funext (hR.gaugeFixing_eq t)
  show Continuous fun p : 𝒮.configScale.CompletedLevel (k + 1) × 𝒮.configScale.CompletedLevel (k + 1) => (fun x => 𝒢.gaugeFixing t x) p.1 p.2
  rw [h]
  exact ((continuous_const.add (ContinuousLinearMap.continuous _)).comp continuous_fst).clm_apply
    continuous_snd

variable (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (hv : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val)
include hE hV hv hk hR

theorem continuous_infinitesimalAction_uncurry (t : ℝ) : Continuous fun p : 𝒮.configScale.CompletedLevel (k + 1) × 𝒮.infinitesimalScale.CompletedLevel (k + 2) => 𝒢.infinitesimalAction t p.1 p.2 := by
  obtain ⟨-, -, hd, -⟩ := hV SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR
  rw [show (fun p : 𝒮.configScale.CompletedLevel (k + 1) × 𝒮.infinitesimalScale.CompletedLevel (k + 2) => 𝒢.infinitesimalAction t p.1 p.2) = _ from
    funext fun p => hd t p.1 p.2]
  exact (((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
    continuous_snd)).clm_apply continuous_fst).add ((ContinuousLinearMap.continuous _).comp continuous_snd)

theorem completedAction_toCompletedLevel (t : ℝ) {g : SA} (hg : g ∈ 𝒮.gaugeGroup) (u : SX) :
    completedAction 𝒮 k t (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction t g u) := by
  obtain ⟨h1, h2, -⟩ := hV SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR
  obtain ⟨γ, hγ⟩ := h1 g hg
  rw [← hγ, ← action_eq_completedAction hR]
  exact (h2 g γ hγ).2.1 t u

theorem fieldEquation_toCompletedLevel (t : ℝ) (u : SX) : 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u) :=
  ((hV SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR).2.2.2.2 t u).1

theorem infinitesimalAction_toCompletedLevel (t : ℝ) (u : SX) (η : SL) :
    𝒢.infinitesimalAction t (𝒮.configScale.toCompletedLevel (k + 1) u) (𝒮.infinitesimalScale.toCompletedLevel (k + 2) η) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.infinitesimalAction t u η) := by
  obtain ⟨-, hb, -, -, hdι, -, -⟩ := (hV SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR).2.2.2.2 t u
  rw [hdι]; exact continuousExtension_toCompletedLevel hE _ _ hb η

theorem gaugeFixing_toCompletedLevel (t : ℝ) (u v : SX) :
    𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) u) (𝒮.configScale.toCompletedLevel (k + 1) v) = 𝒮.infinitesimalScale.toCompletedLevel k (𝒮.sliceOperator t u v) := by
  obtain ⟨-, -, -, hb, -, -, hδι⟩ := (hV SX SY SL SA ST 𝒮 hv k hk J G 𝒢 val hR).2.2.2.2 t u
  rw [hδι]; exact continuousExtension_toCompletedLevel hE _ _ hb v

omit hV hR in
theorem completedMul_toCompletedLevel (g h : SA) : completedMul 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.algebraScale.toCompletedLevel (k + 2) h) = 𝒮.algebraScale.toCompletedLevel (k + 2) (𝒮.mul g h) :=
  bilinearExtension_toCompletedLevel hE _ _ _ (isBoundedBilinear_mul hv hk) g h
omit hV hR in
theorem completedConfigRep_toCompletedLevel (g : SA) (v : SX) : completedConfigRep 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.configScale.toCompletedLevel (k + 1) v) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.configRep g v) :=
  bilinearExtension_toCompletedLevel hE _ _ _ (isBoundedBilinear_configRep hv hk) g v
omit hV hR in
theorem completedInfinitesimalRep_toCompletedLevel (g : SA) (ξ : SL) : completedInfinitesimalRep 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.infinitesimalScale.toCompletedLevel (k + 2) ξ) = 𝒮.infinitesimalScale.toCompletedLevel (k + 2) (𝒮.infinitesimalGaugeRep g ξ) :=
  bilinearExtension_toCompletedLevel hE _ _ _ (isBoundedBilinear_infinitesimalGaugeRep_algebraLevel hv hk) g ξ

theorem completedAction_completedMul_of_mem_closure (t : ℝ) : ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ a' ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup),
    ∀ x, completedAction 𝒮 k t (completedMul 𝒮 k a a') x = completedAction 𝒮 k t a (completedAction 𝒮 k t a' x) := by
  intro a ha a' ha'
  have key := eq_of_mem_closure_of_denseRange (fun p : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.algebraScale.CompletedLevel (k + 2) => fun x => completedAction 𝒮 k t (completedMul 𝒮 k p.1 p.2) x)
    (fun p x => completedAction 𝒮 k t p.1 (completedAction 𝒮 k t p.2 x))
    ((continuous_completedAction 𝒮 k t).comp (((continuous_completedMul 𝒮 k).comp continuous_fst).prodMk continuous_snd))
    ((continuous_completedAction 𝒮 k t).comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_completedAction 𝒮 k t).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
    ((𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) ×ˢ (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)) (𝒮.configScale.toCompletedLevel (k + 1)) (denseRange_toCompletedLevel hE _ _) (by
      rintro ⟨a1, a2⟩ ⟨⟨g, hg, rfl⟩, ⟨h, hh, rfl⟩⟩ u
      rw [completedMul_toCompletedLevel hE hv hk, completedAction_toCompletedLevel hE hV hv hk hR t (hv.mul_mem g hg h hh), completedAction_toCompletedLevel hE hV hv hk hR t hh,
        completedAction_toCompletedLevel hE hV hv hk hR t hg, hv.action_mul t g hg h hh u])
  exact key (a, a') (by rw [closure_prod_eq]; exact ⟨ha, ha'⟩)

theorem fieldEquation_completedAction_of_mem_closure (t : ℝ) : ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ x,
    𝒢.fieldEquation t (completedAction 𝒮 k t a x) = 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep a (𝒢.fieldEquation t x) :=
  eq_of_mem_closure_of_denseRange (fun a x => 𝒢.fieldEquation t (completedAction 𝒮 k t a x)) (fun a x => 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep a (𝒢.fieldEquation t x))
    ((continuous_fieldEquation hR t).comp (continuous_completedAction 𝒮 k t))
    (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply ((continuous_fieldEquation hR t).comp continuous_snd))
    _ (𝒮.configScale.toCompletedLevel (k + 1)) (denseRange_toCompletedLevel hE _ _) (by
      rintro _ ⟨g, hg, rfl⟩ u
      rw [completedAction_toCompletedLevel hE hV hv hk hR t hg, fieldEquation_toCompletedLevel hE hV hv hk hR, fieldEquation_toCompletedLevel hE hV hv hk hR, hv.equation_equivariant t g hg u,
        bilinearExtension_toCompletedLevel hE _ _ _ (isBoundedBilinear_equationRep hv hk)])

theorem gaugeFixing_completedAction_of_mem_closure (t : ℝ) : ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ p : 𝒮.configScale.CompletedLevel (k + 1) × 𝒮.configScale.CompletedLevel (k + 1),
    𝒢.gaugeFixing t (completedAction 𝒮 k t a p.1) (completedConfigRep 𝒮 k a p.2) = 𝒮.algebraScale.bilinearExtension 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep a (𝒢.gaugeFixing t p.1 p.2) :=
  eq_of_mem_closure_of_denseRange (fun a p => 𝒢.gaugeFixing t (completedAction 𝒮 k t a p.1) (completedConfigRep 𝒮 k a p.2))
    (fun a p => 𝒮.algebraScale.bilinearExtension 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep a (𝒢.gaugeFixing t p.1 p.2))
    ((continuous_gaugeFixing_uncurry hR t).comp (((continuous_completedAction 𝒮 k t).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_completedConfigRep.comp continuous_fst).clm_apply (continuous_snd.comp continuous_snd))))
    (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply ((continuous_gaugeFixing_uncurry hR t).comp continuous_snd))
    _ (Prod.map (𝒮.configScale.toCompletedLevel (k + 1)) (𝒮.configScale.toCompletedLevel (k + 1))) ((denseRange_toCompletedLevel hE _ _).prodMap (denseRange_toCompletedLevel hE _ _)) (by
      rintro _ ⟨g, hg, rfl⟩ ⟨u, v⟩
      simp only [Prod.map]
      rw [completedAction_toCompletedLevel hE hV hv hk hR t hg, completedConfigRep_toCompletedLevel hE hv hk, gaugeFixing_toCompletedLevel hE hV hv hk hR, gaugeFixing_toCompletedLevel hE hV hv hk hR,
        hv.gaugeFixing_equivariant t g hg u v, bilinearExtension_toCompletedLevel hE _ _ _ (isBoundedBilinear_infinitesimalGaugeRep hv hk)])
end
end CompletedRepresentations
end MonopoleEquations
