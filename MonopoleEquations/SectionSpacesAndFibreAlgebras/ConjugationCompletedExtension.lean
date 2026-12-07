import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (hE S σ S σ k k).2.2.1

theorem inclusion_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  ((hE S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem extend_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (Pm : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k Pm) (u : S) : σ.continuousExtension σ' j k Pm (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (Pm u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 Pm h u

theorem eq_of_continuous_of_eq_on_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (f g : σ.CompletedLevel k → Z) (hf : Continuous f) (hg : Continuous g) (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) (x : σ.CompletedLevel k) :
    f x = g x :=
  congrFun ((denseRange_toCompletedLevel hE σ k).equalizer hf hg (funext h)) x

theorem exists_involutive_extension (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (C : S →ₗ[ℝ] S) (hb : σ.IsBoundedLinear σ k k C)
    (hC : ∀ u, C (C u) = u) :
    ∃ a : σ.CompletedLevel k ≃L[ℝ] σ.CompletedLevel k, (∀ u, a (σ.toCompletedLevel k u) = σ.toCompletedLevel k (C u)) ∧ ∀ x, a (a x) = x := by
  have h : ∀ x, σ.continuousExtension σ k k C (σ.continuousExtension σ k k C x) = x :=
    eq_of_continuous_of_eq_on_toCompletedLevel hE σ k _ id ((σ.continuousExtension σ k k C).continuous.comp (σ.continuousExtension σ k k C).continuous) continuous_id
      (fun u => by rw [extend_toCompletedLevel hE _ _ _ _ _ hb, extend_toCompletedLevel hE _ _ _ _ _ hb, hC]; rfl)
  exact ⟨ContinuousLinearEquiv.equivOfInverse (σ.continuousExtension σ k k C) (σ.continuousExtension σ k k C) h h,
    fun u => extend_toCompletedLevel hE _ _ _ _ _ hb u, h⟩
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}
  (hE : ContinuousExtensionProperties) (hVal : LevelCompletionExtendsSmoothData) (hPre : LevelCompletionGlobalAxioms) (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ)
  (CX : SX →ₗ[ℝ] SX) (u₀ : SX) (CY : SY →ₗ[ℝ] SY) (CL : SL →ₗ[ℝ] SL)
  (a : 𝒮.configScale.CompletedLevel (7 + 1) ≃L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1)) (ha : ∀ u, a (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) (CX u))
  (b : 𝒮.equationScale.CompletedLevel 7 ≃L[ℝ] 𝒮.equationScale.CompletedLevel 7) (hb : ∀ u, b (𝒮.equationScale.toCompletedLevel 7 u) = 𝒮.equationScale.toCompletedLevel 7 (CY u))
  (c : 𝒮.infinitesimalScale.CompletedLevel 7 ≃L[ℝ] 𝒮.infinitesimalScale.CompletedLevel 7) (hc : ∀ u, c (𝒮.infinitesimalScale.toCompletedLevel 7 u) = 𝒮.infinitesimalScale.toCompletedLevel 7 (CL u))

include hE hVal hPre hV hR ha hb in
theorem fieldEquation_affine_conj (h : ∀ u, 𝒮.equation t (CX u + u₀) = CY (𝒮.equation t u)) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    𝒢.fieldEquation t (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀) = b (𝒢.fieldEquation t x) := by
  have hv := (hVal _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.2.2.2 t
  have hp := hPre _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have cF : Continuous (𝒢.fieldEquation t) := hp.contDiff_fieldEquation.continuous.comp (continuous_const.prodMk continuous_id)
  refine eq_of_continuous_of_eq_on_toCompletedLevel hE 𝒮.configScale (7 + 1) (fun x => 𝒢.fieldEquation t (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀)) (fun x => b (𝒢.fieldEquation t x))
    (cF.comp (a.continuous.add continuous_const)) (b.continuous.comp cF) (fun u => ?_) x
  rw [ha, ← map_add, (hv _).1, (hv _).1, hb, h]

include hE hVal hPre hV hR ha hc in
theorem gaugeFixing_affine_conj (h : ∀ u v, 𝒮.sliceOperator t (CX u + u₀) (CX v) = CL (𝒮.sliceOperator t u v)) (x v : 𝒮.configScale.CompletedLevel (7 + 1)) :
    𝒢.gaugeFixing t (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀) (a v) = c (𝒢.gaugeFixing t x v) := by
  have hv := (hVal _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.2.2.2 t
  have hp := hPre _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have cF : Continuous (𝒢.gaugeFixing t) := hp.contDiff_gaugeFixing.continuous.comp (continuous_const.prodMk continuous_id)
  refine eq_of_continuous_of_eq_on_toCompletedLevel hE 𝒮.configScale (7 + 1) (fun x => 𝒢.gaugeFixing t (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀) (a v)) (fun x => c (𝒢.gaugeFixing t x v))
    ((cF.comp (a.continuous.add continuous_const)).clm_apply continuous_const)
    (c.continuous.comp (cF.clm_apply continuous_const)) (fun u => ?_) x
  refine eq_of_continuous_of_eq_on_toCompletedLevel hE 𝒮.configScale (7 + 1) (fun v => 𝒢.gaugeFixing t (a (𝒮.configScale.toCompletedLevel (7 + 1) u) + 𝒮.configScale.toCompletedLevel (7 + 1) u₀) (a v))
    (fun v => c (𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) v)) ((ContinuousLinearMap.continuous _).comp a.continuous)
    (c.continuous.comp (ContinuousLinearMap.continuous _)) (fun w => ?_) v
  rw [ha, ha, ← map_add, (hv _).2.2.2.2.2.2, (hv _).2.2.2.2.2.2, extend_toCompletedLevel hE _ _ _ _ _ (hv _).2.2.2.1,
    extend_toCompletedLevel hE _ _ _ _ _ (hv _).2.2.2.1, hc, h]

include hE hVal hPre hV hR ha hb in
theorem exists_action_affine_conj (hPr : LevelCompletionIsProperAction)
    (h : ∀ g ∈ 𝒮.gaugeGroup, ∃ g' ∈ 𝒮.gaugeGroup, (∀ u, 𝒮.gaugeAction t g' (CX u + u₀) = CX (𝒮.gaugeAction t g u) + u₀) ∧
      ∀ y, 𝒮.equationRep g' (CY y) = CY (𝒮.equationRep g y)) (γ : G) :
    ∃ γ₂, (∀ x, 𝒢.action t γ₂ (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀) = a (𝒢.action t γ x) + 𝒮.configScale.toCompletedLevel (7 + 1) u₀) ∧
      ∀ y, 𝒢.equationAction γ₂ (b y) = b (𝒢.equationAction γ y) := by
  have hv := hVal _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hp := hPre _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hpr := hPr _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have cA : ∀ g, Continuous (𝒢.action t g) := fun g => by
    have : 𝒢.action t g = fun x => 𝒢.configurationAction g x + 𝒢.action t g 0 := funext fun x => by
      have := hp.action_sub t g x 0
      rw [sub_zero] at this
      rw [← this, sub_add_cancel]
    rw [this]; exact (𝒢.configurationAction g).continuous.add continuous_const
  have hmem : val γ ∈ closure (𝒮.algebraScale.toCompletedLevel (7 + 2) '' 𝒮.gaugeGroup) := hR.range_eq_closure ▸ ⟨γ, rfl⟩
  obtain ⟨w, hw, hwl⟩ := mem_closure_iff_seq_limit.1 hmem
  choose g hg hgw using hw
  choose g' hg' h1 h2 using fun n => h (g n) (hg n)
  choose δ hδ using fun n => hv.1 (g n) (hg n)
  choose δ' hδ' using fun n => hv.1 (g' n) (hg' n)
  have hval : Tendsto (fun n => val (δ n)) atTop (𝓝 (val γ)) := by
    have : (fun n => val (δ n)) = w := funext fun n => (hδ n).trans (hgw n)
    rw [this]; exact hwl
  have e1 : ∀ n x, 𝒢.action t (δ' n) (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀) = a (𝒢.action t (δ n) x) + 𝒮.configScale.toCompletedLevel (7 + 1) u₀ :=
    fun n => eq_of_continuous_of_eq_on_toCompletedLevel hE 𝒮.configScale (7 + 1) _ _ ((cA _).comp (a.continuous.add continuous_const))
      ((a.continuous.comp (cA _)).add continuous_const) fun u => by
        rw [ha, ← map_add, (hv.2.1 _ _ (hδ' n)).2.1, (hv.2.1 _ _ (hδ n)).2.1, ha, ← map_add, h1]
  have e2 : ∀ n y, 𝒢.equationAction (δ' n) (b y) = b (𝒢.equationAction (δ n) y) :=
    fun n => eq_of_continuous_of_eq_on_toCompletedLevel hE 𝒮.equationScale 7 _ _ ((𝒢.equationAction _).continuous.comp b.continuous)
      (b.continuous.comp (𝒢.equationAction _).continuous) fun u => by
        have bd := (hV.equationRep_isTameBilinear (7 + 2) 7 (by norm_num) (by norm_num)).1
        have ex := ((hE _ 𝒮.algebraScale _ 𝒮.equationScale (7 + 2) 7).2.2.2.2.2.2.2.2.2.2.2 _ 𝒮.equationScale 7).2.1 _ bd
        rw [hb, hR.equationAction_eq, hR.equationAction_eq, hδ, hδ', ex, ex, hb, h2]
  have l1 : ∀ x, Tendsto (fun n => 𝒢.action t (δ n) x) atTop (𝓝 (𝒢.action t γ x)) := fun x => by
    simp only [hR.action_eq, hR.configurationAction_eq]
    have cc : Continuous fun h : 𝒮.algebraScale.CompletedLevel (7 + 2) =>
        𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep h x +
        𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling (𝒮.algebraScale.continuousExtension 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t) h) h :=
      ((ContinuousLinearMap.continuous _).clm_apply continuous_const).add
        (((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)).clm_apply continuous_id)
    exact (cc.tendsto _).comp hval
  have l2 : ∀ y, Tendsto (fun n => 𝒢.equationAction (δ n) y) atTop (𝓝 (𝒢.equationAction γ y)) := fun y => by
    simp only [hR.equationAction_eq]
    have cc : Continuous fun h : 𝒮.algebraScale.CompletedLevel (7 + 2) => 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep h y :=
      (ContinuousLinearMap.continuous _).clm_apply continuous_const
    exact (cc.tendsto _).comp hval
  have l3 : ∀ x, Tendsto (fun n => 𝒢.action t (δ' n) (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀)) atTop
      (𝓝 (a (𝒢.action t γ x) + 𝒮.configScale.toCompletedLevel (7 + 1) u₀)) := fun x => by
    simp only [e1]
    exact ((a.continuous.tendsto _).comp (l1 x)).add_const _
  obtain ⟨φ, g₀, ξ, hφ, hξ, hgξ⟩ := hpr (fun _ => (t, a 0 + 𝒮.configScale.toCompletedLevel (7 + 1) u₀)) δ' _ _
    tendsto_const_nhds (l3 0)
  refine ⟨g₀, fun x => ?_, fun y => ?_⟩
  · refine tendsto_nhds_unique ?_ ((l3 x).comp hφ.tendsto_atTop)
    have c1 : Continuous fun η => 𝒢.action t g₀ (𝒢.action t (𝒢.expMap η) (a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀)) :=
      (cA g₀).comp (hp.contDiff_action_expMap.continuous.comp (f := fun η => (η, t, a x + 𝒮.configScale.toCompletedLevel (7 + 1) u₀))
        (continuous_id.prodMk continuous_const))
    have := (c1.tendsto 0).comp hξ
    rw [hp.expMap_zero, hp.action_one] at this
    convert this using 1
    funext n
    simp only [Function.comp, hgξ, hp.action_mul]
  · have l4 : Tendsto (fun n => 𝒢.equationAction (δ' n) (b y)) atTop (𝓝 (b (𝒢.equationAction γ y))) := by
      simp only [e2]
      exact (b.continuous.tendsto _).comp (l2 y)
    refine tendsto_nhds_unique ?_ (l4.comp hφ.tendsto_atTop)
    have c1 : Continuous fun η => 𝒢.equationAction g₀ ((𝒢.equationAction (𝒢.expMap η) : _ →L[ℝ] _) (b y)) :=
      (𝒢.equationAction g₀).continuous.comp (hp.contDiff_equationAction_expMap.continuous.clm_apply continuous_const)
    have := (c1.tendsto 0).comp hξ
    rw [hp.expMap_zero, map_one] at this
    refine Tendsto.congr (fun n => ?_) this
    simp only [Function.comp, hgξ, map_mul]
    rfl
end

end RealStructureConjugation
end MonopoleEquations
