import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace DeckFoldRelation

lemma eq_of_realFourSpaceToComplexPair_eq {x y : RealFourSpace} (h : realFourSpaceToComplexPair x = realFourSpaceToComplexPair y) : x = y := by
  have h1 := congrArg (fun p => p.1.re) h
  have h2 := congrArg (fun p => p.1.im) h
  have h3 := congrArg (fun p => p.2.re) h
  have h4 := congrArg (fun p => p.2.im) h
  simp only [realFourSpaceToComplexPair] at h1 h2 h3 h4
  ext i; fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma torusLattice_add (g : GluingData) (j k j' k' : ℤ) : g.torusLattice j k + g.torusLattice j' k' = g.torusLattice (j + j') (k + k') := by
  simp only [GluingData.torusLattice]; push_cast; ring

lemma torusLattice_neg (g : GluingData) (j k : ℤ) : g.torusLattice (-j) (-k) = -g.torusLattice j k := by
  simp only [GluingData.torusLattice]; push_cast; ring

lemma torusLattice_zero_zero (g : GluingData) : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]

lemma isDeckRelated_refl (g : GluingData) (x : RealFourSpace) : IsDeckRelated g x x :=
  ⟨0, 0, 0, by rw [torusLattice_zero_zero]; simp⟩

lemma isDeckRelated_symm {g : GluingData} {x x' : RealFourSpace} (h : IsDeckRelated g x x') : IsDeckRelated g x' x := by
  obtain ⟨j, k, m, hm⟩ := h
  refine ⟨-j, -k, -m, ?_⟩
  rw [hm, torusLattice_neg]
  refine Prod.ext ?_ ?_
  · simp only [Int.cast_neg]; ring
  · simp only []; ring

lemma isDeckRelated_trans {g : GluingData} {x x' x'' : RealFourSpace} (h : IsDeckRelated g x x') (h' : IsDeckRelated g x' x'') : IsDeckRelated g x x'' := by
  obtain ⟨j, k, m, hm⟩ := h
  obtain ⟨j', k', m', hm'⟩ := h'
  refine ⟨j + j', k + k', m + m', ?_⟩
  rw [hm', hm, ← torusLattice_add]
  refine Prod.ext ?_ ?_
  · simp only [Int.cast_add]; ring
  · simp only []; ring

lemma areaCoord_injective (g : GluingData) : Function.Injective g.areaCoord := (strictMono_of_deriv_pos g.deriv_areaCoord_pos).injective

lemma isReflection_unique (g : GluingData) {z z' z'' : ℂ} (h1 : g.IsReflection z z') (h2 : g.IsReflection z z'') : z' = z'' := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  apply Complex.ext
  · exact areaCoord_injective g (by rw [h1b, h2b])
  · rw [h1a, h2a]

lemma isReflection_symm {g : GluingData} {z z' : ℂ} (h : g.IsReflection z z') : g.IsReflection z' z := by
  obtain ⟨ha, hb⟩ := h
  exact ⟨ha.symm, by rw [hb, ha]; ring⟩

lemma isFoldRelated_symm {g : GluingData} {x x' : RealFourSpace} (h : IsFoldRelated g x x') : IsFoldRelated g x' x := by
  obtain ⟨ha, hb⟩ := h
  refine ⟨?_, isReflection_symm hb⟩
  rw [ha]; simp

lemma isFoldRelated_unique {g : GluingData} {u x x' : RealFourSpace} (h : IsFoldRelated g u x) (h' : IsFoldRelated g u x') : x = x' := by
  apply eq_of_realFourSpaceToComplexPair_eq
  exact Prod.ext (h.1.trans h'.1.symm) (isReflection_unique g h.2 h'.2)

section
variable {c : ConstantChoice} {C : ℝ} {g : GluingData} {be : ℂ → ℝ}

lemma mem_chartCuspComplement_of_isDeckOrFoldRelated (hr : ChartRelationProperties c C g be) {x x' : RealFourSpace} (h : IsDeckOrFoldRelated g x x') (hx' : x' ∈ chartCuspComplement g) :
    x ∈ chartCuspComplement g := by
  rcases h with hd | ⟨x'', hf, hd⟩
  · exact (hr.2.1 x' hx' x (Or.inl (isDeckRelated_symm hd))).1
  · have h1 : x'' ∈ chartCuspComplement g := (hr.2.1 x' hx' x'' (Or.inl (isDeckRelated_symm hd))).1
    exact (hr.2.1 x'' h1 x (Or.inr ⟨x, isFoldRelated_symm hf, isDeckRelated_refl g x⟩)).1

lemma isDeckOrFoldRelated_of_eqvGen (hr : ChartRelationProperties c C g be) {a b : RealFourSpace} (h : Relation.EqvGen (IsDeckOrFoldRelated g) a b) :
    (a ∈ chartCuspComplement g ↔ b ∈ chartCuspComplement g) ∧ (a ∈ chartCuspComplement g → IsDeckOrFoldRelated g a b) := by
  induction h with
  | rel x y hxy => exact ⟨⟨fun hx => (hr.2.1 x hx y hxy).1, fun hy => mem_chartCuspComplement_of_isDeckOrFoldRelated hr hxy hy⟩, fun _ => hxy⟩
  | refl x => exact ⟨Iff.rfl, fun _ => hr.1 x⟩
  | symm x y _ ih =>
    exact ⟨ih.1.symm, fun hy => (hr.2.1 x (ih.1.2 hy) y (ih.2 (ih.1.2 hy))).2.1⟩
  | trans x y z _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun hx =>
      (hr.2.1 x hx y (ih1.2 hx)).2.2.2.2.2 z (ih2.2 (ih1.1.1 hx))⟩

end
end DeckFoldRelation
end MonopoleEquations.BubbleGluing

namespace MonopoleEquations.BubbleGluing
namespace DeckFoldRelation

theorem frameChangeDerivative_comp {e e' e'' : Frame} {φ φ' : RealFourSpace → RealFourSpace} {y : RealFourSpace}
    (hφ : DifferentiableAt ℝ φ y) (hφ' : DifferentiableAt ℝ φ' (φ y)) (he : (e' (φ y)).IsInvertible) :
    frameChangeDerivative e e'' (φ' ∘ φ) y = frameChangeDerivative e' e'' φ' (φ y) ∘L frameChangeDerivative e e' φ y := by
  obtain ⟨M, hM⟩ := he
  have hid : e' (φ y) ∘L e'.coframe (φ y) = ContinuousLinearMap.id ℝ RealFourSpace := by
    simp only [Frame.coframe, ← hM, ContinuousLinearMap.inverse_equiv]
    ext v; simp
  simp only [frameChangeDerivative, fderiv_comp y hφ' hφ, Function.comp_apply]
  ext v
  have := congrArg (fun L => L ((fderiv ℝ φ y) (e y v))) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this ⊢
  rw [this]

section
variable {c : ConstantChoice} {C : ℝ} {g : GluingData} {be : ℂ → ℝ}

lemma multiplicityLe_two_mul_of_lift (hr : ChartRelationProperties c C g be) (K : BubblingData) (Θ φ φ' : RealFourSpace → RealFourSpace) (D U : Set RealFourSpace)
    (hZ : ∀ ξ ∈ D, φ' ξ ∈ chartCuspComplement g) (hU : ∀ ξ ∈ D, φ' ξ ∈ U) (hΘ : ∀ ξ ∈ D, Θ (φ' ξ) = φ ξ)
    (hdeck : ∀ x ∈ U, ∀ x', IsDeckRelated g x x' → K.DeckRelated (Θ x) (Θ x')) (n : ℕ)
    (hn : MultiplicityLe (Quot.mk K.DeckRelated ∘ φ) D n) : MultiplicityLe (Quot.mk (IsDeckOrFoldRelated g) ∘ φ') D (2 * n) := by
  intro y
  by_cases hS : ∃ ξ₀ ∈ D, Quot.mk (IsDeckOrFoldRelated g) (φ' ξ₀) = y
  swap
  · have : D ∩ (Quot.mk (IsDeckOrFoldRelated g) ∘ φ') ⁻¹' {y} = ∅ := by
      ext ξ; simp only [mem_inter_iff, mem_preimage, Function.comp_apply, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and]
      exact fun hξ h => hS ⟨ξ, hξ, h⟩
    rw [this]; simp
  obtain ⟨ξ₀, hξ₀, hy⟩ := hS
  have key : ∀ ξ ∈ D ∩ (Quot.mk (IsDeckOrFoldRelated g) ∘ φ') ⁻¹' {y}, IsDeckOrFoldRelated g (φ' ξ₀) (φ' ξ) := by
    rintro ξ ⟨hξ, h⟩
    have h' : Quot.mk (IsDeckOrFoldRelated g) (φ' ξ₀) = Quot.mk (IsDeckOrFoldRelated g) (φ' ξ) := hy.trans h.symm
    exact (isDeckOrFoldRelated_of_eqvGen hr (Quot.eqvGen_exact h')).2 (hZ ξ₀ hξ₀)
  have hA : ∀ ξ ∈ D, IsDeckRelated g (φ' ξ₀) (φ' ξ) →
      ξ ∈ D ∩ (Quot.mk K.DeckRelated ∘ φ) ⁻¹' {Quot.mk K.DeckRelated (φ ξ₀)} := by
    intro ξ hξ hd
    have h1 := hdeck _ (hU ξ₀ hξ₀) _ hd
    rw [hΘ ξ₀ hξ₀, hΘ ξ hξ] at h1
    exact ⟨hξ, (Quot.sound h1).symm⟩
  by_cases hF : ∃ ξ₁ ∈ D, Quot.mk (IsDeckOrFoldRelated g) (φ' ξ₁) = y ∧ ∃ x'', IsFoldRelated g (φ' ξ₀) x'' ∧ IsDeckRelated g x'' (φ' ξ₁)
  · obtain ⟨ξ₁, hξ₁, -, x'', hf, hd⟩ := hF
    have hsub : D ∩ (Quot.mk (IsDeckOrFoldRelated g) ∘ φ') ⁻¹' {y} ⊆
        (D ∩ (Quot.mk K.DeckRelated ∘ φ) ⁻¹' {Quot.mk K.DeckRelated (φ ξ₀)}) ∪
        (D ∩ (Quot.mk K.DeckRelated ∘ φ) ⁻¹' {Quot.mk K.DeckRelated (φ ξ₁)}) := by
      intro ξ hξ
      rcases key ξ hξ with hd' | ⟨x3, hf3, hd3⟩
      · exact Or.inl (hA ξ hξ.1 hd')
      · right
        rw [isFoldRelated_unique hf3 hf] at hd3
        have h2 : IsDeckRelated g (φ' ξ₁) (φ' ξ) := isDeckRelated_trans (isDeckRelated_symm hd) hd3
        have h1 := hdeck _ (hU ξ₁ hξ₁) _ h2
        rw [hΘ ξ₁ hξ₁, hΘ ξ hξ.1] at h1
        exact ⟨hξ.1, (Quot.sound h1).symm⟩
    calc _ ≤ _ := encard_le_encard hsub
      _ ≤ _ := encard_union_le _ _
      _ ≤ (n : ℕ∞) + n := add_le_add (hn _) (hn _)
      _ = ((2 * n : ℕ) : ℕ∞) := by push_cast; ring
  · have hsub : D ∩ (Quot.mk (IsDeckOrFoldRelated g) ∘ φ') ⁻¹' {y} ⊆
        D ∩ (Quot.mk K.DeckRelated ∘ φ) ⁻¹' {Quot.mk K.DeckRelated (φ ξ₀)} := by
      intro ξ hξ
      rcases key ξ hξ with hd' | ⟨x3, hf3, hd3⟩
      · exact hA ξ hξ.1 hd'
      · exact absurd ⟨ξ, hξ.1, hξ.2, x3, hf3, hd3⟩ hF
    calc _ ≤ _ := encard_le_encard hsub
      _ ≤ (n : ℕ∞) := hn _
      _ ≤ ((2 * n : ℕ) : ℕ∞) := by exact_mod_cast (by omega : n ≤ 2 * n)

end
end DeckFoldRelation
end MonopoleEquations.BubbleGluing

namespace MonopoleEquations.BubbleGluing
namespace DeckFoldRelation

theorem chartsLiftToDomain_of_isAdmissible (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hκ : 1 ≤ a.constantData.kappa * √a.depth)
    (hU : LiftedChartMapsToDomain a) (hT : DepthMapProperties a) (hS : SmoothnessCondition a) (hSc : ScheduleProperties a) : ChartsLiftToDomain a := by
  intro s x hx kv φ e' hq
  obtain ⟨-, -, -, -, -, -, -, -, -, hκ1⟩ := ok.constant_bounds
  obtain ⟨-, hy⟩ := (ok.depth_estimate a.stepFunctions a.constantData.kappa hκ (hκ1.trans (by norm_num))).2
  obtain ⟨⟨Ti, hTi, hTi'⟩, -⟩ := hy (a.constantData.widthExponent (DeformationData.widthParameter s)) (hSc.2.2.2.2.2.2.2.2.2 s).1
  have hFU : a.innerRegion ⊆ a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).2.1
  have hUZ : ∀ u ∈ a.domainAwayFromTube, u ∈ chartCuspComplement a.constantData.gluing := fun u hu => hu.1.1
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hUZ x (hFU hx)
  have hq' := hq
  obtain ⟨hφ0, hφs, hφm, -, hlin, -⟩ := hq'
  have hφZ : ∀ ξ ∈ ball (0 : RealFourSpace) 1, φ ξ ∈ chartCuspComplement a.constantData.gluing := fun ξ hξ => (hφm hξ).1
  set φ' : RealFourSpace → RealFourSpace := Ti ∘ φ with hφ'
  have h0 : φ' 0 = x := by
    simp only [hφ', Function.comp_apply, hφ0]
    exact (hTi' x hxZ).1
  have hsm : ContDiffOn ℝ ∞ φ' (ball 0 1) := hTi.comp hφs (fun ξ hξ => hφZ ξ hξ)
  have hZ' : ∀ ξ ∈ ball (0 : RealFourSpace) 1, φ' ξ ∈ chartCuspComplement a.constantData.gluing := by
    intro ξ hξ
    show secondComplexCoordinate (Ti (φ ξ)) ∈ a.constantData.gluing.cuspComplement
    rw [(hTi' _ (hφZ ξ hξ)).2.2.1]
    exact hφZ ξ hξ
  have hΘ : ∀ ξ ∈ ball (0 : RealFourSpace) 1, a.pathGeometricChart s (φ' ξ) = φ ξ := fun ξ hξ => (hTi' _ (hφZ ξ hξ)).2.1
  have hmap : MapsTo φ' (ball 0 1) a.domainAwayFromTube :=
    hU s x hx kv φ e' hq φ' h0 hsm.continuousOn (fun ξ hξ => ⟨hZ' ξ hξ, hΘ ξ hξ⟩)
  refine ⟨φ', h0, hsm, hmap, hΘ, ?_, ?_⟩
  · intro ξ hξ
    have hu := hmap hξ
    have hinv := hS.2.1 s _ hu
    have hone := (hS.2.2.2 s _ hu).1.self_of_nhds
    have hsmΘ := ((hT s).1 _ hu).2.1
    have hdφ' : DifferentiableAt ℝ φ' ξ :=
      (hsm.contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
    have hdΘ : DifferentiableAt ℝ (a.pathGeometricChart s) (φ' ξ) := hsmΘ.self_of_nhds.differentiableAt (by simp)
    have heq : φ =ᶠ[𝓝 ξ] (a.pathGeometricChart s ∘ φ') := by
      filter_upwards [isOpen_ball.mem_nhds hξ] with η hη using (hΘ η hη).symm
    have hc := frameChangeDerivative_comp (e := e') (e'' := a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) hdφ' hdΘ hinv
    rw [hone] at hc
    have h1 : frameChangeDerivative e' (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) φ ξ = frameChangeDerivative e' (a.pulledBackFrame s) φ' ξ := by
      have h2 : frameChangeDerivative e' (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) φ ξ =
          frameChangeDerivative e' (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pathGeometricChart s ∘ φ') ξ := by
        simp only [frameChangeDerivative]; rw [heq.fderiv_eq, heq.eq_of_nhds]
      rw [h2, hc]
      ext v; simp
    rw [← h1]; exact hlin ξ hξ
  · intro n hn
    refine multiplicityLe_two_mul_of_lift ok.relative_estimate a.constantData (a.pathGeometricChart s) φ φ' (ball 0 1) a.domainAwayFromTube hZ' (fun ξ hξ => hmap hξ) hΘ ?_ n hn
    intro u hu x' hd
    obtain ⟨j, k, m, -, h2⟩ := ((hT s).1 u hu).2.2.2.2.1 x' hd
    exact ⟨j, k, m, h2⟩

end DeckFoldRelation

theorem chartsLiftToDomainHold_of_fact [Fact LiftedChartMapsToDomainHolds] [Fact GeometricChartPropertiesHold] [Fact SmoothnessConditionHolds] [Fact SchedulePropertiesHold] : ChartsLiftToDomainHold := by
  have hN := HoldsForAdmissibleData.of_eventually_large (N := fun _ κ _ _ _ _ _ _ _ _ _ L => 0 < κ → 1 ≤ κ * √L) (by
    intro c κ CB Ks C C₁ R C₀ η θ
    refine Filter.Eventually.of_forall fun R₁ => ?_
    by_cases hκ : 0 < κ
    · have ht : Tendsto (fun L : ℝ => κ * √L) atTop atTop :=
        Real.tendsto_sqrt_atTop.const_mul_atTop hκ
      filter_upwards [ht.eventually_ge_atTop 1] with L hL _ using hL
    · exact Filter.Eventually.of_forall fun L h => absurd h hκ)
  have h := ((((Fact.out : LiftedChartMapsToDomainHolds).and_const (Fact.out : GeometricChartPropertiesHold)).and_const (Fact.out : SmoothnessConditionHolds)).and_const
    (Fact.out : SchedulePropertiesHold)).and_const hN
  show HoldsForAdmissibleData fun a _ => ChartsLiftToDomain a
  refine h.mono fun a C' C₁ _ _ hP => ?_
  obtain ⟨⟨⟨⟨hU, hT⟩, hS⟩, hSc⟩, C₂, hadm₂, hk⟩ := hP
  exact DeckFoldRelation.chartsLiftToDomain_of_isAdmissible a C₂ hadm₂ (hk hadm₂.constant_bounds.2.2.2.2.2.2.2.2.1) hU hT hS hSc

instance instFactChartsLiftToDomainHold [Fact LiftedChartMapsToDomainHolds] [Fact GeometricChartPropertiesHold] [Fact SmoothnessConditionHolds] [Fact SchedulePropertiesHold] :
    Fact ChartsLiftToDomainHold := ⟨chartsLiftToDomainHold_of_fact⟩

end MonopoleEquations.BubbleGluing
