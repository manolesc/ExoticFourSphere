import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AdmissibleWordSelection
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem mk_cut_eq_of_mem_smoothSections {κ : TransitionCocycle 𝒜 V} (c : Configuration 𝒜 r s V) (h : c.matterField ∈ κ.smoothSections) :
    (⟨c.potential, 𝒜.indicatorTarget c.matterField⟩ : Configuration 𝒜 r s V) = c := by
  obtain ⟨A, Φ⟩ := c
  have hΦ : 𝒜.indicatorTarget Φ = Φ := by
    funext a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · exact Set.indicator_of_mem hx _
    · simp only [FiniteAtlas.indicatorTarget, Set.indicator, hx, if_false]
      exact (h.2 a x hx).symm
  rw [hΦ]

theorem selfDualCocycle_isSmoothSection_iff {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ)) :
    (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ ↔ (B'.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ := by
  have hk : ∀ a b, ∀ x ∈ 𝒜.overlap a b,
      B'.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ) a b x = B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ) a b x := fun a b x hx => by
    simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]
  constructor
  · rintro ⟨hs, hsec⟩
    exact ⟨hs, fun a b x hx => by rw [hk a b x hx]; exact hsec a b x hx⟩
  · rintro ⟨hs, hsec⟩
    exact ⟨hs, fun a b x hx => by rw [← hk a b x hx]; exact hsec a b x hx⟩

theorem linearBundleMap_isAdmissible_iff {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (o : LinearBundleMap 𝒜 r s V) : o.IsAdmissible B ↔ o.IsAdmissible B' := by
  cases o with
  | smulByFunction f => exact Iff.rfl
  | imaginaryQuaternionMul ϖ => exact selfDualCocycle_isSmoothSection_iff h ϖ
  | selfDualToScalar ϖ => exact selfDualCocycle_isSmoothSection_iff h ϖ
  | scalarToSelfDual ϖ => exact selfDualCocycle_isSmoothSection_iff h ϖ
  | couplingScale c => exact Iff.rfl
  | blockProjection π => exact Iff.rfl

theorem operatorWord_isAdmissible_iff {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (w : OperatorWord 𝒜 r s V) : w.IsAdmissible B ↔ w.IsAdmissible B' := by
  induction w with
  | field => exact Iff.rfl
  | constant b => exact Iff.rfl
  | applyMap o w ih => exact and_congr (linearBundleMap_isAdmissible_iff h o) ih
  | momentMap w w' ih ih' => exact and_congr ih ih'
  | action w w' ih ih' => exact and_congr ih ih'

theorem exists_ultrafilter_admissibleWords_superset_mem (B : LiftedPrincipalBundle P 𝒜) :
    ∃ l : Ultrafilter {F : List (OperatorWord 𝒜 r s V) // ∀ w ∈ F, w.IsAdmissible B},
      ∀ F0 : {F : List (OperatorWord 𝒜 r s V) // ∀ w ∈ F, w.IsAdmissible B}, {F | ∀ w ∈ F0.1, w ∈ F.1} ∈ l := by
  let S : {F : List (OperatorWord 𝒜 r s V) // ∀ w ∈ F, w.IsAdmissible B} → Set {F : List (OperatorWord 𝒜 r s V) // ∀ w ∈ F, w.IsAdmissible B} :=
    fun F0 => {F | ∀ w ∈ F0.1, w ∈ F.1}
  let f : Filter {F : List (OperatorWord 𝒜 r s V) // ∀ w ∈ F, w.IsAdmissible B} := ⨅ F0, 𝓟 (S F0)
  have : Nonempty {F : List (OperatorWord 𝒜 r s V) // ∀ w ∈ F, w.IsAdmissible B} := ⟨⟨[], by simp⟩⟩
  have : f.NeBot := by
    apply Filter.iInf_neBot_of_directed
    · intro F0 F1
      refine ⟨⟨F0.1 ++ F1.1, fun w hw => ?_⟩, ?_, ?_⟩
      · rcases List.mem_append.1 hw with h | h
        exacts [F0.2 w h, F1.2 w h]
      · exact Filter.principal_mono.2 fun F hF w hw => hF w (List.mem_append_left _ hw)
      · exact Filter.principal_mono.2 fun F hF w hw => hF w (List.mem_append_right _ hw)
    · intro F0
      exact Filter.principal_neBot_iff.2 ⟨F0, fun w hw => hw⟩
  exact ⟨Ultrafilter.of f, fun F0 => Ultrafilter.of_le f (Filter.mem_iInf_of_mem F0 (Filter.mem_principal_self _))⟩

end AdmissibleWordSelection

open AdmissibleWordSelection in
theorem exists_finite_surjective_words [Fact ExistsSolutionFamilyLimit] [Fact TrueSolutionsCorrespond] [Fact ExistsFiniteSurjectiveThickening] [Fact ThickeningSurjectiveOfSubset] [Fact LinearizedSurjectivityIsOpen]
    [Fact BlockwiseSurjectiveIsOpen] [Fact CurvatureEnergyBound] : ExistsFiniteSurjectiveWords := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS E b m hE hW hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm.1
  by_contra hcon
  have bad : ∀ F : {F : List (OperatorWord 𝒜 r s V) // ∀ w ∈ F, w.IsAdmissible B}, ∃ (B' : B.EquivalentOffFinite) (t : ℝ) (c : Configuration 𝒜 r s V),
      t ∈ Icc (0 : ℝ) 1 ∧ E.IsSolution (B'.metric 𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c ∧ c.matterField ∈ B'.1.positiveActionCocycle.smoothSections ∧
      TopologicalChargeGE 𝒟 B' t c.potential ∧ (t, E.blockSqNorms (B'.metric 𝒟.metric t) c) ∈ E.domain ∧ 𝒜.IsNormBoundedBy c.matterField b ∧
      𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature c.potential) b ∧ ¬((thickeningOfWords E m F.1).IsBlockwiseSurjective (B'.metric 𝒟.metric t) c ∧
        StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F.1) ⟨t, c, 0, 0⟩ (B'.metric 𝒟.metric t) (𝒟.coupling t)) := by
    intro F
    by_contra hF
    exact hcon ⟨F.1, F.2, fun B' t ht c h1 h2 h3 h4 h5 h6 => by
      by_contra hn
      exact hF ⟨B', t, c, ht, h1, h2, h3, h4, h5, h6, hn⟩⟩
  choose Bn tn cn htn hsol hsec hlev hΩ hbΦ hbF hbad using bad
  obtain ⟨l, hl⟩ := exists_ultrafilter_admissibleWords_superset_mem (r := r) (s := s) (V := V) B
  have hmono := (Fact.out : ThickeningSurjectiveOfSubset) r s V X P 𝒜 B (𝒟.metric 0) hS.isAdmissible E m
  have TS0 : ∀ F : List (OperatorWord 𝒜 r s V), (thickeningOfWords E m F).IsAdmissible B → ∀ n,
      StabilizedConfiguration.IsSolution (p := thickeningOfWords E m F) ⟨tn n, cn n, 0, 0⟩ ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧
      StabilizedConfiguration.normSq (p := thickeningOfWords E m F) ⟨tn n, cn n, 0, 0⟩ ((Bn n).metric 𝒟.metric) = 0 ∧
      (𝒟.metric (tn n)).l2NormSq (fun a => P.chiralOperator ((𝒟.metric (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a)) = 0 := by
    intro F hF n
    have T := (Fact.out : TrueSolutionsCorrespond) r s V X P 𝒜 B hB 𝒟 hS (thickeningOfWords E m F) hF hE (Bn n)
    have h1 := T.1 (tn n) (cn n) (hsol n)
    rw [mk_cut_eq_of_mem_smoothSections (cn n) (hsec n)] at h1
    have h2 := T.2 _ h1.1
    refine ⟨h1.1, h1.2.1, ?_⟩
    have e1 := h2.1
    rw [h1.2.1] at e1
    dsimp only at e1
    simp only [norm_zero] at e1
    nlinarith [h2.2.1]
  have hp0 : (thickeningOfWords E m ([] : List (OperatorWord 𝒜 r s V))).IsAdmissible B := (hmono [] hm0 (by simp)).1
  have hev : ∀ᶠ n in (l : Filter _), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric 𝒟.metric (tn n)).IsSmoothConfiguration (cn n) :=
    Eventually.of_forall fun n => ⟨Icc_subset_Icc (by norm_num) (by norm_num) (htn n), (hsol n).isSmoothConfiguration⟩
  have hfam : IsBoundedSolutionFamilyOnWideInterval (l : Filter _) 𝒟 (thickeningOfWords E m ([] : List (OperatorWord 𝒜 r s V))) b Bn
      (fun n => (⟨tn n, cn n, 0, 0⟩ : StabilizedConfiguration 𝒜 r s V (thickeningOfWords E m ([] : List (OperatorWord 𝒜 r s V))).numWords)) :=
    Eventually.of_forall fun n => ⟨(TS0 [] hp0 n).1, Icc_subset_Icc (by norm_num) (by norm_num) (htn n),
      hbΦ n, by simp, by simp, hlev n, hbF n⟩
  obtain ⟨B', z', S, g, mm, hlim, hlev', hbΦ', hbF'⟩ :=
    (Fact.out : ExistsSolutionFamilyLimit) r s V X P 𝒜 B hB 𝒟 hS _ b hp0 hE hm _ l Bn _ hfam
  have hnsq : z'.normSq (B'.metric 𝒟.metric) = 0 :=
    tendsto_nhds_unique hlim.tendsto_normSq ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (TS0 [] hp0 n).2.1.symm)
  have T' := ((Fact.out : TrueSolutionsCorrespond) r s V X P 𝒜 B hB 𝒟 hS _ hp0 hE B').2 z' hlim.isSolution_limit
  obtain ⟨-, -, hsol'⟩ := T'.2.2 hnsq.le
  have ht' : z'.time ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim.tendstoModGauge.tendsto_time (Eventually.of_forall htn)
  have hcl : (z'.time, E.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration) ∈ closure E.domain :=
    mem_closure_of_tendsto (hlim.tendstoModGauge.tendsto_time.prodMk_nhds hlim.tendsto_blockSqNorms) (Eventually.of_forall hΩ)
  have hWF := hW B' z'.time ht' z'.configuration hsol' hlev' hcl
  have hsec' : z'.configuration.matterField ∈ B'.1.positiveActionCocycle.smoothSections := hlim.isSolution_limit.matterField_mem_smoothSections
  obtain ⟨F0, hF0', hO2, hOS2⟩ := (Fact.out : ExistsFiniteSurjectiveThickening) r s V X P 𝒜 B'.1 (B'.metric 𝒟.metric z'.time) hS.isAdmissible
    inferInstance E m z'.time z'.configuration (𝒟.coupling z'.time) hE hm0 ⟨hsol'.isSmoothConfiguration, hsec'⟩ hWF.2
  have hF0 : ∀ w ∈ F0, w.IsAdmissible B := fun w hw => (operatorWord_isAdmissible_iff B'.2.1 w).2 (hF0' w hw)
  have hpF0 : (thickeningOfWords E m F0).IsAdmissible B := (hmono F0 hm0 hF0).1
  have hon2 := ((Fact.out : BlockwiseSurjectiveIsOpen) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric _ l Bn tn cn B' z'.time z'.configuration S g
    hlim.tendstoModGauge hev (thickeningOfWords E m F0) b hpF0 hm
    ⟨hsec', Eventually.of_forall fun n => ⟨hsec n, hbΦ n, hbF n⟩⟩ hO2).2
  obtain ⟨κ0, hκ0⟩ := (Fact.out : CurvatureEnergyBound) r s V X P 𝒜 B hB 𝒟 hS b
  have hτ : Tendsto (fun n => 𝒟.coupling (tn n)) (l : Filter _) (𝓝 (𝒟.coupling z'.time)) :=
    (𝒟.contDiff_coupling.continuous.tendsto z'.time).comp hlim.tendstoModGauge.tendsto_time
  have hτb : ∀ᶠ n in (l : Filter _), ‖𝒟.coupling (tn n)‖ < ‖𝒟.coupling z'.time‖ + 1 :=
    hτ.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hLin : ∀ᶠ n in (l : Filter _), LinearizationBounds 𝒟.metric (thickeningOfWords E m F0) b (max κ0 (‖𝒟.coupling z'.time‖ + 1)) (Bn n)
      ⟨tn n, cn n, 0, 0⟩ (𝒟.coupling (tn n)) := hτb.mono fun n hn =>
    { time_mem_Icc := Icc_subset_Icc (by norm_num) (by norm_num) (htn n)
      isConfiguration := ⟨(hsol n).isSmoothConfiguration, hsec n⟩
      isNormBoundedBy_and_curvature_le := ⟨hbΦ n, hbF n, (hκ0 (tn n) (Icc_subset_Icc (by norm_num) (by norm_num) (htn n)) (Bn n) (cn n).potential
        (hsol n).isSmoothConfiguration.isConnection (hlev n) (hbF n)).trans (le_max_left _ _)⟩
      norm_parameters_le := ⟨by simp, by simp, hn.le.trans (le_max_right _ _)⟩
      adjoint_chiralOperator_eq_wordCombination := (TS0 F0 hpF0 n).1.chiralOperatorAdjoint_chiralOperator_eq }
  have hD0 : Tendsto (fun n => (𝒟.metric (tn n)).l2NormSq fun a => P.chiralOperator ((𝒟.metric (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a))
      (l : Filter _) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (TS0 [] hp0 n).2.2.symm
  have honS := (Fact.out : LinearizedSurjectivityIsOpen) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric _ l Bn tn cn B' z'.time z'.configuration S g
    hlim.tendstoModGauge hev (thickeningOfWords E m F0) b _ (fun _ => 0) (fun _ => 0) (fun n => 𝒟.coupling (tn n)) (𝒟.coupling z'.time) hpF0 hE hm
    hsec' hLin tendsto_const_nhds tendsto_const_nhds hτ hD0 hsol'.chiralOperator_eq_zero hOS2
  obtain ⟨n, h2n, hSn, hsub⟩ := (hon2.and (honS.and (hl ⟨F0, hF0⟩))).exists
  have hF0n : ∀ w ∈ F0, w.IsAdmissible (Bn n).1 := fun w hw => (operatorWord_isAdmissible_iff (Bn n).2.1 w).1 (hF0 w hw)
  have hFn : ∀ w ∈ n.1, w.IsAdmissible (Bn n).1 := fun w hw => (operatorWord_isAdmissible_iff (Bn n).2.1 w).1 (n.2 w hw)
  have hm' := ((Fact.out : ThickeningSurjectiveOfSubset) r s V X P 𝒜 (Bn n).1 ((Bn n).metric 𝒟.metric (tn n)) hS.isAdmissible E m F0 hm0
    hF0n).2.2 n.1 hFn hsub (tn n) (cn n) (𝒟.coupling (tn n)) hE ⟨(hsol n).isSmoothConfiguration, hsec n⟩
  exact hbad n ⟨hm'.1 h2n, hm'.2 hSn⟩

instance instFactExistsFiniteSurjectiveWords
    [Fact ExistsSolutionFamilyLimit] [Fact TrueSolutionsCorrespond] [Fact ExistsFiniteSurjectiveThickening] [Fact ThickeningSurjectiveOfSubset] [Fact LinearizedSurjectivityIsOpen] [Fact BlockwiseSurjectiveIsOpen]
    [Fact CurvatureEnergyBound] : Fact ExistsFiniteSurjectiveWords := ⟨exists_finite_surjective_words⟩

end MonopoleEquations
