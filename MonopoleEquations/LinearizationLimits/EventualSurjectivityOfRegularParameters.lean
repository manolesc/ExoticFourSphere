import MonopoleEquations.LinearizationLimits.GoodRegionSelection
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GoodRegionSelection
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem params_small_of_regular [Fact TrueSolutionsCorrespond] (hB : GaugeEquivalentOffFinite B B) (hS : StandingHypotheses 𝒟) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B)
    (hx : p.extension.IsAdmissible P) {b ε : ℝ} (hε : 0 ≤ ε) {B' : B.EquivalentOffFinite} {z : StabilizedConfiguration 𝒜 r s V p.numWords} (hz : MemThickenedRegion 𝒟 p b ε B' z) :
    ‖z.spinorParameter‖ < ε ∧ ‖z.curvatureParameter‖ < ε ∧
      (𝒟.metric z.time).l2NormSq (fun a => P.chiralOperator ((𝒟.metric z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) ≤ z.normSq (B'.metric 𝒟.metric) ∧
      0 ≤ (𝒟.metric z.time).l2NormSq (fun a => P.chiralOperator ((𝒟.metric z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) := by
  obtain ⟨h1, h2, -⟩ := ((Fact.out : TrueSolutionsCorrespond) r s V X P 𝒜 B hB 𝒟 hS p hp hx B').2 z hz.isSolution
  obtain ⟨a1, a2, a3⟩ := lt_and_lt_and_le_of_add_sq_lt h1 h2 hz.normSq_lt hε (norm_nonneg _) (norm_nonneg _)
  exact ⟨a1, a2, a3, h2⟩

theorem one_div_natCast_add_one_pos_le (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]⟩

theorem exists_limit_eventually_surjective_of_regular [Fact ExistsSolutionFamilyLimit] [Fact TrueSolutionsCorrespond] [Fact StabilizerActsTriviallyIsOpen] [Fact BlockwiseSurjectiveIsOpen] [Fact LinearizedSurjectivityIsOpen] [Fact LinearizationMapsSections]
    [Fact ThickeningSurjectiveOfSubset] (hB : GaugeEquivalentOffFinite B B) (hS : StandingHypotheses 𝒟) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (hW : SolutionsAvoidDomainBoundary 𝒟 E)
    {b m κ : ℝ} (hm : IsLargeShift 𝒟.metric (b + 1) m) {F : List (OperatorWord 𝒜 r s V)} (hF : ∀ w ∈ F, w.IsAdmissible B)
    (hFg : ∀ (B' : B.EquivalentOffFinite), ∀ t ∈ Icc (0 : ℝ) 1, ∀ c,
      E.IsSolution (B'.metric 𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c → c.matterField ∈ B'.1.positiveActionCocycle.smoothSections → TopologicalChargeGE 𝒟 B' t c.potential →
      (t, E.blockSqNorms (B'.metric 𝒟.metric t) c) ∈ E.domain → 𝒜.IsNormBoundedBy c.matterField (b + 1) → 𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature c.potential) (b + 1) →
      (thickeningOfWords E m F).IsBlockwiseSurjective (B'.metric 𝒟.metric t) c ∧
        StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ (B'.metric 𝒟.metric t) (𝒟.coupling t))
    (hκE : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) A, (B'.metric 𝒟.metric t).IsConnection A → TopologicalChargeGE 𝒟 B' t A →
      𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature A) (b + 1) → (𝒟.metric t).l2NormSq ((𝒟.metric t).localCurvature A) ≤ κ)
    (hκc : ∀ t ∈ Icc (-1 : ℝ) 2, ‖𝒟.coupling t‖ ≤ κ)
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) (Bn : ℕ → B.EquivalentOffFinite) (z : ℕ → StabilizedConfiguration 𝒜 r s V (thickeningOfWords E m F).numWords)
    (hz : ∀ᶠ (j : ℕ) in (l : Filter ℕ), MemThickenedRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1)) (Bn j) (z j) ∧
       (z j).time ∈ Icc (-(1 / ((j : ℝ) + 1))) (1 + 1 / ((j : ℝ) + 1))) :
    ∃ q ∈ E.domain, Tendsto (fun j => ((z j).time, E.blockSqNorms ((Bn j).metric 𝒟.metric (z j).time) (z j).configuration)) l (𝓝 q) ∧
      ∀ᶠ j in (l : Filter ℕ), ((Bn j).metric 𝒟.metric (z j).time).StabilizerActsTrivially (z j).configuration ∧
        (thickeningOfWords E m F).IsBlockwiseSurjective ((Bn j).metric 𝒟.metric (z j).time) (z j).configuration ∧
        (z j).LinearizationSurjective ((Bn j).metric 𝒟.metric (z j).time) (𝒟.coupling (z j).time) := by
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm.1
  obtain ⟨hparam, -, -⟩ := (Fact.out : ThickeningSurjectiveOfSubset) r s V X P 𝒜 B (𝒟.metric 0) hS.isAdmissible E m F hm0 hF
  have hsm := fun (j : ℕ) (h : MemThickenedRegion 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1)) (Bn j) (z j)) =>
    params_small_of_regular hB hS hparam hE (one_div_natCast_add_one_pos_le j).1.le h
  have hfam : IsBoundedSolutionFamilyOnWideInterval (l : Filter ℕ) 𝒟 (thickeningOfWords E m F) (b + 1) Bn z := hz.mono fun j ⟨h, ht⟩ => by
    obtain ⟨hg, hgF, -⟩ := hsm j h
    exact ⟨h.isSolution, ⟨by linarith [ht.1, (one_div_natCast_add_one_pos_le j).2], by linarith [ht.2, (one_div_natCast_add_one_pos_le j).2]⟩,
      isNormBoundedBy_of_lt h.matterFieldNormLt, (hg.trans_le (one_div_natCast_add_one_pos_le j).2).le, (hgF.trans_le (one_div_natCast_add_one_pos_le j).2).le, h.levelGe,
      isNormBoundedBy_of_lt h.norm_selfDualFieldStrength_lt⟩
  obtain ⟨B', z', S, g, m', hT, hlev', hΦ', hF'⟩ :=
    (Fact.out : ExistsSolutionFamilyLimit) r s V X P 𝒜 B hB 𝒟 hS (thickeningOfWords E m F) (b + 1) hparam hE hm ℕ l Bn z hfam
  have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) (l : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  have h2 : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) ^ 2) (l : Filter ℕ) (𝓝 0) := by
    simpa using hinv.pow 2
  have hnsq : z'.normSq (B'.metric 𝒟.metric) ≤ 0 :=
    le_of_tendsto_of_tendsto hT.tendsto_normSq h2 (hz.mono fun j ⟨h, _⟩ => h.normSq_lt.le)
  obtain ⟨-, -, h0⟩ := ((Fact.out : TrueSolutionsCorrespond) r s V X P 𝒜 B hB 𝒟 hS _ hparam hE B').2 z' hT.isSolution_limit
  obtain ⟨hγ0, hγF0, hsol'⟩ := h0 hnsq
  have ht : Tendsto (fun j => (z j).time) (l : Filter ℕ) (𝓝 z'.time) := hT.tendstoModGauge.tendsto_time
  have ht' : z'.time ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have := le_of_tendsto_of_tendsto hinv.neg ht (hz.mono fun j ⟨_, h⟩ => h.1)
      simpa using this
    · have := le_of_tendsto_of_tendsto ht (tendsto_const_nhds.add hinv) (hz.mono fun j ⟨_, h⟩ => h.2)
      simpa using this
  have hq : Tendsto (fun j => ((z j).time, E.blockSqNorms ((Bn j).metric 𝒟.metric (z j).time) (z j).configuration)) (l : Filter ℕ)
      (𝓝 (z'.time, E.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration)) := ht.prodMk_nhds hT.tendsto_blockSqNorms
  have hcl : (z'.time, E.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration) ∈ closure E.domain :=
    mem_closure_of_tendsto hq (hz.mono fun j ⟨h, _⟩ => h.mem_domain)
  obtain ⟨hΩ, hGen⟩ := hW B' z'.time ht' z'.configuration hsol' hlev' hcl
  have hev : ∀ᶠ n in (l : Filter ℕ), (z n).time ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration :=
    hfam.mono fun n h => ⟨h.2.1, h.1.isSmoothConfiguration⟩
  have hFree := (Fact.out : StabilizerActsTriviallyIsOpen) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric ℕ l Bn (fun n => (z n).time)
    (fun n => (z n).configuration) B' z'.time z'.configuration S g hT.tendstoModGauge hev inferInstance (b + 1) (hfam.mono fun n h => h.2.2.1)
    hGen.stabilizerActsTrivially
  obtain ⟨hO2, hOS2⟩ := hFg B' z'.time ht' z'.configuration hsol' hT.isSolution_limit.matterField_mem_smoothSections hlev' hΩ hΦ' hF'
  have hCBd : BoundedAlongConvergentFamily (l : Filter ℕ) 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' z'.configuration (b + 1) :=
    ⟨hT.isSolution_limit.matterField_mem_smoothSections, hfam.mono fun n h => ⟨h.1.matterField_mem_smoothSections, h.2.2.1, h.2.2.2.2.2.2⟩⟩
  have hOnto2 := ((Fact.out : BlockwiseSurjectiveIsOpen) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric ℕ l Bn _ _ B' z'.time z'.configuration S g
    hT.tendstoModGauge hev (thickeningOfWords E m F) (b + 1) hparam hm hCBd hO2).2
  have hc : Tendsto (fun n => 𝒟.coupling (z n).time) (l : Filter ℕ) (𝓝 (𝒟.coupling z'.time)) :=
    (𝒟.contDiff_coupling.continuous.tendsto _).comp ht
  have hγ : Tendsto (fun n => (z n).spinorParameter) (l : Filter ℕ) (𝓝 0) := hγ0 ▸ hT.tendsto_parameters.1
  have hγF : Tendsto (fun n => (z n).curvatureParameter) (l : Filter ℕ) (𝓝 0) := hγF0 ▸ hT.tendsto_parameters.2
  have hD : Tendsto (fun n => (𝒟.metric (z n).time).l2NormSq fun a => P.chiralOperator ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) ((z n).configuration.matterField a))
      (l : Filter ℕ) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (hz.mono fun j ⟨h, _⟩ => (hsm j h).2.2.2)
      (hz.mono fun j ⟨h, _⟩ => (hsm j h).2.2.1.trans h.normSq_lt.le)
  have hLB : ∀ᶠ n in (l : Filter ℕ), LinearizationBounds 𝒟.metric (thickeningOfWords E m F) (b + 1) κ (Bn n)
      ⟨(z n).time, (z n).configuration, (z n).spinorParameter, (z n).curvatureParameter⟩ (𝒟.coupling (z n).time) := hfam.mono fun n h =>
    { time_mem_Icc := h.2.1, isConfiguration := ⟨h.1.isSmoothConfiguration, h.1.matterField_mem_smoothSections⟩,
      isNormBoundedBy_and_curvature_le := ⟨h.2.2.1, h.2.2.2.2.2.2, hκE _ h.2.1 _ _ h.1.isSmoothConfiguration.isConnection h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩,
      norm_parameters_le := ⟨h.2.2.2.1, h.2.2.2.2.1, hκc _ h.2.1⟩, adjoint_chiralOperator_eq_wordCombination := h.1.chiralOperatorAdjoint_chiralOperator_eq }
  have hOS := (Fact.out : LinearizedSurjectivityIsOpen) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric ℕ l Bn _ _ B' z'.time z'.configuration S g hT.tendstoModGauge hev
    (thickeningOfWords E m F) (b + 1) κ (fun n => (z n).spinorParameter) (fun n => (z n).curvatureParameter) (fun n => 𝒟.coupling (z n).time) (𝒟.coupling z'.time)
    hparam hE hm hT.isSolution_limit.matterField_mem_smoothSections hLB hγ hγF hc hD hsol'.chiralOperator_eq_zero hOS2
  refine ⟨_, hΩ, hq, ?_⟩
  filter_upwards [hFree, hOnto2, hOS, hfam] with n h1 h2 h3 h4
  refine ⟨h1, h2, ?_⟩
  have hok' : (thickeningOfWords E m F).IsAdmissible (Bn n).1 := ((Fact.out : ThickeningSurjectiveOfSubset) r s V X P 𝒜 (Bn n).1
    ((Bn n).metric 𝒟.metric (z n).time) hS.isAdmissible E m F hm0 fun w hw => operatorWord_isAdmissible_of_sib (Bn n).2.1 w (hF w hw)).1
  exact ((Fact.out : LinearizationMapsSections) r s V X P 𝒜 (Bn n).1 ((Bn n).metric 𝒟.metric (z n).time) hS.isAdmissible (thickeningOfWords E m F) (z n)
    (𝒟.coupling (z n).time) hok' hE ⟨h4.1.isSmoothConfiguration, h4.1.matterField_mem_smoothSections⟩).1 h3

end GoodRegionSelection
end MonopoleEquations
