import MonopoleEquations.BubbleTreeModels.SliceDegree
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EndDegreePerturbation

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y)

lemma mem_chart_chartIndex_source (y : Y) : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec

lemma sliceDetFDeriv_perturb_eq_of_eqOn_slice {σ σ' : K.chartIndexType → Y → StandardInnerSpace r} (h : K.IsCompactSupportSection σ) (h' : K.IsCompactSupportSection σ') (a : ℝ)
    (hσ : ∀ i, ∀ y ∈ (K.chart i).source, K.time y = a → σ i y = σ' i y)
    (i : K.chartIndexType) (y : Y) (hy : y ∈ (K.chart i).source) (hta : K.time y = a) :
    (K.perturb σ h).sliceDetFDeriv i y = (K.perturb σ' h').sliceDetFDeriv i y := by
  show (fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (K.time y, u)) + σ i ((K.chart i).symm (K.time y, u)))
      (K.chart i y).2).det =
    (fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (K.time y, u)) + σ' i ((K.chart i).symm (K.time y, u)))
      (K.chart i y).2).det
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  have hT : (K.chart i).target ∈ 𝓝 (K.time y, (K.chart i y).2) := by
    have : (K.time y, (K.chart i y).2) = K.chart i y := Prod.ext (K.chart_fst_eq_time i y hy).symm rfl
    rw [this]
    exact (K.chart i).open_target.mem_nhds ((K.chart i).map_source hy)
  have hc : Continuous fun u : StandardInnerSpace r => (K.time y, u) := continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds hT] with u hu
  have hu' : (K.time y, u) ∈ (K.chart i).target := hu
  have hmem := (K.chart i).map_target hu'
  have htz : K.time ((K.chart i).symm (K.time y, u)) = a := by
    rw [← K.chart_fst_eq_time i _ hmem, (K.chart i).right_inv hu']
    exact hta
  show K.localSection i _ + σ i _ = K.localSection i _ + σ' i _
  rw [hσ i _ hmem htz]

lemma sliceZeros_perturb_eq_of_eqOn_slice {σ σ' : K.chartIndexType → Y → StandardInnerSpace r} (h : K.IsCompactSupportSection σ) (h' : K.IsCompactSupportSection σ') (a : ℝ)
    (hσ : ∀ i, ∀ y ∈ (K.chart i).source, K.time y = a → σ i y = σ' i y) :
    (K.perturb σ h).sliceZeros a = (K.perturb σ' h').sliceZeros a := by
  ext y
  show (K.time y = a ∧ K.localSection (K.chartIndexAt y) y + σ (K.chartIndexAt y) y = 0) ↔
    (K.time y = a ∧ K.localSection (K.chartIndexAt y) y + σ' (K.chartIndexAt y) y = 0)
  constructor
  · rintro ⟨ht, hs⟩
    exact ⟨ht, by rw [← hσ _ y (mem_chart_chartIndex_source K y) ht]; exact hs⟩
  · rintro ⟨ht, hs⟩
    exact ⟨ht, by rw [hσ _ y (mem_chart_chartIndex_source K y) ht]; exact hs⟩

lemma isRegularSlice_iff_and_signedZeroCount_eq_of_eqOn_slice {σ σ' : K.chartIndexType → Y → StandardInnerSpace r} (h : K.IsCompactSupportSection σ) (h' : K.IsCompactSupportSection σ') (a : ℝ)
    (hσ : ∀ i, ∀ y ∈ (K.chart i).source, K.time y = a → σ i y = σ' i y) :
    ((K.perturb σ h).IsRegularSlice a ↔ (K.perturb σ' h').IsRegularSlice a) ∧
      (K.perturb σ h).signedZeroCount a = (K.perturb σ' h').signedZeroCount a := by
  have hz := sliceZeros_perturb_eq_of_eqOn_slice K h h' a hσ
  have hj : ∀ y ∈ (K.perturb σ h).sliceZeros a,
      (K.perturb σ h).sliceDetFDeriv ((K.perturb σ h).chartIndexAt y) y = (K.perturb σ' h').sliceDetFDeriv ((K.perturb σ' h').chartIndexAt y) y :=
    fun y hy => sliceDetFDeriv_perturb_eq_of_eqOn_slice K h h' a hσ (K.chartIndexAt y) y (mem_chart_chartIndex_source K y) hy.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hf, hn⟩
    refine ⟨hz ▸ hf, fun y hy => ?_⟩
    have hy' : y ∈ (K.perturb σ h).sliceZeros a := by rw [hz]; exact hy
    rw [← hj y hy']
    exact hn y hy'
  · rintro ⟨hf, hn⟩
    refine ⟨hz ▸ hf, fun y hy => ?_⟩
    rw [hj y hy]
    exact hn y (by rw [← hz]; exact hy)
  · unfold FibredBundleSection.signedZeroCount
    rw [← hz]
    exact finsum_mem_congr rfl fun y hy => by rw [hj y hy]

lemma isCompactSupportSection_add {σ σ' : K.chartIndexType → Y → StandardInnerSpace r} (h : K.IsCompactSupportSection σ) (h' : K.IsCompactSupportSection σ') :
    K.IsCompactSupportSection (fun i y => σ i y + σ' i y) where
  isSmoothFamily i := (h.isSmoothFamily i).add (h'.isSmoothFamily i)
  eq_transition_apply i j y hy := by rw [map_add, ← h.eq_transition_apply i j y hy, ← h'.eq_transition_apply i j y hy]
  exists_isCompact_forall_eq_zero := by
    obtain ⟨C, hC, hCs⟩ := h.exists_isCompact_forall_eq_zero
    obtain ⟨C', hC', hCs'⟩ := h'.exists_isCompact_forall_eq_zero
    exact ⟨C ∪ C', hC.union hC', fun i y hy hyC => by
      rw [hCs i y hy (fun h => hyC (Or.inl h)), hCs' i y hy (fun h => hyC (Or.inr h)), add_zero]⟩

variable {α : Type} {E : α → Type} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  {R : ∀ a, OrthogonalRep r (E a)} {ι : ∀ a, K.chartIndexType → Y → E a} {ε : ℝ} {Λ : Set (ℝ × StandardInnerSpace r × ∀ a, E a)}

lemma isCompact_sliceZeros_of_endConditions (ht : Continuous K.time) (hs : Continuous fun y => ‖K.localSection (K.chartIndexAt y) y‖)
    (hD : EndConditions K α E R ι ε Λ) (a : ℝ) (ha : a = 0 ∨ a = 1) : IsCompact (K.sliceZeros a) := by
  have hZ : IsClosed (K.sliceZeros a) := by
    have : K.sliceZeros a = {y | K.time y = a} ∩ {y | ‖K.localSection (K.chartIndexAt y) y‖ = 0} := by
      ext y; simp [FibredBundleSection.sliceZeros]
    rw [this]
    exact (isClosed_eq ht continuous_const).inter (isClosed_eq hs continuous_const)
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f hf
  by_contra hno
  push Not at hno
  have hcc : (f : Filter Y) ≤ cocompact Y := by
    rw [Filter.hasBasis_cocompact.ge_iff]
    intro C hC
    rcases Ultrafilter.mem_or_compl_mem f C with hCf | hCf
    · exfalso
      obtain ⟨x, -, hx⟩ := (isCompact_iff_ultrafilter_le_nhds.1 hC) f (le_principal_iff.2 hCf)
      have hxZ : x ∈ K.sliceZeros a := by
        rw [← hZ.closure_eq, mem_closure_iff_clusterPt]
        exact neBot_of_le (le_inf hx hf)
      exact hno x hxZ hx
    · exact hCf
  have hZf : K.sliceZeros a ∈ f := le_principal_iff.1 hf
  have hev : ∀ᶠ p in ((Ultrafilter.map (fun y => (K.chartIndexAt y, y)) f : Ultrafilter (K.chartIndexType × Y)) :
      Filter (K.chartIndexType × Y)), K.time p.2 = a ∧ K.localSection p.1 p.2 = 0 ∧ p.2 ∈ (K.chart p.1).source := by
    rw [Ultrafilter.coe_map, Filter.eventually_map]
    filter_upwards [hZf] with y hy
    exact ⟨hy.1, hy.2, mem_chart_chartIndex_source K y⟩
  obtain ⟨l, hl, hlim⟩ := hD.exists_tendsto_limit (Ultrafilter.map (fun y => (K.chartIndexAt y, y)) f)
    (by rw [Ultrafilter.coe_map, tendsto_map'_iff]; exact hcc)
    (by
      filter_upwards [hev] with p hp
      refine ⟨hp.2.2, ?_, ?_⟩
      · rw [hp.1]; rcases ha with rfl | rfl <;> norm_num
      · rw [hp.2.1, norm_zero]; exact hD.threshold_pos.le)
  have h1 := (continuous_fst.tendsto l).comp hlim
  have h1' : Tendsto (fun p : K.chartIndexType × Y => K.time p.2)
      ((Ultrafilter.map (fun y => (K.chartIndexAt y, y)) f : Ultrafilter (K.chartIndexType × Y)) : Filter (K.chartIndexType × Y))
      (𝓝 a) :=
    tendsto_const_nhds.congr' (by filter_upwards [hev] with p hp; exact hp.1.symm)
  have h2 := ((continuous_fst.comp continuous_snd).tendsto l).comp hlim
  have h2' : Tendsto (fun p : K.chartIndexType × Y => K.localSection p.1 p.2)
      ((Ultrafilter.map (fun y => (K.chartIndexAt y, y)) f : Ultrafilter (K.chartIndexType × Y)) : Filter (K.chartIndexType × Y))
      (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [hev] with p hp; exact hp.2.1.symm)
  have e1 : l.1 = a := tendsto_nhds_unique h1 h1'
  have e2 : l.2.1 = 0 := tendsto_nhds_unique h2 h2'
  obtain ⟨n0, n1, -⟩ := hD.limit_hasDiscreteStabilizer l hl e2
  rcases ha with rfl | rfl
  · exact n0 e1
  · exact n1 e1

lemma endConditions_perturb (hD : EndConditions K α E R ι ε Λ) {σ : K.chartIndexType → Y → StandardInnerSpace r} (h : K.IsCompactSupportSection σ) :
    EndConditions (K.perturb σ h) α E R ι ε Λ where
  isAssociatedSection := hD.isAssociatedSection
  continuousOn := hD.continuousOn
  threshold_pos := hD.threshold_pos
  exists_tendsto_limit 𝒰 h𝒰 hev := by
    obtain ⟨C, hC, hCs⟩ := h.exists_isCompact_forall_eq_zero
    have hC' : ∀ᶠ p in (𝒰 : Filter ((K.perturb σ h).chartIndexType × Y)), p.2 ∉ C := h𝒰 hC.compl_mem_cocompact
    have hs : ∀ᶠ p in (𝒰 : Filter ((K.perturb σ h).chartIndexType × Y)),
        p.2 ∈ (K.chart p.1).source ∧ (K.perturb σ h).localSection p.1 p.2 = K.localSection p.1 p.2 := by
      filter_upwards [hev, hC'] with p hp hpC
      exact ⟨hp.1, by show K.localSection p.1 p.2 + σ p.1 p.2 = _; rw [hCs _ _ hp.1 hpC, add_zero]⟩
    obtain ⟨l, hl, hlim⟩ := hD.exists_tendsto_limit 𝒰 h𝒰 (by
      filter_upwards [hev, hs] with p hp hp'
      refine ⟨hp.1, hp.2.1, ?_⟩
      rw [← hp'.2]; exact hp.2.2)
    refine ⟨l, hl, hlim.congr' ?_⟩
    filter_upwards [hs] with p hp
    show (K.time p.2, K.localSection p.1 p.2, fun a => ι a p.1 p.2) =
      (K.time p.2, (K.perturb σ h).localSection p.1 p.2, fun a => ι a p.1 p.2)
    rw [hp.2]
  limit_hasDiscreteStabilizer := hD.limit_hasDiscreteStabilizer
  exists_lowerDimensional_parametrization := hD.exists_lowerDimensional_parametrization

end EndDegreePerturbation

open EndDegreePerturbation in
theorem degreeEqAtEndTimesOfEndConditions_of_signedCountInvariance [Fact SignedCountInvariance] [Fact SliceDegreeWellDefined] [Fact ChartIndependentSignAndContinuity] : DegreeEqAtEndTimesOfEndConditions := by
  intro r Y _ _ _ K α E _ _ _ R ι ε Λ hD
  have hB := (Fact.out : ChartIndependentSignAndContinuity) r Y K
  have hKD := (Fact.out : SliceDegreeWellDefined) r Y K
  have hc0 := isCompact_sliceZeros_of_endConditions K hB.1 hB.2.1 hD 0 (Or.inl rfl)
  have hc1 := isCompact_sliceZeros_of_endConditions K hB.1 hB.2.1 hD 1 (Or.inr rfl)
  obtain ⟨σ0, h0, hr0, hb0⟩ := (hKD 0).2.2.2 hc0 {y | K.time y < 1 / 2}
    (isOpen_lt hB.1 continuous_const) (fun y hy => by
      show K.time y < 1 / 2; rw [hy.1]; norm_num) 1 one_pos
  obtain ⟨σ1, h1, hr1, hb1⟩ := (hKD 1).2.2.2 hc1 {y | 1 / 2 < K.time y}
    (isOpen_lt continuous_const hB.1) (fun y hy => by
      show (1 : ℝ) / 2 < K.time y; rw [hy.1]; norm_num) 1 one_pos
  have h := isCompactSupportSection_add K h0 h1
  have e0 := isRegularSlice_iff_and_signedZeroCount_eq_of_eqOn_slice K h h0 0 (fun i y hy ht => by
    show σ0 i y + σ1 i y = σ0 i y
    rw [(hb1 i y hy).2 (by simp only [mem_ofPred_eq, ht]; norm_num), add_zero])
  have e1 := isRegularSlice_iff_and_signedZeroCount_eq_of_eqOn_slice K h h1 1 (fun i y hy ht => by
    show σ0 i y + σ1 i y = σ1 i y
    rw [(hb0 i y hy).2 (by simp only [mem_ofPred_eq, ht]; norm_num), zero_add])
  have hends := (Fact.out : SignedCountInvariance) r Y (K.perturb _ h) α E R ι ε Λ (endConditions_perturb K hD h)
    (e0.1.2 hr0) (e1.1.2 hr1)
  exact ⟨(K.perturb _ h).signedZeroCount 0, ⟨hc0, _, h, e0.1.2 hr0, rfl⟩, ⟨hc1, _, h, e1.1.2 hr1, hends.symm⟩⟩

instance instFactDegreeEqAtEndTimesOfEndConditions [Fact SignedCountInvariance] [Fact SliceDegreeWellDefined] [Fact ChartIndependentSignAndContinuity] :
    Fact DegreeEqAtEndTimesOfEndConditions := ⟨degreeEqAtEndTimesOfEndConditions_of_signedCountInvariance⟩

end MonopoleEquations
