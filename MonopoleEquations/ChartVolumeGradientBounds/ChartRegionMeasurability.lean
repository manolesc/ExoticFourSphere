import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
open scoped ContDiff Topology Real ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GeometricChartVolume

theorem continuous_complexMk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous

theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by
  unfold realFourSpaceToComplexPair
  exact (continuous_complexMk.comp (by fun_prop : Continuous fun x : RealFourSpace => (x 0, x 1))).prodMk
    (continuous_complexMk.comp (by fun_prop : Continuous fun x : RealFourSpace => (x 2, x 3)))

theorem continuous_secondComplexCoord : Continuous secondComplexCoordinate := continuous_realFourSpaceToComplexPair.snd

theorem measurable_complexPairToRealFourSpace : Measurable complexPairToRealFourSpace := by unfold complexPairToRealFourSpace; fun_prop

def measurableEquivComplexPair : RealFourSpace ≃ᵐ ℂ × ℂ where
  toFun := realFourSpaceToComplexPair
  invFun := complexPairToRealFourSpace
  left_inv x := by ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
  right_inv z := by ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
  measurable_toFun := continuous_realFourSpaceToComplexPair.measurable
  measurable_invFun := measurable_complexPairToRealFourSpace

theorem measurableEquivComplexPair_apply (x : RealFourSpace) : measurableEquivComplexPair x = realFourSpaceToComplexPair x := rfl

theorem measurableSet_inter_le_of_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {U : Set α} (hU : IsOpen U) {f : α → ℝ} (hf : ContinuousOn f U) (c : ℝ) :
    MeasurableSet (U ∩ {x | c ≤ f x}) := by
  have h := hf.isOpen_inter_preimage hU (isOpen_Iio (a := c))
  have e : U ∩ {x | c ≤ f x} = U \ (U ∩ f ⁻¹' Iio c) := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_diff, mem_preimage, mem_Iio, not_and, not_lt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
  rw [e]; exact hU.measurableSet.diff h.measurableSet

theorem measurableSet_cuspComplementBoundedLog (g : GluingData) (hZB : IsOpen g.cuspComplement) : MeasurableSet g.cuspComplementBoundedLog := by
  have e : g.cuspComplementBoundedLog = g.cuspComplement ∩ ⋂ j : ℤ, ⋂ k : ℤ,
      ({z | ‖z - g.torusLattice j k‖ < 1}ᶜ ∪ {z | |g.scaledLogNorm (g.normalizedBaseCoord (z - g.torusLattice j k))| ≤ 240}) := by
    ext z
    simp only [GluingData.cuspComplementBoundedLog, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  refine hZB.measurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => ?_)
  refine (measurableSet_lt (by fun_prop) measurable_const).compl.union (measurableSet_le ?_ measurable_const)
  unfold GluingData.scaledLogNorm GluingData.normalizedBaseCoord GluingData.horizontalNegBaseCoord logNorm localCoordAtOne; fun_prop

theorem isOpen_domainAwayFromTube_inter_lt_evenCoordsNorm {C₁ : ℝ} (a : DeformationData) (ok : a.IsAdmissible C₁) (ρ : ℝ) (hρ : ρ ≤ 9) :
    IsOpen (a.domainAwayFromTube ∩ {x | ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → ρ < evenCoordsNorm y}) := by
  have hU : IsOpen a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1
  have hR := (ok.relative_estimate.2.2 a.collar ok.isAdaptedExtendedCollar).2.2 ρ hρ
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxU, hxT⟩
  have hx0 : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := hxU.1
  filter_upwards [hU.mem_nhds hxU, hR x hx0.1 hx0.2.1 hxT] with x' h1 h2
  exact ⟨h1, h2⟩

theorem measurableSet_domainAwayFromTube_inter_le_evenCoordsNorm {C₁ : ℝ} (a : DeformationData) (ok : a.IsAdmissible C₁) (ρ : ℝ) (hρ : ρ ≤ 9) :
    MeasurableSet (a.domainAwayFromTube ∩ {x | ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → ρ ≤ evenCoordsNorm y}) := by
  have e : a.domainAwayFromTube ∩ {x | ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → ρ ≤ evenCoordsNorm y} =
      ⋂ n : ℕ, (a.domainAwayFromTube ∩ {x | ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → ρ - 1 / ((n : ℝ) + 1) < evenCoordsNorm y}) := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ n
      refine ⟨h1, fun y hy hr => ?_⟩
      have h3 := h2 y hy hr
      have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      refine ⟨(h 0).1, fun y hy hr => ?_⟩
      by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := (h n).2 y hy hr
      linarith
  rw [e]
  refine MeasurableSet.iInter fun n => (isOpen_domainAwayFromTube_inter_lt_evenCoordsNorm a ok _ ?_).measurableSet
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem measurableSet_innerRegion_inter_height_le {C₁ : ℝ} (a : DeformationData) (ok : a.IsAdmissible C₁) (s t₀ b : ℝ)
    (hΘ : ∀ x ∈ a.domainAwayFromTube, ContinuousAt (a.pathGeometricChart s) x) :
    MeasurableSet {x | x ∈ a.innerRegion ∧ secondComplexCoordinate x ∈ a.constantData.baseData.exceptionalSet ∧ x 1 ∈ Ico 0 (2 * π) ∧ t₀ ≤ BubblingData.height (a.pathGeometricChart s x) ∧
      b ≤ a.constantData.baseData.depth (secondComplexCoordinate x)} := by
  have hU : IsOpen a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1
  have hFU : a.innerRegion ⊆ a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).2.1
  have hUZ : MapsTo secondComplexCoordinate a.domainAwayFromTube a.constantData.gluing.cuspComplement := fun x hx => hx.1.1
  have hZB : IsOpen a.constantData.gluing.cuspComplement := ok.baseGeometry.isOpen_cuspComplement
  have czA : ContinuousOn secondComplexCoordinate a.domainAwayFromTube := continuous_secondComplexCoord.continuousOn
  have hlam : ContinuousOn (logConformalFactor a.constantData.constants a.constantData.gluing) a.domainAwayFromTube := by
    have h0 : ContinuousOn (piecewiseDepth a.constantData.constants a.constantData.gluing) a.constantData.gluing.cuspComplement := ok.lowest_order_estimate.2.2.1.continuousOn
    exact (h0.comp czA hUZ).sub (by fun_prop : Continuous fun x : RealFourSpace => x 0).continuousOn
  have hbe : ContinuousOn (fun x => a.constantData.baseData.depth (secondComplexCoordinate x)) a.domainAwayFromTube :=
    ok.baseGeometry.contDiffOn_depth_contDiff_length_coeff.1.continuousOn.comp czA hUZ
  have hah : ContinuousOn (fun x => BubblingData.height (a.pathGeometricChart s x)) a.domainAwayFromTube := by
    have : ContinuousOn (a.pathGeometricChart s) a.domainAwayFromTube := continuousOn_of_forall_continuousAt hΘ
    exact (by unfold BubblingData.height; fun_prop : Continuous fun y : RealFourSpace => BubblingData.height y).comp_continuousOn this
  have e : {x | x ∈ a.innerRegion ∧ secondComplexCoordinate x ∈ a.constantData.baseData.exceptionalSet ∧ x 1 ∈ Ico 0 (2 * π) ∧ t₀ ≤ BubblingData.height (a.pathGeometricChart s x) ∧
      b ≤ a.constantData.baseData.depth (secondComplexCoordinate x)} =
      (a.domainAwayFromTube ∩ secondComplexCoordinate ⁻¹' a.constantData.gluing.cuspComplementBoundedLog) ∩ {x : RealFourSpace | 0 ≤ x 0} ∩ (a.domainAwayFromTube ∩ {x | 7 / 5 * sixteenthRoot a.constantData.gluing.depth ≤ logConformalFactor a.constantData.constants a.constantData.gluing x}) ∩
      (a.domainAwayFromTube ∩ {x | ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → 5 ≤ evenCoordsNorm y}) ∩ secondComplexCoordinate ⁻¹' a.constantData.baseData.exceptionalSet ∩
      {x : RealFourSpace | x 1 ∈ Ico 0 (2 * π)} ∩ (a.domainAwayFromTube ∩ {x | t₀ ≤ BubblingData.height (a.pathGeometricChart s x)}) ∩
      (a.domainAwayFromTube ∩ {x | b ≤ a.constantData.baseData.depth (secondComplexCoordinate x)}) := by
    ext x
    constructor
    · rintro ⟨hF, hz, h1, ht, hb⟩
      have hxU := hFU hF
      obtain ⟨f1, f2, f3, f4⟩ := hF
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hxU, f1⟩, f2⟩, ⟨hxU, f3⟩⟩, ⟨hxU, f4⟩⟩, hz⟩, h1⟩, ⟨hxU, ht⟩⟩, ⟨hxU, hb⟩⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨_, f1⟩, f2⟩, ⟨_, f3⟩⟩, ⟨_, f4⟩⟩, hz⟩, h1⟩, ⟨_, ht⟩⟩, ⟨_, hb⟩⟩
      exact ⟨⟨f1, f2, f3, f4⟩, hz, h1, ht, hb⟩
  rw [e]
  refine ((((((((hU.measurableSet.inter ((measurableSet_cuspComplementBoundedLog _ hZB).preimage continuous_secondComplexCoord.measurable)).inter
    (measurableSet_le measurable_const (by fun_prop))).inter (measurableSet_inter_le_of_continuousOn hU hlam _)).inter
    (measurableSet_domainAwayFromTube_inter_le_evenCoordsNorm a ok 5 (by norm_num))).inter (ok.baseGeometry.measurableSet_fundamentalDomain.1.preimage continuous_secondComplexCoord.measurable)).inter
    (measurableSet_Ico.preimage (by fun_prop))).inter (measurableSet_inter_le_of_continuousOn hU hah _)).inter (measurableSet_inter_le_of_continuousOn hU hbe _))

end GeometricChartVolume
end MonopoleEquations.BubbleGluing
