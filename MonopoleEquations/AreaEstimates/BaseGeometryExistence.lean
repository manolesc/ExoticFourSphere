import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions

theorem eventuallyExistsBaseGeometry_of_conditions [Fact EventuallyStandard] [Fact CoordinateConditionEventually] [Fact EnergyConditionEventually] [Fact EndLocalizedEventually] [Fact DepthFunctionProperties] [Fact TwistFunctionsNonempty]
    [Fact ExistsNeckCoordinate] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact ExistsSmoothConvexRamp] [Fact ExistsSmoothAbs] [Fact GluingDictionary] [Fact EventuallyExistsGluingData] [Fact CollarConditions] [Fact CoveringConditions]
    [Fact RegularityConditions] [Fact SheetNormalForm] [Fact LatticeDiskNormalForm] [Fact CuspConditions] [Fact ReflectionConditions] [Fact NumericalBounds] [Fact ChartConditions] [Fact AreaBoundCondition]
    [Fact UniformAreaBound] : MonopoleEquations.BubbleGluing.EventuallyExistsBaseGeometry := by
  obtain ⟨tw⟩ := (Fact.out : TwistFunctionsNonempty)
  obtain ⟨G, Gi, hG⟩ := (Fact.out : ExistsNeckCoordinate)
  obtain ⟨ρ, hρ⟩ := (Fact.out : RegularizedMaxSecondDerivSumGeMin).1
  obtain ⟨ψ, hψ⟩ := (Fact.out : ExistsSmoothConvexRamp)
  obtain ⟨sm, hsm⟩ := (Fact.out : ExistsSmoothAbs)
  have hev : EventuallyInChoiceOrder fun P => P.StandardHypotheses ∧ P.HasUniformTimeCharts ∧ P.HasEndCharts ∧ P.HasLocalEndModel :=
    (Fact.out : EventuallyStandard).and ((Fact.out : CoordinateConditionEventually).and ((Fact.out : EnergyConditionEventually).and (Fact.out : EndLocalizedEventually)))
  unfold MonopoleEquations.BubbleGluing.EventuallyExistsBaseGeometry
  filter_upwards [hev, (Fact.out : DepthFunctionProperties)] with c hc hdb
  have h0 := eventually_sequentialChoiceFilter_iff.1 (hc tw G Gi ρ ψ sm hG hρ hψ hsm)
  obtain ⟨l0, h0⟩ := h0.exists
  obtain ⟨ss, h0⟩ := h0.exists
  obtain ⟨Mc, h0⟩ := h0.exists
  obtain ⟨B0, hstd, hchw, hche, hend⟩ := h0.exists
  generalize hP : (⟨c, tw, G, Gi, ρ, ψ, sm, l0, ss, Mc, B0⟩ : LengthIndependentData) = P at hstd hchw hche hend
  have hPc : P.constants = c := by rw [← hP]
  subst hPc
  obtain ⟨C1, L1, h1⟩ := (Fact.out : CuspConditions) P hstd trivial
  obtain ⟨C2, L2, h2⟩ := (Fact.out : NumericalBounds) P hstd trivial
  obtain ⟨C3, L3, h3⟩ := (Fact.out : ChartConditions) P hstd ⟨hchw, hche⟩
  obtain ⟨C4, L4, h4⟩ := (Fact.out : AreaBoundCondition) P hstd ((Fact.out : UniformAreaBound) P hstd hend)
  refine ⟨max (max (max C1 C2) (max C3 C4)) 1, le_max_right _ _, ?_⟩
  filter_upwards [(Fact.out : EventuallyExistsGluingData) P hstd hdb.1, eventually_ge_atTop (max (max L1 L2) (max L3 L4))]
    with L ⟨g, hgL, hTH⟩ hL
  refine ⟨g, P.collarMapAtDepth g, P.lengthFamily g, hTH.params_eq, hgL, ?_⟩
  generalize hC : max (max (max C1 C2) (max C3 C4)) 1 = C
  have hC1 : C1 ≤ C := hC ▸ ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC2 : C2 ≤ C := hC ▸ ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC3 : C3 ≤ C := hC ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hC4 : C4 ≤ C := hC ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  rw [← hgL] at hL
  have hL1 : L1 ≤ g.depth := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : L2 ≤ g.depth := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : L3 ≤ g.depth := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL4 : L4 ≤ g.depth := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨hcol, hcollar⟩ := (Fact.out : CollarConditions) P g hTH C
  obtain ⟨hcover, hbe23, hbe13, hbeR, hfund⟩ := (Fact.out : CoveringConditions) P g hTH C
  obtain ⟨hsmZ, hsmU, hsmα, hsmb, hconst, hinj, hclosed, hdeck, hendα⟩ := (Fact.out : RegularityConditions) P g hTH C
  obtain ⟨hfold, hfoldRe, hfoldS, hstrip⟩ := (Fact.out : ReflectionConditions) P g hTH C
  obtain ⟨hd_le, hell, hell_mono⟩ := h2 C hC2 g hTH hL2
  exact BaseGeometryConditions.mk hcol ((Fact.out : GluingDictionary) P g hTH).isOpen_cuspComplement hcover hsmZ hsmU hsmα hsmb hd_le hconst hinj hclosed hdeck
    hbe23 hbe13 hbeR ((Fact.out : SheetNormalForm) P g hTH C) ((Fact.out : LatticeDiskNormalForm) P g hTH C) (h1 C hC1 g hTH hL1) hendα hfold
    hfoldRe hfoldS hell hell_mono hstrip hcollar (h3 C hC3 g hTH hL3) hfund (h4 C hC4 g hTH hL4)

instance instFactSphericalBase
    [Fact EventuallyStandard] [Fact CoordinateConditionEventually] [Fact EnergyConditionEventually] [Fact EndLocalizedEventually] [Fact DepthFunctionProperties] [Fact TwistFunctionsNonempty]
    [Fact ExistsNeckCoordinate] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact ExistsSmoothConvexRamp] [Fact ExistsSmoothAbs] [Fact GluingDictionary] [Fact EventuallyExistsGluingData] [Fact CollarConditions] [Fact CoveringConditions]
    [Fact RegularityConditions] [Fact SheetNormalForm] [Fact LatticeDiskNormalForm] [Fact CuspConditions] [Fact ReflectionConditions] [Fact NumericalBounds] [Fact ChartConditions] [Fact AreaBoundCondition]
    [Fact UniformAreaBound] : Fact MonopoleEquations.BubbleGluing.EventuallyExistsBaseGeometry := ⟨eventuallyExistsBaseGeometry_of_conditions⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
