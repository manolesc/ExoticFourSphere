import MonopoleEquations.ControlledCharts.HorizontalNegFaceLogWeightBounds
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.DepthFaceBounds

theorem normalizedPointDepthEstimate [Fact DepthFunctionProperties] [Fact ParameterBoundsHold] [Fact MiddleDomainPropertiesHold] : NormalizedPointDepthEstimate := by
  have hDB := (Fact.out : DepthFunctionProperties)
  filter_upwards [hDB] with c hc
  refine ⟨3 * |c.initialDepth| + 20, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * c.parameters.neckLength), eventually_ge_atTop (1000 * (|c.initialDepth| + 10))]
    with L hT hLb
  intro g hk hgL
  have hadm : g.IsAdmissible := ⟨hk ▸ hc.1, by rw [hk, hgL]; exact hT⟩
  refine ⟨hadm, ?_⟩
  intro D p hp hlr hMt hD
  have hPP := (Fact.out : ParameterBoundsHold) g hadm
  have hMtA := (Fact.out : MiddleDomainPropertiesHold) g hadm
  have hS : p ∈ g.tubeStrip D 50 := (hMtA.mem_middleDomain_iff_mem_tubeStrip D p hlr).1 ⟨hp, hMt⟩
  have hL0 : 0 < g.depth := by linarith [hPP.depth_ge]
  have hs := abs_nonneg c.initialDepth
  have hs' := le_abs_self c.initialDepth
  subst hgL
  have hq2 : p.2 ≠ 0 := hS.2.1
  have hq3 : p.2 ≠ 1 := hS.2.2.1
  have hbig : c.initialDepth + 1 < g.depth / 10 - 3 ∧ g.depth / 100 ≤ g.depth / 10 - 3 := by constructor <;> linarith
  cases D with
  | horizontalDeck => exact absurd rfl hD
  | horizontalNeg =>
    obtain ⟨n1, n2, n3, low, bd⟩ := tubeLogWeight_bounds_horizontalNeg g hPP c p hS
    refine ⟨⟨n1, n2, n3, by linarith [low (depthThreshold c.parameters)]⟩, by linarith [low c.initialDepth], ?_⟩
    rw [if_pos rfl]; exact bd
  | horizontal =>
    obtain ⟨n1, n2, low, bd⟩ := tubeLogWeight_bounds_horizontal_faces g hL0 c .horizontal (Or.inl rfl) p hS
    refine ⟨⟨n1, n2 ▸ hq2, n2 ▸ hq3, by linarith [low (depthThreshold c.parameters)]⟩, by linarith [low c.initialDepth], ?_⟩
    rw [if_neg (by decide), bd]; simp; linarith
  | horizontalNegDeck =>
    obtain ⟨n1, n2, low, bd⟩ := tubeLogWeight_bounds_horizontal_faces g hL0 c .horizontalNegDeck (Or.inr rfl) p hS
    refine ⟨⟨n1, n2 ▸ hq2, n2 ▸ hq3, by linarith [low (depthThreshold c.parameters)]⟩, by linarith [low c.initialDepth], ?_⟩
    rw [if_neg (by decide), bd]; simp; linarith
  | verticalInvDeck =>
    obtain ⟨n1, n2, low, bd⟩ := tubeLogWeight_bounds_verticalInvDeck g hL0 c p hS
    refine ⟨⟨n1, n2 ▸ hq2, n2 ▸ hq3, by linarith [low (depthThreshold c.parameters)]⟩, by linarith [low c.initialDepth], ?_⟩
    rw [if_neg (by decide), sub_zero]; linarith
  | vertical =>
    obtain ⟨n1, n2, low, bd⟩ := tubeLogWeight_bounds_vertical_faces g hL0 c .vertical (Or.inl rfl) p hS
    refine ⟨⟨n1, n2 ▸ hq2, n2 ▸ hq3, by linarith [low (depthThreshold c.parameters)]⟩, by linarith [low c.initialDepth], ?_⟩
    rw [if_neg (by decide), sub_zero]; linarith
  | verticalDeck =>
    obtain ⟨n1, n2, low, bd⟩ := tubeLogWeight_bounds_vertical_faces g hL0 c .verticalDeck (Or.inr (Or.inl rfl)) p hS
    refine ⟨⟨n1, n2 ▸ hq2, n2 ▸ hq3, by linarith [low (depthThreshold c.parameters)]⟩, by linarith [low c.initialDepth], ?_⟩
    rw [if_neg (by decide), sub_zero]; linarith
  | verticalInv =>
    obtain ⟨n1, n2, low, bd⟩ := tubeLogWeight_bounds_vertical_faces g hL0 c .verticalInv (Or.inr (Or.inr rfl)) p hS
    refine ⟨⟨n1, n2 ▸ hq2, n2 ▸ hq3, by linarith [low (depthThreshold c.parameters)]⟩, by linarith [low c.initialDepth], ?_⟩
    rw [if_neg (by decide), sub_zero]; linarith

instance instFactNormalizedPointDepthEstimate [Fact DepthFunctionProperties] [Fact ParameterBoundsHold] [Fact MiddleDomainPropertiesHold] :
    Fact NormalizedPointDepthEstimate := ⟨normalizedPointDepthEstimate⟩

end MonopoleEquations.BubbleGluing
