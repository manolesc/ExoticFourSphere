import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.CollarGeometryConstruction
open MonopoleEquations.BubbleGluing

theorem admissibleChartAt_mono {Y : Type} {U : Set RealFourSpace} {pr : RealFourSpace → Y} {e : Frame} {f ρ τ ζ : RealFourSpace → ℝ} {nj : RealFourSpace → Prop}
    {u : RealFourSpace} {C C' R W ε : ℝ} (h : C ≤ C') (q : AdmissibleChartAt U pr e f ρ τ ζ nj u C R W ε) :
    AdmissibleChartAt U pr e f ρ τ ζ nj u C' R W ε := by
  obtain ⟨φ, e', h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := q
  exact ⟨φ, e', h0, h1, h2, h3, h4, fun x hx => ⟨(h5 x hx).1.trans h, fun j hj => ((h5 x hx).2 j hj).trans h⟩,
    fun x hx j hj => (h6 x hx j hj).trans h, fun x hx j hj => (h7 x hx j hj).trans h, h8.trans h, h9, h10, h11⟩

theorem exists_collarGeometry_with_collarEnd (a : DeformationData) (C₁ C' Cq Cv : ℝ) (ok : a.IsAdmissible C₁) (hL : 2 ≤ a.depth) (hC' : 1 ≤ C') (hC : a.constant ≤ C')
    (hq : Cq ≤ C') (hv : Cv ≤ C') (rm : CutoffFunctionProperties) (sch : ScheduleProperties a) (tau : TimeCutoffProperties a) (sm : SmoothnessCondition a) (inv : InvarianceCondition a)
    (htube : TubePotentialModelCondition a) (pr : ProngChartCondition a) (num : ConstantInequalities a) (qa : AdmissibleChartsCondition a Cq) (vol : VolumeBoundOnFundamentalDomains a Cv) (ψ : RealFourSpace → RealFourSpace)
    (eT : IsEndpointChart a ψ) (eG : ∀ y ∈ truncatedSlab a.defaultRadius, 3 < evenCoordsNorm y → ψ y ∈ a.domainAwayFromTube ∧ ∃ sg,
      CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (a.periodScale 1) (a.angularPeriod 1)) (a.pulledBackFrame 1) (fun _ => a.productOffsetAlongPath 1) (a.pulledBackLogVolumeRatio 1) ψ sg y ∧
        a.timeFunction 1 (ψ y) = a.timeOfRadius (evenCoordsNorm y) ∧ a.cutoff 1 (ψ y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y)) :
    ∃ G : CollarGeometry a.constantData.constants a.constantData.gluing a.collar a.baseConstant C' a.capRadius a.eta, Nonempty (CollarEndChart G a.theta) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := ok.domain_estimate a.collar ok.isAdaptedExtendedCollar
  obtain ⟨t1, t2, t3, hτinv, t5, t6, t7, t8⟩ := tau
  obtain ⟨s1, s2, s3, s4⟩ := sm
  obtain ⟨_, _, hl, hep, hf0, ht0, _, _, _, hs⟩ := sch
  obtain ⟨n1, n2, ⟨n3a, n3b⟩, ⟨n4a, n4b, n4c, n4d⟩, ⟨n5a, n5b⟩, n6⟩ := num
  have hL0 : 0 < a.depth := by linarith
  have lpos : ∀ s, 0 < a.periodScale s := fun s => lt_of_lt_of_le (by positivity) (hs s).2.2.2.2.2.2.2.2.2.1
  have ep1 : ∀ s, a.angularPeriod s ≤ 1 := fun s => (hs s).2.2.2.2.2.2.2.2.2.2.2.2.1.trans
    (by rw [div_le_one hL0]; exact hL)
  have hT := rm.timeProfile_properties a (by linarith [ok.constant_bounds.2.2.1]) ok.constant_bounds.2.2.2.2.1
  let G : CollarGeometry a.constantData.constants a.constantData.gluing a.collar a.baseConstant C' a.capRadius a.eta :=
    { chartDomain := a.domainAwayFromTube, fundamentalDomain := a.innerRegion, frame := a.pulledBackFrame, potential := a.pulledBackLogVolumeRatio, levelFunction := a.timeFunction, cutoff := a.cutoff, weight := a.weight, volumeBound := a.cutoffWeight, modelChartLevel := a.baseTime,
      prongLevel := -9 / 2, prongPotential := a.productOffsetAlongPath, prongLength := a.periodScale, prongEpsilon := a.angularPeriod
      isOpen_chartDomain := d1, fundamentalDomain_subset := d2, exists_hasExtendedCoverCoords_depth_gt := d3, exists_hasExtendedCoverCoords_not_mem_modelFrameRegion := d4
      evenCoordsNorm_gt_of_isDeckOrFoldRelated := fun x hx y hy hr =>
        (show x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing ∧ ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → 3 < evenCoordsNorm y from hx).2 y hy hr
      contDiffOn_and_isInvertible := ⟨s1, s2, s3, hτinv, t5, ht0, hf0, hl, hep⟩
      parameter_bounds := fun s => ⟨lpos s, (hs s).2.2.2.2.2.2.2.2.2.2.1.trans (by norm_num),
        (hs s).2.2.2.2.2.2.2.2.2.2.2.1, ep1 s, (hs s).2.2.2.2.2.2.2.2.2.2.2.2.2.trans hC,
        fun x hx => ⟨(t6 s x hx).1, (t6 s x hx).2.1⟩⟩
      exists_carry_of_rel := fun x hx x' hx' hr => by
        obtain ⟨φ, sg, h1, h2, h3⟩ := inv x hx x' hx' hr
        exact ⟨φ, sg, h1, h2, fun s => ⟨h3 s, ((t6 s x hx).2.2.2.1 x' hx' hr).1,
          ((t6 s x hx).2.2.2.1 x' hx' hr).2⟩⟩
      exists_deepLocus_carry_of_mem := fun x hx b hb hu => by
        obtain ⟨D, p, hp, φ, sg, h1, h2, h3, h4, h5⟩ := htube x hx b hb hu
        exact ⟨D, p, hp, φ, sg, h1, h2, h3, h4, fun s => ⟨h5 s, ((t6 s x hx).2.2.2.2 (d6 x hx b hb hu)).1,
          ((t6 s x hx).2.2.2.2 (d6 x hx b hb hu)).2⟩⟩
      mem_and_carry_of_three_lt_radius := fun y hy hr => by
        obtain ⟨sg, hsg⟩ := pr y hy hr
        exact ⟨d5 y hy hr, sg, fun s => ⟨hsg s, (t7 s y hy hr).1, (t7 s y hy hr).2⟩⟩
      mem_centres_or_exists_relAfterWalls := d7
      weight_bounds := fun s hs' => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := n1 s hs'
        exact ⟨a1, a2, a3, a4, a5, t8 s⟩
      startTime_zero_eq_and_le_neg_four := ⟨n2, by norm_num⟩
      cutoff_eq_one_of_neg_two_le := fun s x hx => (t6 s x hx).2.2.1
      chartConditions_of_le := fun s hs' x hx hτ => admissibleChartAt_mono hq (qa s hs' x hx (Or.inl hτ) a.capRadius)
      chartConditions_zero := fun R' x hx => admissibleChartAt_mono hq (qa 0 ⟨le_rfl, zero_le_one⟩ x hx (Or.inr rfl) R')
      exists_measurable_volume_domains := fun s hs' => by
        obtain ⟨D, D', m1, m2, u1, u2, c1, c2, i1, i2⟩ := vol s hs'
        exact ⟨D, D', m1, m2, u1, u2, fun x hx _ => c1 x hx, c2, i1.trans (ENNReal.ofReal_le_ofReal hv), i2⟩ }
  refine ⟨G, ⟨⟨a.defaultRadius, a.radiusOffset, a.timeOfRadius, ψ, ⟨n3a, n3b⟩, ⟨n4a, n4b, n4c, ?_⟩, hT.2.1,
    ⟨n5a, n5b, hT.2.2.1.ge, hT.2.2.2.1⟩, eT.1, eT.2.2.1, eT.2.2.2.1, eT.2.2.2.2.1,
    fun y hy hr => eG y hy hr, ⟨n6, eT.2.2.2.2.2⟩⟩⟩⟩
  show a.cutoffWeight 1 ≤ C' * (a.periodScale 1 * a.angularPeriod 1)
  rw [n4d]
  have := (hs 1).2.2.2.2.2.2.2.2.2.2.2.1
  have := lpos 1
  positivity

end MonopoleEquations.CollarGeometryConstruction

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CollarGeometryConstruction

theorem existsCollarGeometry_of_conditions [Fact SchedulePropertiesHold] [Fact TimeCutoffPropertiesHold] [Fact SmoothnessConditionHolds] [Fact InvarianceConditionHolds] [Fact TubePotentialModelConditionHolds] [Fact ProngChartConditionHolds] [Fact ConstantInequalitiesHold]
    [Fact UniformQuotientBound] [Fact UniformVolumeBoundOnFundamentalDomains] [Fact ExistsEndpointChart] [Fact EndpointChartCarriesFrame] [Fact CutoffFunctionProperties] : ExistsCollarGeometry := by
  have hall := (((((((((Fact.out : SchedulePropertiesHold).and_const (Fact.out : TimeCutoffPropertiesHold)).and_const (Fact.out : SmoothnessConditionHolds)).and_const
    (Fact.out : InvarianceConditionHolds)).and_const (Fact.out : TubePotentialModelConditionHolds)).and_const (Fact.out : ProngChartConditionHolds)).and_const (Fact.out : ConstantInequalitiesHold)).and_const
    (Fact.out : ExistsEndpointChart)).and_const (Fact.out : EndpointChartCarriesFrame))
  intro c κ CB Ks C C₁
  obtain ⟨A0, -, h0⟩ := hall c κ CB Ks C C₁
  obtain ⟨Aq, -, hq⟩ := (Fact.out : UniformQuotientBound) c κ CB Ks C C₁
  obtain ⟨Av, -, hv⟩ := (Fact.out : UniformVolumeBoundOnFundamentalDomains) c κ CB Ks C C₁
  refine ⟨max (max 1 C) (max Aq Av), le_trans (le_max_left _ _) (le_max_left _ _), fun R C₀ η θ => ?_⟩
  filter_upwards [h0 R C₀ η θ, hq R C₀ η θ, hv R C₀ η θ] with R₁ g0 gq gv
  filter_upwards [g0, gq, gv, eventually_ge_atTop (2 : ℝ)] with L k0 kq kv hL a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sch, tau⟩, sm⟩, inv⟩, htube⟩, pr⟩, num⟩, ⟨ψ, eT⟩⟩, eG⟩ :=
    k0 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  exact exists_collarGeometry_with_collarEnd a C₁ _ Aq Av ok (e11 ▸ hL) (le_trans (le_max_left _ _) (le_max_left _ _))
    (by rw [e5]; exact le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
    (Fact.out : CutoffFunctionProperties) sch tau sm inv htube pr num (kq a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok)
    (kv a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok) ψ eT (eG ψ eT)

instance instFactExistsCollarGeometry
    [Fact SchedulePropertiesHold] [Fact TimeCutoffPropertiesHold] [Fact SmoothnessConditionHolds] [Fact InvarianceConditionHolds] [Fact TubePotentialModelConditionHolds] [Fact ProngChartConditionHolds] [Fact ConstantInequalitiesHold]
    [Fact UniformQuotientBound] [Fact UniformVolumeBoundOnFundamentalDomains] [Fact ExistsEndpointChart] [Fact EndpointChartCarriesFrame] [Fact CutoffFunctionProperties] : Fact ExistsCollarGeometry := ⟨existsCollarGeometry_of_conditions⟩

end MonopoleEquations.BubbleGluing

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CollarGeometryConstruction

theorem existsCollarWithEndChart_of_conditions [Fact ExistsCollarGeometry] [Fact EventuallyExistsBaseGeometry] [Fact EventuallyCollarGeometry] [Fact ExistsWideCollar] [Fact StepFunctionPairExists] [Fact BaseHeightSpec]
    [Fact DepthCompatibilitySpec] [Fact GeometricChartSpec] [Fact DeckFoldRelationSpec] [Fact CollarDomainSpec] [Fact DepthFunctionProperties] [Fact CutoffFunctionProperties] : ExistsCollarWithEndChart := by
  obtain ⟨K₀, hK₀, hsp⟩ := (Fact.out : CutoffFunctionProperties).exists_iteratedDeriv_smoothStep_log_le
  obtain ⟨S⟩ := (Fact.out : StepFunctionPairExists)
  filter_upwards [(Fact.out : EventuallyExistsBaseGeometry), (Fact.out : EventuallyCollarGeometry), (Fact.out : BaseHeightSpec), (Fact.out : DepthCompatibilitySpec),
    (Fact.out : GeometricChartSpec), (Fact.out : DeckFoldRelationSpec), (Fact.out : CollarDomainSpec), (Fact.out : DepthFunctionProperties)]
    with c hB hG hH hZ hDp hR hDm hDB
  obtain ⟨CB, hCB, hCBev⟩ := hB
  obtain ⟨κ, hκ, hκ0⟩ := (hG.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 ^ 8 by norm_num))).exists
  obtain ⟨C, hC, hGL⟩ := hκ CB (max 1 (K₀ * CB)) hCB (le_max_left _ _)
  obtain ⟨C₁, hC₁, hHL⟩ := hH
  obtain ⟨_, _, hZL⟩ := hZ
  obtain ⟨_, _, hDpL⟩ := hDp
  obtain ⟨_, _, hRL⟩ := hR
  obtain ⟨_, _, hDmL⟩ := hDm
  obtain ⟨C', hC', hP⟩ := (Fact.out : ExistsCollarGeometry) c κ CB (max 1 (K₀ * CB)) C C₁
  refine ⟨C', hC', fun C₀ R η θ hR0 hη hθ => ?_⟩
  obtain ⟨R₁, hR₁⟩ := (hP R C₀ η θ).exists
  have hA : 1 ≤ c.lengthOffset := hDB.2.2.1
  filter_upwards [hR₁, hCBev, hGL, hHL, hZL, hDpL, hRL, hDmL,
    eventually_ge_atTop (max (max 3 (1000 * c.parameters.neckLength)) (max (1000 * c.lengthOffset) CB))]
    with L hPL hb hgeo hh hz hdp hrl hdm hLb
  obtain ⟨g, D, B, hk, hgL, bg⟩ := hb
  have l3 : 3 ≤ g.depth := by rw [hgL]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLb)
  have gok : g.IsAdmissible := ⟨hk ▸ hDB.1, by
    rw [hk, hgL]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLb)⟩
  obtain ⟨beok, ⟨X, hXD, xok⟩, σ₁, hσ₁, hell⟩ := (Fact.out : ExistsWideCollar) c g D B CB hA
    (by rw [hgL]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLb)) bg
    (by rw [hgL]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLb))
  let a : DeformationData := ⟨⟨c, g, B, κ⟩, S, X, CB, max 1 (K₀ * CB), C, R, R₁, C₀, η, θ, σ₁⟩
  have hlog : 0 < Real.log g.depth := Real.log_pos (by linarith)
  have ok : a.IsAdmissible C₁ :=
    { gluing_isAdmissible := gok, gluing_params_eq_parameters := hk
      constant_bounds := ⟨hCB, le_max_left _ _, hC, hC₁, hR0, hη, hθ, hA, hκ0.1, hκ0.2.le⟩
      baseGeometry := by show BaseGeometry c g X.collarMap B CB; rw [hXD]; exact bg
      geometricChartProperties := by show GeometricChartProperties ⟨c, g, B, κ⟩ X.collarMap CB (max 1 (K₀ * CB)) C; rw [hXD]; exact hgeo g D B hk hgL gok bg
      isAdaptedExtendedCollar := xok
      mem_Icc_and_periodScale_eq_inv := ⟨hσ₁, hell⟩
      abs_iteratedDeriv_le := fun s t₀ ht₀ t ht j hj1 hj2 => by
        show |iteratedDeriv j (fun t => B.deformationTime * (1 - staggeredStep 1 s) *
          smoothStep (2 * Real.log (t₀ * t / g.depth ^ 3) / Real.log g.depth)) t| ≤ max 1 (K₀ * CB)
        rw [iteratedDeriv_const_mul_field, abs_mul]
        have h1 := hsp g.depth l3 t₀ ht₀ t ht j hj1 hj2
        have s0 : 0 ≤ staggeredStep 1 s := Real.smoothTransition.nonneg _
        have s1 : staggeredStep 1 s ≤ 1 := Real.smoothTransition.le_one _
        have d1 : 1 ≤ B.deformationTime := bg.threshold_margin_bounds.1
        have d2 : B.deformationTime ≤ CB * Real.log g.depth := bg.threshold_margin_bounds.2.1
        have e1 : |B.deformationTime * (1 - staggeredStep 1 s)| ≤ CB * Real.log g.depth := by
          rw [abs_of_nonneg (by nlinarith)]; nlinarith
        calc |B.deformationTime * (1 - staggeredStep 1 s)| * |iteratedDeriv j
              (fun t => smoothStep (2 * Real.log (t₀ * t / g.depth ^ 3) / Real.log g.depth)) t|
            ≤ (CB * Real.log g.depth) * (K₀ / Real.log g.depth) :=
              mul_le_mul e1 h1 (abs_nonneg _) (by positivity)
          _ = K₀ * CB := by field_simp
          _ ≤ max 1 (K₀ * CB) := le_max_right _ _
      lowest_order_estimate := hh g hk hgL B.depth beok
      zero_depth_estimate := hz g hk hgL B.depth beok
      depth_estimate := hdp g hk hgL B.depth beok
      relative_estimate := hrl g hk hgL B.depth beok
      domain_estimate := hdm g hk hgL B.depth beok }
  obtain ⟨G, hG⟩ := hPL a rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hgL ok
  exact ⟨g, hk, hgL, X, G, hG⟩

instance instFactAllCollarProperties
    [Fact ExistsCollarGeometry] [Fact EventuallyExistsBaseGeometry] [Fact EventuallyCollarGeometry] [Fact ExistsWideCollar] [Fact StepFunctionPairExists] [Fact BaseHeightSpec]
    [Fact DepthCompatibilitySpec] [Fact GeometricChartSpec] [Fact DeckFoldRelationSpec] [Fact CollarDomainSpec] [Fact DepthFunctionProperties] [Fact CutoffFunctionProperties] :
    Fact ExistsCollarWithEndChart := ⟨existsCollarWithEndChart_of_conditions⟩

end MonopoleEquations.BubbleGluing
