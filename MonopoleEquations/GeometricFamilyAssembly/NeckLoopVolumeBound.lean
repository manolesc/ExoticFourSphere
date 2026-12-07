import MonopoleEquations.GeometricFamilyAssembly.NeckSideChartConditions
import MonopoleEquations.GeometricFamilyAssembly.LineArrangementComplement
import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing.NeckCharts
variable {c : ConstantChoice} {g : GluingData}

def annulusProdBox (A x : ℝ) : Set ComplexTwoSpace := {p | Real.exp (-(3 * x - A)) ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ Real.exp (-(x - A)) ∧
  |p.2.re| ≤ 1 / 10 ∧ 1 ≤ |p.2.im| ∧ |p.2.im| ≤ 11 / 10}

theorem isCompact_annulusProdBox (A x : ℝ) : IsCompact (annulusProdBox A x) := by
  have c1 : Continuous fun p : ComplexTwoSpace => ‖p.1‖ := by fun_prop
  have c2 : Continuous fun p : ComplexTwoSpace => |p.2.re| := by fun_prop
  have c3 : Continuous fun p : ComplexTwoSpace => |p.2.im| := by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const c1).inter
    ((isClosed_le c1 continuous_const).inter ((isClosed_le c2 continuous_const).inter
    ((isClosed_le continuous_const c3).inter (isClosed_le c3 continuous_const))))) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ComplexTwoSpace)) (r := max (Real.exp (-(x - A))) 2)).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max hp.2.1 (by linarith [Complex.norm_le_abs_re_add_abs_im p.2, hp.2.2.1, hp.2.2.2.2])

theorem isNearPlusMinusI_and_ne_zero_of_mem_annulusProdBox (X : ConstantChoiceConditions c) {p : ComplexTwoSpace} (hp : p ∈ annulusProdBox c.lengthOffset (c.lengthOffset + c.terminalDepth + 3)) :
    IsNearPlusMinusI p.2 ∧ p.1 ≠ 0 ∧ c.initialDepth + 1 < -logNorm p.1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have n : 0 < ‖p.1‖ := (Real.exp_pos _).trans_le h1
  have := (Real.log_le_iff_le_exp n).mpr h2
  exact ⟨⟨by linarith, by linarith, by linarith⟩, norm_pos_iff.mp n, by unfold logNorm; linarith [X.initialDepth_le_terminalDepth]⟩

def neckInteriorRegion (c : ConstantChoice) (g : GluingData) : Set RealFourSpace := {u | u ∈ neckSlabRegion c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) ∧ c.terminalDepth + 2 < -u 0 ∧
  -u 0 < 2 * g.depth - (c.terminalDepth + 2)}

theorem isAdmissibleNeckPoint_of_mem_neckInteriorRegion {u : RealFourSpace} (hu : u ∈ neckInteriorRegion c g) : (-u 0 < g.depth + 1 → IsAdmissibleNeckPoint c g true (realFourSpaceToComplexPair u)) ∧
    (g.depth - 1 < -u 0 → IsAdmissibleNeckPoint c g false (realFourSpaceToComplexPair u)) := by
  have := (bounds_of_mem_neckRegion (z := realFourSpaceToComplexPair u) (by rw [complexPairToRealFourSpace_realFourSpaceToComplexPair]; exact hu.1)).1
  exact ⟨fun h => ⟨this, hu.2.1, hu.2.2, h⟩, fun h => ⟨this, hu.2.1, hu.2.2, h⟩⟩

def nearSide (g : GluingData) (u : RealFourSpace) : Bool := decide (-u 0 < g.depth)

theorem isAdmissibleNeckPoint_side {u : RealFourSpace} (hu : u ∈ neckInteriorRegion c g) : IsAdmissibleNeckPoint c g (nearSide g u) (realFourSpaceToComplexPair u) := by
  unfold nearSide
  by_cases h : -u 0 < g.depth
  · simp only [h, decide_true]; exact (isAdmissibleNeckPoint_of_mem_neckInteriorRegion hu).1 (by linarith)
  · simp only [h, decide_false]; exact (isAdmissibleNeckPoint_of_mem_neckInteriorRegion hu).2 (by linarith [not_lt.mp h])

theorem neckRegion_subset_neckInteriorRegion (hA : 1 ≤ c.lengthOffset) (h3 : 0 ≤ c.terminalDepth) : neckRegion c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) (c.lengthOffset + c.terminalDepth + 3) ⊆ neckInteriorRegion c g := by
  rintro u ⟨h0, h1, -, ⟨a, b⟩, d, e⟩
  refine ⟨⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    by linarith, by linarith⟩

theorem one_le_exp_mul_abs_det_fderiv_sideChart [Fact LogAbsDetFDerivPullbackProperties] (X : ConstantChoiceConditions c) {B : ℝ} {b : Bool} {z : ComplexTwoSpace} (h : IsAdmissibleNeckPoint c g b z)
    (hB : -B ≤ logAbsDetFDeriv (tubeChart c.parameters (sideFace b)) (sideExp g b z)) [Fact HolomorphicMapCalculus] {y : ℝ} (hy : -y ≤ logNorm (sideExp g b z).1) :
    1 ≤ Real.exp (B + 2 * y) * |(fderiv ℝ (realMapOfComplexPairMap (sideChart c g b)) (complexPairToRealFourSpace z)).det| := by
  have LJ := (Fact.out : LogAbsDetFDerivPullbackProperties)
  obtain ⟨w1, w2, w3, w4, -⟩ := h.sideExp_bounds X
  obtain ⟨-, -, -, -, hol⟩ := X.mem_deepLocus_of_initialDepth_lt_neg_logNorm _ w1 _ w2 w3 (by linarith [X.initialDepth_le_terminalDepth])
  have l1 := (LJ.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ _ _ (isHolomorphicWithSignAt_sideExp (g := g) b z)).1
  have l2 := (LJ.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ _ _ hol).1
  have l3 := (LJ.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ _ _ (LJ.isHolomorphicWithSignAt_comp _ _ _ _ _ (isHolomorphicWithSignAt_sideExp (g := g) b z) hol)).1
  obtain ⟨E, hE⟩ := (LJ.isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ l3).2.2
  have ne : (fderiv ℝ (realMapOfComplexPairMap (sideChart c g b)) (complexPairToRealFourSpace z)).det ≠ 0 := by
    rw [sideChart, ← hE]; exact E.toLinearEquiv.isUnit_det'.ne_zero
  have e1 : logAbsDetFDeriv (sideExp g b) z = 2 * logNorm (sideExp g b z).1 := by
    cases b
    · exact logJac_gluedExpFirst g z
    · exact logAbsDetFDeriv_expFirst z
  have e2 := (LJ.logAbsDetFDeriv_comp _ _ _ l1 l2).1
  rw [LJ.det_fderiv_real_eq_det_fderiv, realFourSpaceToComplexPair_complexPairToRealFourSpace] at ne ⊢
  rw [← Real.exp_log (abs_pos.mpr ne), ← Real.exp_add]
  refine Real.one_le_exp ?_
  have : Real.log |(fderiv ℝ (sideChart c g b) z).det| = logAbsDetFDeriv (tubeChart c.parameters (sideFace b) ∘ sideExp g b) z := rfl
  linarith
end MonopoleEquations.BubbleGluing.NeckCharts

namespace MonopoleEquations.BubbleGluing
open NeckCharts
theorem neckLoop_map_le_volume [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact TubeChartProperties] [Fact PotentialsSmooth] [Fact PotentialZeroPosDef] [Fact ProfileFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties]
    [Fact FaceSymmetryProperties] [Fact BubbleGluing.CarriesFrameFunctionProperties] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] [Fact OrthogonalComplexStructureFacts] [Fact FrameOfMetricCalculus]
    [Fact PotentialFrameConnectionForm] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TruncatedHeightProperties]
    [Fact AdmissiblePushMonotone] : ExistsLoopThroughInterface := by
  have : Fact NeckPotentialBounds := ⟨neckPotential_bounds⟩
  filter_upwards [eventually_constantChoiceConditions, (Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), (Fact.out : PotentialsSmooth), (Fact.out : PotentialZeroPosDef)]
    with c X DB LA PS P0
  have pc := DB.1
  clear DB
  obtain ⟨LE, hE, hC⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have cE : Continuous complexPairToRealFourSpace := hE ▸ LE.continuous
  have sC : ContDiff ℝ ∞ realFourSpaceToComplexPair := hC ▸ LE.symm.contDiff
  have h3 : 0 ≤ c.terminalDepth := by linarith [X.one_le_initialDepth, X.initialDepth_le_terminalDepth]
  have hA := X.one_le_lengthOffset
  set x := c.lengthOffset + c.terminalDepth + 3 with hx
  have dS : ∀ b, ∀ p ∈ annulusProdBox c.lengthOffset x, p ∈ tubeDomain c.parameters (sideFace b) ∧ IsSmoothLocalDiffeomorphAt (tubeChart c.parameters (sideFace b)) p := fun b p hp => by
    obtain ⟨a1, a2, a3⟩ := isNearPlusMinusI_and_ne_zero_of_mem_annulusProdBox X hp
    have := (X.mem_deepLocus_of_initialDepth_lt_neg_logNorm (sideFace b) (by cases b <;> simp [sideFace, IsNeckFace]) p a1 a2 a3).2.1
    exact ⟨this, (pc.tubesAreOpenCharts _).2.2.2 p this⟩
  have cS : ∀ b, IsCompact (complexPairToRealFourSpace '' (tubeChart c.parameters (sideFace b) '' annulusProdBox c.lengthOffset x)) := fun b =>
    ((isCompact_annulusProdBox _ _).image_of_continuousOn fun p hp =>
      (dS b p hp).2.contMDiffAt.continuousAt.continuousWithinAt).image cE
  obtain ⟨B, hB⟩ : ∃ B, ∀ b, ∀ p ∈ annulusProdBox c.lengthOffset x, -B ≤ logAbsDetFDeriv (tubeChart c.parameters (sideFace b)) p := by
    have k : ∀ b, ∃ B, ∀ p ∈ annulusProdBox c.lengthOffset x, B ≤ logAbsDetFDeriv (tubeChart c.parameters (sideFace b)) p := fun b => by
      obtain ⟨B, hB⟩ := (isCompact_annulusProdBox c.lengthOffset x).bddBelow_image (f := logAbsDetFDeriv (tubeChart c.parameters (sideFace b))) fun p hp =>
        ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ (dS b p hp).2).1.self_of_nhds.continuousAt.continuousWithinAt
      exact ⟨B, fun p hp => hB ⟨p, hp, rfl⟩⟩
    obtain ⟨B1, h1⟩ := k true; obtain ⟨B2, h2⟩ := k false
    refine ⟨-min B1 B2, fun b p hp => ?_⟩
    cases b
    · linarith [h2 p hp, min_le_right B1 B2]
    · linarith [h1 p hp, min_le_left B1 B2]
  refine ⟨complexPairToRealFourSpace '' genericLocus, _, lineArrangementComplement_isOpenConnected.1, lineArrangementComplement_isOpenConnected.2, (cS true).union (cS false), ?_, fun K hK h0 hW C₁ => ?_⟩
  · rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) <;> exact ⟨_, (pc.tubesAreOpenCharts _).2.1 (dS _ p hp).1, rfl⟩
  have KM : ∀ z ∈ K, realFourSpaceToComplexPair z ∈ genericLocus := fun z hz => by obtain ⟨u, hu, rfl⟩ := hW hz; rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  obtain ⟨mK, mK0, hmK⟩ := exists_lt_relativeNormalSize_of_isCompact pc (hK.image sC.continuous) (image_subset_iff.mpr KM)
  obtain ⟨S, hS⟩ : ∃ S, ∀ z ∈ K, ∀ D, c.depth D (realFourSpaceToComplexPair z) ≤ S := by
    obtain ⟨S, hS⟩ := hK.bddAbove_image (f := fun z => ∑ D, c.depth D (realFourSpaceToComplexPair z)) (continuousOn_finsetSum _ fun D _ z hz =>
      (((LA D).1 _ (KM z hz)).1.self_of_nhds.continuousAt.comp sC.continuous.continuousAt).continuousWithinAt)
    exact ⟨S, fun z hz D => (Finset.single_le_sum (f := fun D => c.depth D (realFourSpaceToComplexPair z))
      (fun D _ => ((LA D).1 _ (KM z hz)).2.1) (Finset.mem_univ D)).trans (hS ⟨z, hz, rfl⟩)⟩
  obtain ⟨Cc, Cc1, hCc⟩ := exists_bound_coframe_volumeDensity_potentialFrame (u := fun t => c.potential t ∘ realFourSpaceToComplexPair) hK (fun z hz => by
    have := (PS.2.1 0 le_rfl).2.2.2 (realFourSpaceToComplexPair z) ⟨KM z hz, fun D => ⟨by norm_num, fun _ _ => by norm_num⟩⟩
    have s : ContDiff ℝ ∞ fun w : ℝ × RealFourSpace => (w.1, realFourSpaceToComplexPair w.2) := contDiff_fst.prodMk (sC.comp contDiff_snd)
    exact ((s.continuous.continuousAt (x := (0, z))).eventually this).mono fun y hy => hy.comp y s.contDiffAt)
    fun z hz => by have := (P0 _ (KM z hz)).1; rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
  obtain ⟨C, C1, C2, C3⟩ : ∃ C : ℝ, Cc ≤ C ∧ 10 ≤ C ∧ Real.exp (B + 2 * (3 * x - c.lengthOffset)) ≤ C :=
    ⟨max Cc (max 10 _), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨600 * C, fun C' hC' => ?_⟩
  have t1 : Tendsto (scaleParameter c) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop two_pos))
  have t2 : Tendsto (fun L : ℝ => Real.exp (-L / 100)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num))
  filter_upwards [t1.eventually hCc, t2.eventually (eventually_lt_nhds mK0), eventually_ge_atTop (4 * x + |S|),
    (show Tendsto errorZoneDepth atTop atTop from tendsto_rpow_atTop (by norm_num)).eventually_gt_atTop |S|,
    (show Tendsto sixteenthRoot atTop atTop from tendsto_rpow_atTop (by norm_num)).eventually_gt_atTop |S|] with L e1 e2 e3 e4 e5
  rintro g hk rfl hg e f G Y _ _ _ ι F Ω ζ p - ad hp
  have a : GluingDataAssumptions g := ⟨hg, (Fact.out : ParameterBoundsHold) g hg, (Fact.out : TubeStripPropertiesHold) g hg, (Fact.out : NormalizationPropertiesHold) g hg⟩
  have NB := (Fact.out : NeighborPropertiesHold) g hg
  have S0' := abs_nonneg S; have S1 := le_abs_self S
  have far : ∀ z ∈ K, IsFarFromWalls g (realFourSpaceToComplexPair z) := fun z hz => isFarFromWalls_of_relativeNormalSize_gt hg a.normalizedTubeChartProperties a.fromNormalizedProperties ((Fact.out : MiddleDomainPropertiesHold) g hg) (KM z hz)
    fun D q hq e => e2.trans (hk ▸ hmK _ ⟨z, hz, rfl⟩ D q (hk ▸ hq) (hk ▸ e))
  have sh : ∀ z ∈ K, ∀ r, 1 ≤ r → IsShallow c (r * g.depth) (realFourSpaceToComplexPair z) := fun z hz r hr =>
    ⟨by nlinarith [hS z hz .horizontalNeg], by nlinarith [hS z hz .horizontalDeck]⟩
  have KU : ∀ z ∈ K, realFourSpaceToComplexPair z ∈ modelFrameRegion c g 2 (2 / 5) := fun z hz => ⟨mem_middleDomain_of_isFarFromWalls a.fromNormalizedProperties NB (far z hz), sh z hz _ (by norm_num),
    by linarith [hS z hz .horizontalDeck], Or.inl (by linarith [hS z hz .horizontalNeg])⟩
  obtain ⟨op, np⟩ := (Fact.out : NeckPotentialBounds) c.lengthOffset (2 * g.depth + 2 * c.lengthOffset)
  have c0 : Continuous fun u : RealFourSpace => -u 0 := by fun_prop
  have opW : IsOpen (neckInteriorRegion c g) := op.inter ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const))
  let ψ : RealFourSpace → Y := fun u => p (sideChart c g (nearSide g u) (realFourSpaceToComplexPair u))
  have ag : ∀ y ∈ neckInteriorRegion c g, ∀ b, IsAdmissibleNeckPoint c g b (realFourSpaceToComplexPair y) → p (sideChart c g b (realFourSpaceToComplexPair y)) = ψ y := fun y hy b hb => by
    have k : ∀ {b b'}, IsAdmissibleNeckPoint c g b (realFourSpaceToComplexPair y) → IsAdmissibleNeckPoint c g b' (realFourSpaceToComplexPair y) → p (sideChart c g b (realFourSpaceToComplexPair y)) = p (sideChart c g b' (realFourSpaceToComplexPair y)) := by
      have k : IsAdmissibleNeckPoint c g true (realFourSpaceToComplexPair y) → IsAdmissibleNeckPoint c g false (realFourSpaceToComplexPair y) → p (sideChart c g true (realFourSpaceToComplexPair y)) = p (sideChart c g false (realFourSpaceToComplexPair y)) :=
        fun h h' => ((hp _ (h.normalizedTubeChart_eq_sideChart X a hk).2.2.1).2.2 _ (h'.normalizedTubeChart_eq_sideChart X a hk).2.2.1).mpr ⟨_, relAfterSectors_sideChart_left_right X a hk h h'⟩
      intro b b' h h'
      cases b <;> cases b'
      exacts [rfl, (k h' h).symm, k h h', rfl]
    exact k hb (isAdmissibleNeckPoint_side hy)
  have ev : ∀ u ∈ neckInteriorRegion c g, ∀ b, IsAdmissibleNeckPoint c g b (realFourSpaceToComplexPair u) → (p ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap (sideChart c g b) =ᶠ[𝓝 u] ψ := fun u hu b hb => by
    have : ∀ᶠ y in 𝓝 u, IsAdmissibleNeckPoint c g b (realFourSpaceToComplexPair y) ∧ y ∈ neckInteriorRegion c g := by
      cases b
      · exact ((continuousAt_const.eventually_lt c0.continuousAt hb.2.2.2).and (opW.mem_nhds hu)).mono
          fun y hy => ⟨(isAdmissibleNeckPoint_of_mem_neckInteriorRegion hy.2).2 hy.1, hy.2⟩
      · exact ((c0.continuousAt.eventually_lt continuousAt_const hb.2.2.2).and (opW.mem_nhds hu)).mono
          fun y hy => ⟨(isAdmissibleNeckPoint_of_mem_neckInteriorRegion hy.2).1 hy.1, hy.2⟩
    exact this.mono fun y hy => by simpa [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace] using ag y hy.2 b hy.1
  have car := fun u (hu : u ∈ neckInteriorRegion c g) b (hb : IsAdmissibleNeckPoint c g b (realFourSpaceToComplexPair u)) => by
    have := frameChangeDerivative_sideChart_of_mem_neckRegion X a hk G hb (by rw [complexPairToRealFourSpace_realFourSpaceToComplexPair]; exact hu.1)
    rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
  have adn : F.IsAdaptedLocalIsometry Ω 0 (neckInteriorRegion c g) ψ (potentialFrame (neckPotential c.lengthOffset (2 * g.depth + 2 * c.lengthOffset))) := by
    refine (@Fact.out LinkEquivalenceAdaptedLocalIsometryProperties _ Y _ _ _ ι F Ω).2.2.2.2.2.2.2.2.2.1 0 _ _ _ ((Fact.out : PotentialFrameConnectionForm) _ _ opW
      (fun u hu => (np u hu.1).1.self_of_nhds.contDiffWithinAt) fun u hu => (np u hu.1).2.1.1).1 fun u hu => ?_
    have o := isAdmissibleNeckPoint_side hu
    have k := car u hu _ o
    exact ⟨_, _, _, realMapOfComplexPairMap (sideChart c g (nearSide g u)) u, ad, by simpa [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace] using (o.normalizedTubeChart_eq_sideChart X a hk).2.2.1,
      _, rfl, k.1, ev u hu _ o, fun _ => ⟨k.2.1.1, k.2.1.2.1, fun _ => k.2.1.2.2 trivial⟩⟩
  have sub := neckRegion_subset_neckInteriorRegion (g := g) hA h3
  have fin : ∀ u ∈ neckRegion c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) x, ∀ b, IsAdmissibleNeckPoint c g b (realFourSpaceToComplexPair u) → sideExp g b (realFourSpaceToComplexPair u) ∈ annulusProdBox c.lengthOffset x →
      realMapOfComplexPairMap (sideChart c g b) u ∈ complexPairToRealFourSpace '' (tubeChart c.parameters (sideFace true) '' annulusProdBox c.lengthOffset x) ∪ complexPairToRealFourSpace '' (tubeChart c.parameters (sideFace false) '' annulusProdBox c.lengthOffset x) ∧
      IsSmoothNear (realMapOfComplexPairMap (sideChart c g b)) u ∧ (p ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap (sideChart c g b) =ᶠ[𝓝 u] ψ ∧
      complexStructureSign (frameChangeDerivative (potentialFrame (neckPotential c.lengthOffset (2 * g.depth + 2 * c.lengthOffset))) e (realMapOfComplexPairMap (sideChart c g b)) u) = boolSign (!b) ∧
      1 ≤ C * |(fderiv ℝ (realMapOfComplexPairMap (sideChart c g b)) u).det| := fun u hu b hb hs => by
    have k := car u (sub hu) b hb
    have d := one_le_exp_mul_abs_det_fderiv_sideChart X hb (hB b _ hs) (y := 3 * x - c.lengthOffset)
      ((Real.le_log_iff_exp_le (norm_pos_iff.mpr (hb.sideExp_bounds X).2.2.1)).mpr hs.1)
    rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at d
    refine ⟨?_, k.1, ev u (sub hu) b hb, k.2.2, d.trans (by gcongr)⟩
    cases b
    · exact Or.inr ⟨_, ⟨_, hs, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨_, hs, rfl⟩, rfl⟩
  have inS : ∀ u ∈ neckRegion c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) x, ∀ b, -(3 * x - c.lengthOffset) ≤ logNorm (sideExp g b (realFourSpaceToComplexPair u)).1 →
      logNorm (sideExp g b (realFourSpaceToComplexPair u)).1 ≤ -(x - c.lengthOffset) → sideExp g b (realFourSpaceToComplexPair u) ∈ annulusProdBox c.lengthOffset x := fun u hu b l1 l2 => by
    have n : 0 < ‖(sideExp g b (realFourSpaceToComplexPair u)).1‖ := norm_pos_iff.mpr (by cases b; exacts [gluedExpFirst_fst_ne_zero _, expFirst_fst_ne_zero _])
    obtain ⟨-, -, -, ⟨a1, a2⟩, a3, a4⟩ := hu
    refine ⟨(Real.le_log_iff_exp_le n).mp l1, (Real.log_le_iff_le_exp n).mp l2, ?_⟩
    have : |u 2| ≤ 1 / 10 ∧ 1 ≤ |u 3| ∧ |u 3| ≤ 11 / 10 := by
      rw [abs_of_nonneg a1, abs_of_nonneg (by linarith)]; exact ⟨a2, a3, a4⟩
    cases b <;> simpa [sideExp, gluedExpFirst, expFirst, GluingData.normalizedHorizontalGluingMap, realFourSpaceToComplexPair] using this
  obtain ⟨Λ⟩ := exists_neckLoop_map_le_volume F Ω 0 ζ _ K _ _ (p ∘ realFourSpaceToComplexPair) ψ e _ (realMapOfComplexPairMap (sideChart c g true)) (realMapOfComplexPairMap (sideChart c g false))
    C c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) x (by linarith) (by linarith) (by linarith) ad KU (fun z hz => (hp _ hz).1)
    (fun z hz z' hz' h => by
      obtain ⟨b, r⟩ := ((hp _ (KU z hz)).2.2 _ (KU z' hz')).mp h
      have := congrArg Prod.snd (eq_of_relAfterSectors_of_isFarFromWalls a.fromNormalizedProperties NB rfl (far z hz) r)
      rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair z, ← complexPairToRealFourSpace_realFourSpaceToComplexPair z']; exact congrArg complexPairToRealFourSpace this)
    (fun z hz => by
      obtain ⟨k1, k2, -⟩ := G.eq_potentialFrame_of_depth_lt _ (G.mem_potentialDomain_of_isShallow _ (KU z hz).1 (sh z hz _ (by norm_num)))
        fun D => by linarith [hS z hz D]
      rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at k1 k2
      have k := e1 z hz k1.1
      simp only [Frame.coframe, Frame.volumeDensity] at k ⊢
      rw [k2]
      exact ⟨(hp _ (KU z hz)).2.1, k.1.trans C1, k.2.trans (by gcongr)⟩)
    adn sub (fun z hz => (hp _ ((isAdmissibleNeckPoint_side hz).normalizedTubeChart_eq_sideChart X a hk).2.2.1).1)
    (fun u hu u' hu' h => by
      have o := isAdmissibleNeckPoint_side (sub hu); have o' := isAdmissibleNeckPoint_side (sub hu')
      obtain ⟨b, r⟩ := ((hp _ (o.normalizedTubeChart_eq_sideChart X a hk).2.2.1).2.2 _ (o'.normalizedTubeChart_eq_sideChart X a hk).2.2.1).mp h
      have k := Prod.mk.inj (expFirst_eq_of_relAfterSectors_sideChart X a hk o o' r)
      have pi := Real.pi_gt_three
      have k1 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := (realFourSpaceToComplexPair u).1) (y := (realFourSpaceToComplexPair u').1)
        (by simp [realFourSpaceToComplexPair]; linarith [hu.2.2.1.1]) (by simp [realFourSpaceToComplexPair]; linarith [hu.2.2.1.2])
        (by simp [realFourSpaceToComplexPair]; linarith [hu'.2.2.1.1]) (by simp [realFourSpaceToComplexPair]; linarith [hu'.2.2.1.2]) k.1
      rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair u, ← complexPairToRealFourSpace_realFourSpaceToComplexPair u']; exact congrArg complexPairToRealFourSpace (Prod.ext k1 k.2))
    (fun u hu => by
      have k := np u (sub hu).1
      have v : 0 ≤ (potentialFrame (neckPotential c.lengthOffset (2 * g.depth + 2 * c.lengthOffset))).volumeDensity u := by unfold Frame.volumeDensity; positivity
      exact ⟨(hp _ ((isAdmissibleNeckPoint_side (sub hu)).normalizedTubeChart_eq_sideChart X a hk).2.2.1).2.1, by linarith [k.2.2.1], k.2.2.2.trans (by gcongr)⟩)
    (fun u hu h => by
      have r : (realFourSpaceToComplexPair u).1.re = u 0 := rfl
      refine fin u hu true ((isAdmissibleNeckPoint_of_mem_neckInteriorRegion (sub hu)).1 (by linarith)) (inS u hu true ?_ ?_) <;>
        simp only [sideExp, if_true, logNorm_expFirst_fst, r] <;> linarith [hu.1])
    (fun u hu h => by
      have r : (realFourSpaceToComplexPair u).1.re = u 0 := rfl
      refine fin u hu false ((isAdmissibleNeckPoint_of_mem_neckInteriorRegion (sub hu)).2 (by linarith)) (inS u hu false ?_ ?_) <;>
        simp only [sideExp, if_false, Bool.false_eq_true, logNorm_gluedExpFirst_fst, r] <;> linarith [hu.2.1])
  refine ⟨Λ.mono (by linarith) ?_⟩
  rw [div_inv_eq_mul, one_div, div_inv_eq_mul]
  nlinarith

instance instFactLoopCondition
    [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact TubeChartProperties] [Fact PotentialsSmooth] [Fact PotentialZeroPosDef] [Fact ProfileFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties]
    [Fact FaceSymmetryProperties] [Fact BubbleGluing.CarriesFrameFunctionProperties] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] [Fact OrthogonalComplexStructureFacts] [Fact FrameOfMetricCalculus]
    [Fact PotentialFrameConnectionForm] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TruncatedHeightProperties]
    [Fact AdmissiblePushMonotone] : Fact ExistsLoopThroughInterface := ⟨neckLoop_map_le_volume⟩
end MonopoleEquations.BubbleGluing
