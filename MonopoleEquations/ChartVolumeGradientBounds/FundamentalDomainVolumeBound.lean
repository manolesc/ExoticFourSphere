import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
import MonopoleEquations.CollarDepthCharts.DeckFoldRelationBasic
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.FundamentalDomainVolumeBound
open MonopoleEquations.BubbleGluing MonopoleEquations.DeckTranslationRelation

def fundamentalDomainAboveLevels (a : DeformationData) (s t₀ b : ℝ) : Set RealFourSpace := {x | x ∈ a.innerRegion ∧ secondComplexCoordinate x ∈ a.constantData.baseData.exceptionalSet ∧ x 1 ∈ Ico 0 (2 * π) ∧
  t₀ ≤ BubblingData.height (a.pathGeometricChart s x) ∧ b ≤ a.constantData.baseData.depth (secondComplexCoordinate x)}

lemma measurableSet_and_lintegral_volumeDensity_le {a : DeformationData} {C' : ℝ} (h : VolumeDecayInGeometricChart a C') (s t₀ b : ℝ) (h1 : 1 ≤ t₀) (h2 : 0 ≤ b) :
    MeasurableSet (fundamentalDomainAboveLevels a s t₀ b) ∧
      ∫⁻ x in fundamentalDomainAboveLevels a s t₀ b, ENNReal.ofReal ((a.pulledBackFrame s).volumeDensity x) ≤ ENNReal.ofReal (C' / (t₀ * (1 + b))) :=
  h s t₀ b h1 h2

lemma prongCutoff_eq_one_of_mem_innerRegion (hc : TubeModelGeometry.CutoffCoordinateBounds) (a : DeformationData) {x : RealFourSpace} (hx : x ∈ a.innerRegion) : a.prongCutoff x = 1 := by
  unfold DeformationData.prongCutoff
  split_ifs with h
  · have hs := h.choose_spec
    have h5 : 5 ≤ evenCoordsNorm h.choose := hx.2.2.2 _ hs.1 hs.2
    exact (hc.2.1 (TubeModelGeometry.evenCoordsToComplex h.choose)).2.2.2.2.2.2.2.2.2 (by unfold evenCoordsNorm at h5; linarith)
  · rfl

lemma realFourSpaceToComplexPair_geometricChart_snd (a : DeformationData) (s : ℝ) (x : RealFourSpace) : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = secondComplexCoordinate x := by
  simp [DeformationData.pathGeometricChart, geometricChart, realFourSpaceToComplexPair, secondComplexCoordinate]

lemma geometricCutoff_eq_one_of_lt (a : DeformationData) {s : ℝ} (hs : 4 / 6 < s) (y : RealFourSpace) : a.geometricCutoff s y = 1 := by
  have h1 : ¬ s ≤ 1 / 6 := by intro h; linarith
  have h2 : ¬ s ≤ 4 / 6 := not_le.2 hs
  unfold DeformationData.geometricCutoff; rw [if_neg h1, if_neg h2]; ring

lemma cutoff_ne_zero_of_geometricCutoff_ne_one (a : DeformationData) {s : ℝ} (y : RealFourSpace) (h : a.geometricCutoff s y ≠ 1) :
    (s ≤ 1 / 6 ∧ a.seamCutoff y ≠ 0) ∨ (s ≤ 4 / 6 ∧ a.dislocationCutoff (DeformationData.widthParameter s) y ≠ 0) := by
  by_contra hc
  push Not at hc
  apply h
  unfold DeformationData.geometricCutoff
  rcases le_or_gt s (1 / 6) with h1 | h1 <;> rcases le_or_gt s (4 / 6) with h2 | h2
  · rw [if_pos h1, if_pos h2, hc.1 h1, hc.2 h2]; ring
  · linarith
  · rw [if_neg (not_le.2 h1), if_pos h2, hc.2 h2]; ring
  · rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]; ring

lemma le_height_of_seamCutoff_ne_zero (a : DeformationData) {y : RealFourSpace} (hL : 0 < a.depth) (hy : 0 < BubblingData.height y) (h : a.seamCutoff y ≠ 0) :
    a.depth ^ 3 / Real.exp 2 ≤ BubblingData.height y := by
  unfold DeformationData.seamCutoff at h
  have h1 := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).1).1
  have hp : 0 < Real.log (BubblingData.height y) - 3 * Real.log a.depth + 2 := by
    by_contra hn; exact h1 (Real.smoothTransition.zero_of_nonpos (not_lt.1 hn))
  have e1 : a.depth ^ 3 / Real.exp 2 = Real.exp (3 * Real.log a.depth - 2) := by
    rw [Real.exp_sub, show (3 : ℝ) * Real.log a.depth = ((3 : ℕ) : ℝ) * Real.log a.depth by norm_num,
      Real.exp_nat_mul, Real.exp_log hL]
  rw [e1, ← Real.exp_log hy]
  exact Real.exp_le_exp.2 (by linarith)

lemma le_baseDepth_and_le_height_of_dislocationCutoff_ne_zero (a : DeformationData) (p : ℝ) {y : RealFourSpace} (hL : 0 < a.depth) (hκ : 0 < a.constantData.kappa) (hA : 1 ≤ a.lengthOffset) (hb : 0 ≤ a.constantData.baseDepth y)
    (hM : 0 < a.constantData.widthAt p y) (h : a.dislocationCutoff p y ≠ 0) :
    a.constantData.kappa * √a.depth / Real.exp 3 - a.lengthOffset ≤ a.constantData.baseDepth y ∧ a.constantData.kappa * a.constantData.widthAt p y / 2 ≤ BubblingData.height y := by
  unfold DeformationData.dislocationCutoff at h
  obtain ⟨⟨⟨h1, -⟩, h3⟩, -⟩ := And.intro (And.intro (mul_ne_zero_iff.1 (mul_ne_zero_iff.1
    (mul_ne_zero_iff.1 h).1).1) (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).1).2) (mul_ne_zero_iff.1 h).2
  have hs : 0 < √a.depth := Real.sqrt_pos.2 hL
  have hks : 0 < a.constantData.kappa * √a.depth := mul_pos hκ hs
  constructor
  · have hp : -3 < Real.log ((a.lengthOffset + a.constantData.baseDepth y) / (a.constantData.kappa * √a.depth)) := by
      by_contra hn; exact h1 (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hn]))
    have hu : 0 < (a.lengthOffset + a.constantData.baseDepth y) / (a.constantData.kappa * √a.depth) := div_pos (by linarith) hks
    have h4 := (Real.lt_log_iff_exp_lt hu).1 hp
    rw [lt_div_iff₀ hks, Real.exp_neg] at h4
    have e : a.constantData.kappa * √a.depth / Real.exp 3 = (Real.exp 3)⁻¹ * (a.constantData.kappa * √a.depth) := by
      rw [div_eq_mul_inv, mul_comm]
    rw [e]; linarith
  · have hp : 0 < 4 * (BubblingData.height y / a.constantData.widthAt p y) / a.constantData.kappa - 2 := by
      by_contra hn; exact h3 (Real.smoothTransition.zero_of_nonpos (not_lt.1 hn))
    have h5 : 2 * a.constantData.kappa < 4 * (BubblingData.height y / a.constantData.widthAt p y) := by
      have := (lt_div_iff₀ hκ).1 (by linarith : 2 < 4 * (BubblingData.height y / a.constantData.widthAt p y) / a.constantData.kappa); linarith
    have h6 : a.constantData.kappa / 2 < BubblingData.height y / a.constantData.widthAt p y := by linarith
    have h7 := (lt_div_iff₀ hM).1 h6
    linarith

lemma fullWidth_pos (a : DeformationData) (hL : 1 ≤ a.depth) (hA : 1 ≤ a.lengthOffset) : 0 < a.constantData.fullWidth := by
  unfold BubblingData.fullWidth; have : a.depth = a.constantData.gluing.depth := rfl; have : a.lengthOffset = a.constantData.constants.lengthOffset := rfl; linarith

lemma fullWidth_le_widthAt (a : DeformationData) (p : ℝ) (y : RealFourSpace) (hL : 1 ≤ a.depth) (hA : 1 ≤ a.lengthOffset) : a.constantData.fullWidth ≤ a.constantData.widthAt p y := by
  unfold BubblingData.widthAt BubblingData.widthOfDepth
  have hy : 0 ≤ a.constantData.widthExponent p := by
    unfold BubblingData.widthExponent
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (Real.smoothTransition.nonneg _)
  exact le_mul_of_one_le_right (fullWidth_pos a hL hA).le
    (Real.one_le_exp (mul_nonneg hy (Real.smoothTransition.nonneg _)))

lemma exists_mem_fundamentalDomainAboveLevels_isDeckOrFoldRelated (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hTh : DepthMapProperties a) (hL : 1 ≤ a.depth) (s : ℝ) {x : RealFourSpace}
    (hx : x ∈ a.innerRegion) : ∃ x' ∈ fundamentalDomainAboveLevels a s 1 0, IsDeckOrFoldRelated a.constantData.gluing x x' := by
  have hzB : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement := hx.1.1
  obtain ⟨j, k, hF⟩ := ok.baseGeometry.measurableSet_fundamentalDomain.2.2 _ hzB
  set m : ℤ := -⌊x 1 / (2 * π)⌋ with hm
  set x' : RealFourSpace := complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1 + (m : ℂ) * (2 * π * Complex.I), secondComplexCoordinate x + a.constantData.gluing.torusLattice j k) with hx'
  have hdeck : IsDeckRelated a.constantData.gluing x x' := ⟨j, k, m, by rw [hx', realFourSpaceToComplexPair_complexPairToRealFourSpace]; rfl⟩
  have hrel : IsDeckOrFoldRelated a.constantData.gluing x x' := Or.inl hdeck
  have h0' : x' 0 = x 0 := by simp [hx', complexPairToRealFourSpace, realFourSpaceToComplexPair]
  have h1' : x' 1 = x 1 + m * (2 * π) := by simp [hx', complexPairToRealFourSpace, realFourSpaceToComplexPair]
  have hz' : secondComplexCoordinate x' = secondComplexCoordinate x + a.constantData.gluing.torusLattice j k := by simp only [hx', secondComplexCoordinate, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hr := ok.relative_estimate.2.1 x hzB x' hrel
  have hZB' : secondComplexCoordinate x' ∈ a.constantData.gluing.cuspComplementBoundedLog := hr.2.2.2.2.1 hx.1
  have hFA' : x' ∈ a.innerRegion := by
    refine ⟨hZB', by rw [h0']; exact hx.2.1, ?_, fun y hy hr' => hx.2.2.2 y hy (isDeckOrFoldRelated_trans hr' (isDeckOrFoldRelated_symm hrel))⟩
    show 7 / 5 * sixteenthRoot a.constantData.gluing.depth ≤ piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate x') - x' 0
    rw [hz', h0', (ok.lowest_order_estimate.2.2.2 _ hzB).1 j k]; exact hx.2.2.1
  refine ⟨x', ⟨hFA', by rw [hz']; exact hF, ?_, ?_, ?_⟩, hrel⟩
  · have hπ : 0 < 2 * π := by positivity
    have ht : x 1 = x 1 / (2 * π) * (2 * π) := by field_simp
    have f1 := Int.floor_le (x 1 / (2 * π))
    have f2 := Int.lt_floor_add_one (x 1 / (2 * π))
    rw [h1', hm]; push_cast
    constructor
    · nlinarith
    · nlinarith
  · have h2 := (hTh s).2 x' hFA'
    have h3 : 1 ≤ a.depth ^ (1 / 20 : ℝ) := Real.one_le_rpow hL (by norm_num)
    linarith
  · exact (ok.lowest_order_estimate.2.2.2 _ hZB'.1).2.1

lemma volumeBoundOnFundamentalDomains_of_parameterBounds (a : DeformationData) {C' C₁ : ℝ} (ok : a.IsAdmissible C₁) (hC : 1 ≤ C') (hVG : VolumeDecayInGeometricChart a C') (hTh : DepthMapProperties a)
    (hTau : TimeCutoffProperties a) (hc : TubeModelGeometry.CutoffCoordinateBounds) (hL : 1 ≤ a.depth) (h1 : 1 ≤ a.depth ^ 3 / Real.exp 2)
    (h2 : 1 ≤ a.constantData.kappa * a.constantData.fullWidth / 2) (h3 : 0 ≤ a.constantData.kappa * √a.depth / Real.exp 3 - a.lengthOffset)
    (h4 : C' / (a.depth ^ 3 / Real.exp 2 * (1 + 0)) +
      C' / (a.constantData.kappa * a.constantData.fullWidth / 2 * (1 + (a.constantData.kappa * √a.depth / Real.exp 3 - a.lengthOffset))) ≤ a.depth ^ (-7 / 5 : ℝ)) :
    VolumeBoundOnFundamentalDomains a C' := by
  intro s _
  have hsub : a.innerRegion ⊆ a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).2.1
  have hDsub : ∀ t b, fundamentalDomainAboveLevels a s t b ⊆ a.domainAwayFromTube := fun t b x hx => hsub hx.1
  obtain ⟨hm0, hv0⟩ := measurableSet_and_lintegral_volumeDensity_le hVG s 1 0 le_rfl le_rfl
  have hv0' : ∫⁻ x in fundamentalDomainAboveLevels a s 1 0, ENNReal.ofReal ((a.pulledBackFrame s).volumeDensity x) ≤ ENNReal.ofReal C' := by
    simpa using hv0
  have hcov := fun x (hx : x ∈ a.innerRegion) => exists_mem_fundamentalDomainAboveLevels_isDeckOrFoldRelated a ok hTh hL s hx
  have hA : 1 ≤ a.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  have hκ : 0 < a.constantData.kappa := ok.constant_bounds.2.2.2.2.2.2.2.2.1
  by_cases hs4 : s ≤ 4 / 6
  · obtain ⟨hm1, hv1⟩ := measurableSet_and_lintegral_volumeDensity_le hVG s _ _ h1 le_rfl
    obtain ⟨hm2, hv2⟩ := measurableSet_and_lintegral_volumeDensity_le hVG s _ _ h2 h3
    refine ⟨fundamentalDomainAboveLevels a s 1 0, fundamentalDomainAboveLevels a s (a.depth ^ 3 / Real.exp 2) 0 ∪
      fundamentalDomainAboveLevels a s (a.constantData.kappa * a.constantData.fullWidth / 2) (a.constantData.kappa * √a.depth / Real.exp 3 - a.lengthOffset), hm0, hm1.union hm2, hDsub 1 0,
      union_subset (hDsub _ _) (hDsub _ _), hcov, ?_, hv0', ?_⟩
    · intro x hx hz
      obtain ⟨x', hx', hr⟩ := hcov x hx
      refine ⟨x', ?_, hr⟩
      have hFA' := hx'.1
      have hζ : a.cutoff s x' ≠ 1 := by
        rw [← ((hTau.2.2.2.2.2.1 s x (hsub hx)).2.2.2.1 x' (hsub hFA') hr).2]; exact hz
      have hG : a.geometricCutoff s (a.pathGeometricChart s x') ≠ 1 := by
        intro h; apply hζ; simp only [DeformationData.cutoff]; rw [prongCutoff_eq_one_of_mem_innerRegion hc a hFA', h, one_mul]
      have hah : 1 ≤ BubblingData.height (a.pathGeometricChart s x') := hx'.2.2.2.1
      rcases cutoff_ne_zero_of_geometricCutoff_ne_one a _ hG with ⟨-, hw⟩ | ⟨-, hw⟩
      · left; exact ⟨hFA', hx'.2.1, hx'.2.2.1, le_height_of_seamCutoff_ne_zero a (by linarith) (by linarith) hw, hx'.2.2.2.2⟩
      · right
        have hbe : 0 ≤ a.constantData.baseDepth (a.pathGeometricChart s x') := by
          simp only [BubblingData.baseDepth]; rw [realFourSpaceToComplexPair_geometricChart_snd]; exact hx'.2.2.2.2
        have hML := fullWidth_le_widthAt a (DeformationData.widthParameter s) (a.pathGeometricChart s x') hL hA
        have hMLp := fullWidth_pos a hL hA
        obtain ⟨k1, k2⟩ := le_baseDepth_and_le_height_of_dislocationCutoff_ne_zero a (DeformationData.widthParameter s) (by linarith) hκ hA hbe (by linarith) hw
        refine ⟨hFA', hx'.2.1, hx'.2.2.1, ?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left hML hκ.le; linarith
        · simp only [BubblingData.baseDepth] at k1; rw [realFourSpaceToComplexPair_geometricChart_snd] at k1; exact k1
    · simp only [DeformationData.cutoffWeight, if_pos hs4]
      calc _ ≤ _ := lintegral_union_le _ _ _
        _ ≤ _ := add_le_add hv1 hv2
        _ = _ := (ENNReal.ofReal_add (div_nonneg (by linarith) (by nlinarith))
              (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal h4
  · refine ⟨fundamentalDomainAboveLevels a s 1 0, ∅, hm0, MeasurableSet.empty, hDsub 1 0, empty_subset _, hcov, ?_, hv0', ?_⟩
    · intro x hx hz; exfalso; apply hz; simp only [DeformationData.cutoff]
      rw [prongCutoff_eq_one_of_mem_innerRegion hc a hx, geometricCutoff_eq_one_of_lt a (not_le.1 hs4), one_mul]
    · simp

def LargeParameterInequalities (C κ A L : ℝ) : Prop := 1 ≤ L ∧ 1 ≤ L ^ 3 / Real.exp 2 ∧ 1 ≤ κ * (2 * L + 2 * A) / 2 ∧
  0 ≤ κ * √L / Real.exp 3 - A ∧ C / (L ^ 3 / Real.exp 2 * (1 + 0)) +
    C / (κ * (2 * L + 2 * A) / 2 * (1 + (κ * √L / Real.exp 3 - A))) ≤ L ^ (-7 / 5 : ℝ)

lemma eventually_largeParameterInequalities (C κ A : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ) (hA : 0 ≤ A) : ∀ᶠ L in atTop, LargeParameterInequalities C κ A L := by
  set K := C * Real.exp 2 + 2 * C * Real.exp 3 / κ ^ 2 with hK
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Real.exp 2), eventually_ge_atTop (1 / κ),
    eventually_ge_atTop ((2 * A * Real.exp 3 / κ) ^ 2),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop K]
    with L hL1 hL2 hL3 hL4 hL5
  have hL0 : 0 < L := by linarith
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have he3 : 0 < Real.exp 3 := Real.exp_pos 3
  have hsq : √L * √L = L := Real.mul_self_sqrt hL0.le
  have hs1 : 1 ≤ √L := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hL1
  have hL3' : L ≤ L ^ 3 := by
    calc L = L * 1 := by ring
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hL0.le
      _ = L ^ 3 := by ring
  have hL3e : L ^ 3 = (L * √L) * (L * √L) := by
    rw [show (L * √L) * (L * √L) = L * L * (√L * √L) by ring, hsq]; ring
  have hkL : 1 ≤ κ * L := by have := (div_le_iff₀ hκ).1 hL3; linarith
  have hs : 2 * A * Real.exp 3 / κ ≤ √L := by
    have := Real.sqrt_le_sqrt hL4; rwa [Real.sqrt_sq (by positivity)] at this
  set w := κ * √L / Real.exp 3 with hw
  have hw2 : 2 * A ≤ w := by
    rw [hw, le_div_iff₀ he3]; have := (div_le_iff₀ hκ).1 hs; linarith
  set P := L ^ (-3 / 2 : ℝ) with hPdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hL0.le _
  have hP : P * (L * √L) = 1 := by
    rw [Real.sqrt_eq_rpow, hPdef, show L * L ^ (1 / 2 : ℝ) = L ^ (1 : ℝ) * L ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
  have h75 : L ^ (-7 / 5 : ℝ) = L ^ (1 / 10 : ℝ) * P := by rw [hPdef, ← Real.rpow_add hL0]; norm_num
  have hLs : 1 ≤ L * √L := by nlinarith
  refine ⟨hL1, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ he2]; linarith
  · nlinarith
  · have t1 : C / (L ^ 3 / Real.exp 2 * (1 + 0)) ≤ C * Real.exp 2 * P := by
      have hd : 0 < L ^ 3 / Real.exp 2 * (1 + 0) := by positivity
      rw [div_le_iff₀ hd]
      have e : C * Real.exp 2 * P * (L ^ 3 / Real.exp 2 * (1 + 0)) = C * (P * (L * √L)) * (L * √L) := by
        calc C * Real.exp 2 * P * (L ^ 3 / Real.exp 2 * (1 + 0)) = C * P * (Real.exp 2 * (L ^ 3 / Real.exp 2)) := by
              ring
          _ = C * P * L ^ 3 := by congr 1; field_simp
          _ = _ := by rw [hL3e]; ring
      rw [e, hP, mul_one]; nlinarith
    have t2 : C / (κ * (2 * L + 2 * A) / 2 * (1 + (w - A))) ≤ 2 * C * Real.exp 3 / κ ^ 2 * P := by
      have X1 : κ * L ≤ κ * (2 * L + 2 * A) / 2 := by nlinarith
      have X2 : w / 2 ≤ 1 + (w - A) := by linarith
      have hw0 : 0 ≤ w / 2 := by linarith
      have X3 : (κ * L) * (w / 2) ≤ κ * (2 * L + 2 * A) / 2 * (1 + (w - A)) :=
        mul_le_mul X1 X2 hw0 (by linarith)
      have hd : 0 < κ * (2 * L + 2 * A) / 2 * (1 + (w - A)) := by
        have : 0 < (κ * L) * (w / 2) := mul_pos (by linarith) (by rw [hw]; positivity)
        linarith
      rw [div_le_iff₀ hd]
      have X4 : 2 * C * Real.exp 3 / κ ^ 2 * P * ((κ * L) * (w / 2)) = C * (P * (L * √L)) := by
        rw [hw]; field_simp
      rw [hP, mul_one] at X4
      calc C = _ := X4.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left X3 (by positivity)
    rw [h75]
    calc _ ≤ C * Real.exp 2 * P + 2 * C * Real.exp 3 / κ ^ 2 * P := add_le_add t1 t2
      _ = K * P := by rw [hK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL5 hP0

end MonopoleEquations.FundamentalDomainVolumeBound

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FundamentalDomainVolumeBound

theorem uniformVolumeBoundOnFundamentalDomains_of_properties [Fact UniformVolumeDecayInGeometricChart] [Fact GeometricChartPropertiesHold] [Fact TimeCutoffPropertiesHold] [Fact TubeModelGeometry.CutoffCoordinateBounds] : UniformVolumeBoundOnFundamentalDomains := by
  intro c κ CB Ks C C₁
  obtain ⟨CG, hCG, hG⟩ := (Fact.out : UniformVolumeDecayInGeometricChart) c κ CB Ks C C₁
  obtain ⟨_, _, hT⟩ := (Fact.out : GeometricChartPropertiesHold) c κ CB Ks C C₁
  obtain ⟨_, _, hU⟩ := (Fact.out : TimeCutoffPropertiesHold) c κ CB Ks C C₁
  refine ⟨CG, hCG, fun R C₀ η θ => ?_⟩
  have hnum : ∀ᶠ L in atTop, 0 < κ → 0 ≤ c.lengthOffset → LargeParameterInequalities CG κ c.lengthOffset L := by
    by_cases h : 0 < κ ∧ 0 ≤ c.lengthOffset
    · filter_upwards [eventually_largeParameterInequalities CG κ c.lengthOffset (by linarith) h.1 h.2] with L hL _ _ using hL
    · exact Eventually.of_forall fun L h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hG R C₀ η θ, hT R C₀ η θ, hU R C₀ η θ] with R₁ g1 g2 g3
  filter_upwards [g1, g2, g3, hnum] with L k1 k2 k3 hn a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  have hv := k1 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  have ht := k2 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  have hu := k3 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  subst e1 e2 e11
  have hA : 1 ≤ a.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn ok.constant_bounds.2.2.2.2.2.2.2.2.1 (by show 0 ≤ a.lengthOffset; linarith)
  exact volumeBoundOnFundamentalDomains_of_parameterBounds a ok hCG hv ht hu Fact.out n1 n2 n3 n4 n5

instance instFactUniformVolumeBoundOnFundamentalDomains [Fact UniformVolumeDecayInGeometricChart] [Fact GeometricChartPropertiesHold] [Fact TimeCutoffPropertiesHold]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] : Fact UniformVolumeBoundOnFundamentalDomains := ⟨uniformVolumeBoundOnFundamentalDomains_of_properties⟩

end MonopoleEquations.BubbleGluing
