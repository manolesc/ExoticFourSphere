import MonopoleEquations.NeckMetricEstimates.BaseCoordinateGeometry
open scoped ContDiff Topology ComplexConjugate Real
open Set Filter Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BaseCoordinateInvertibility
open MonopoleEquations.BubbleGluing

theorem isSmoothNear_coord {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) (σ : ℝ) {z : ℂ} (hz : z ∈ K.gluing.cuspComplement) :
    IsSmoothNear (K.baseData.baseData σ).coord z :=
  Filter.eventually_of_mem ((baseGeometry h).isOpen_cuspComplement.mem_nhds hz) fun y hy =>
    ((baseGeometry h).contDiffOn_coord.contDiffAt (prod_mem_nhds univ_mem ((baseGeometry h).isOpen_cuspComplement.mem_nhds hy))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)

theorem isSmoothNear_logDensity {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) (σ : ℝ) {z : ℂ} (hz : z ∈ K.gluing.cuspComplement) :
    IsSmoothNear (K.baseData.baseData σ).logDensity z :=
  Filter.eventually_of_mem ((baseGeometry h).isOpen_cuspComplement.mem_nhds hz) fun y hy =>
    ((baseGeometry h).contDiffOn_density.contDiffAt (prod_mem_nhds univ_mem ((baseGeometry h).isOpen_cuspComplement.mem_nhds hy))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)

theorem isSmoothNear_depth {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) {z : ℂ} (hz : z ∈ K.gluing.cuspComplement) :
    IsSmoothNear K.baseData.depth z :=
  Filter.eventually_of_mem ((baseGeometry h).isOpen_cuspComplement.mem_nhds hz) fun y hy => (baseGeometry h).contDiffOn_depth_contDiff_length_coeff.1.contDiffAt ((baseGeometry h).isOpen_cuspComplement.mem_nhds hy)

theorem differentiableAt_of_isSmoothNear {f : ℂ → ℂ} {z : ℂ} (h : IsSmoothNear f z) : DifferentiableAt ℝ f z :=
  h.self_of_nhds.differentiableAt (by simp)

theorem isInvertible_fderiv_coord_of_mem_cuspComplementBoundedLog {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) (σ : ℝ) {z : ℂ} (hz : z ∈ K.gluing.cuspComplementBoundedLog) :
    (fderiv ℝ (K.baseData.baseData σ).coord z).IsInvertible := by
  have hB := baseGeometry h
  have hd : 1 ≤ K.baseData.deformationTime := hB.threshold_margin_bounds.1
  have key : ∃ σ' ∈ Icc 0 (K.baseData.deformationTime + 1), K.baseData.baseData σ = K.baseData.baseData σ' := by
    rcases le_or_gt σ 0 with h0 | h0
    · exact ⟨0, ⟨le_rfl, by linarith⟩, hB.data_const_outside_interval.1 σ h0⟩
    rcases le_or_gt (K.baseData.deformationTime + 1) σ with h1 | h1
    · exact ⟨K.baseData.deformationTime + 1, ⟨by linarith, le_rfl⟩, (hB.data_const_outside_interval.2 σ h1).1⟩
    · exact ⟨σ, ⟨h0.le, h1.le⟩, rfl⟩
  obtain ⟨σ', hσ', hD⟩ := key
  rw [hD]
  obtain ⟨m, ψ, Zh, ph, Uh, bh, κ, hch, -⟩ := hB.exists_chart σ' hσ' z hz
  have hmem : σ' ∈ (if σ' ≤ K.baseData.deformationTime then Icc (σ' - 1) (min (σ' + 1) K.baseData.deformationTime) else {σ'}) := by
    split_ifs with hh
    · exact ⟨by linarith, le_min (by linarith) hh⟩
    · rfl
  obtain ⟨G, hh, hG, hG0, -, hψ, hev⟩ := hch.carriesHolomorphicallyAt σ' hmem 0 (mem_ball_self one_pos)
  have hid : ∀ ξ ∈ ball (0 : ℂ) 1, Zh (σ', ξ) = ξ := hch.coord_base_eq
  have h00 : Zh (σ', 0) = 0 := hid 0 (mem_ball_self one_pos)
  have hG' : AnalyticAt ℂ G 0 := by
    have := hG; dsimp only at this; rwa [h00] at this
  have hG0' : deriv G 0 ≠ 0 := by
    have := hG0; dsimp only at this; rwa [h00] at this
  have hev' : ∀ᶠ y in 𝓝 (0 : ℂ), (K.baseData.baseData σ').coord (ψ y) = G y :=
    (hev.and (ball_mem_nhds (0 : ℂ) one_pos)).mono fun y hy => by
      have e := hy.1.1; dsimp only at e; rw [e, hid y hy.2]
  have hZd : DifferentiableAt ℝ (K.baseData.baseData σ').coord (ψ 0) := by
    rw [hch.map_zero]; exact differentiableAt_of_isSmoothNear (isSmoothNear_coord h σ' (hz.1))
  have hs := surjective_fderiv_of_comp_eventuallyEq_analytic hZd (differentiableAt_of_isSmoothNear hψ) hG' hG0' hev'
  rw [hch.map_zero] at hs
  exact isInvertible_of_injective _ (injective_of_surjective _ hs)

theorem isInvertible_fderiv_coord_of_scaledLogNorm_gt {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) (σ : ℝ) {z : ℂ} (hz : z ∈ K.gluing.cuspComplement)
    {j k : ℤ} (hjk : ‖z - K.gluing.torusLattice j k‖ < 1) (h240 : 240 < |K.gluing.scaledLogNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))|) :
    (fderiv ℝ (K.baseData.baseData σ).coord z).IsInvertible := by
  have hB := baseGeometry h
  obtain ⟨hL6, -, -, -, -, hCBL⟩ := numerical_bounds_of_standingHypotheses h
  obtain ⟨hB13, hbe, hl2⟩ := mem_latticeDiskRegion_of_scaledLogNorm_gt h hz hjk h240
  obtain ⟨ζ, hζ, hev, hcar⟩ := hB.exists_cusp_coord_of_le_depth σ j k z hB13 (by linarith)
  obtain ⟨G, hh, hG, -, -, -, hev2⟩ := hcar
  have hq : (K.gluing.expNegDepth : ℂ) ≠ 0 := by simp [GluingData.expNegDepth, Real.exp_ne_zero]
  have hX := logNorm_localCoordAtOne_nonneg (w := K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)) (by linarith)
  have h1 : Complex.exp (z - K.gluing.torusLattice j k) + 1 ≠ 0 := by
    intro he
    have e1 : Complex.exp (z - K.gluing.torusLattice j k) = -1 := by linear_combination he
    have e2 : K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k) = -1 := by
      rw [normalizedBaseCoord_eq, e1]; simp [GluingData.horizontalNegBaseCoord, localCoordAtOne, hq]
    rw [e2] at hl2; norm_num [logNorm] at hl2
  have hIF := hasInjectiveFDerivAt_normalizedBaseCoord_sub K.gluing (K.gluing.torusLattice j k) z hq h1 (hz j k hjk).2.1
  have hc : ContinuousAt (fun y => logNorm (K.gluing.normalizedBaseCoord (y - K.gluing.torusLattice j k))) z := by
    unfold logNorm
    exact (continuous_norm.continuousAt.comp hIF.continuousAt).log (norm_ne_zero_iff.2 hX.2.2)
  have hbe0 : ∀ᶠ y in 𝓝 z, 0 ≤ K.baseData.depth y := Filter.eventually_of_mem (hB.isOpen_cuspComplement.mem_nhds hz) fun y hy => (depth_nonneg_and_le h hy).1
  have hζd : HasFDerivAt ζ (fderiv ℝ ζ z) z := (differentiableAt_of_isSmoothNear hζ).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ ζ z) := by
    rcases lt_abs.1 hl2 with hp | hn
    · have hgt : ∀ᶠ y in 𝓝 z, 2 < logNorm (K.gluing.normalizedBaseCoord (y - K.gluing.torusLattice j k)) := hc.eventually (lt_mem_nhds hp)
      have hbt : ∀ᶠ y in 𝓝 z, K.gluing.twists.radialTwist (logNorm (K.gluing.normalizedBaseCoord (y - K.gluing.torusLattice j k))) = -(π / 2) :=
        hgt.mono fun y hy => K.gluing.twists.radialTwist_eq_neg_pi_div_two _ hy.le
      have hIc := hasInjectiveFDerivAt_conj_twistedBaseCoord K.gluing (K.gluing.torusLattice j k) z _ hIF hbt
      have hE : ∀ᶠ y in 𝓝 z, Complex.exp (-ζ y) = conj (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k)) :=
        (hev.and (hbe0.and hgt)).mono fun y ⟨⟨hb, hor⟩, h0, hg⟩ => by
          rcases hor with e | e
          · exfalso
            have := congrArg logNorm e
            rw [logNorm_exp, logNorm_conj_twistedBaseCoord] at this
            linarith
          · exact e
      have := injective_of_exp_comp_eventuallyEq hζd.neg hIc hE
      intro v w hvw
      apply this
      simp [hvw]
    · have hlt : ∀ᶠ y in 𝓝 z, logNorm (K.gluing.normalizedBaseCoord (y - K.gluing.torusLattice j k)) < -2 := hc.eventually (gt_mem_nhds (by linarith))
      have hbt : ∀ᶠ y in 𝓝 z, K.gluing.twists.radialTwist (logNorm (K.gluing.normalizedBaseCoord (y - K.gluing.torusLattice j k))) = π / 2 :=
        hlt.mono fun y hy => by
          have e := K.gluing.twists.radialTwist_neg (-logNorm (K.gluing.normalizedBaseCoord (y - K.gluing.torusLattice j k)))
          rw [neg_neg, K.gluing.twists.radialTwist_eq_neg_pi_div_two (-logNorm (K.gluing.normalizedBaseCoord (y - K.gluing.torusLattice j k))) (by linarith)] at e
          linarith
      have hIc := hasInjectiveFDerivAt_conj_twistedBaseCoord K.gluing (K.gluing.torusLattice j k) z _ hIF hbt
      have hE : ∀ᶠ y in 𝓝 z, Complex.exp (ζ y) = conj (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k)) :=
        (hev.and (hbe0.and hlt)).mono fun y ⟨⟨hb, hor⟩, h0, hg⟩ => by
          rcases hor with e | e
          · exact e
          · exfalso
            have := congrArg logNorm e
            rw [logNorm_exp, logNorm_conj_twistedBaseCoord] at this
            simp at this
            linarith
      exact injective_of_exp_comp_eventuallyEq hζd hIc hE
  have hZd : DifferentiableAt ℝ (K.baseData.baseData σ).coord z := differentiableAt_of_isSmoothNear (isSmoothNear_coord h σ hz)
  exact isInvertible_of_injective _ (injective_fderiv_of_eventuallyEq_analytic_comp hZd hG hζd hinj (hev2.mono fun y hy => hy.1))

theorem isRegularFibreDataAt_baseData {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) (σ : ℝ) {z : ℂ} (hz : z ∈ K.gluing.cuspComplement) :
    IsRegularFibreDataAt (K.baseData.baseData σ) z := by
  refine ⟨isSmoothNear_coord h σ hz, isSmoothNear_logDensity h σ hz, ?_, (baseGeometry h).exists_local_primitive_form σ z hz⟩
  by_cases hz' : z ∈ K.gluing.cuspComplementBoundedLog
  · exact isInvertible_fderiv_coord_of_mem_cuspComplementBoundedLog h σ hz'
  · have : ∃ j k : ℤ, ‖z - K.gluing.torusLattice j k‖ < 1 ∧ 240 < |K.gluing.scaledLogNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))| := by
      by_contra hc
      push_neg at hc
      exact hz' (by simp only [GluingData.cuspComplementBoundedLog, Set.mem_setOf_eq]; exact ⟨hz, hc⟩)
    obtain ⟨j, k, hjk, h240⟩ := this
    exact isInvertible_fderiv_coord_of_scaledLogNorm_gt h σ hz hjk h240

end MonopoleEquations.BaseCoordinateInvertibility

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.BaseCoordinateInvertibility

theorem standingHypothesesConsequences_holds : StandingHypothesesConsequences := by
  intro K D CB h
  obtain ⟨hL6, hs1, hs1A, hAL, -, -⟩ := numerical_bounds_of_standingHypotheses h
  have part1 : ∀ z ∈ K.gluing.cuspComplement, 0 ≤ K.baseData.depth z ∧ K.baseData.depth z ≤ K.gluing.depth / 2 ∧ IsSmoothNear K.baseData.depth z ∧
      (∀ σ, IsRegularFibreDataAt (K.baseData.baseData σ) z) ∧ (K.baseData.depth z ≠ 0 → ∃ j k, z ∈ K.gluing.latticeDiskRegion j k) ∧
      (K.baseData.depth z ≤ K.gluing.depth / 3 → z ∈ K.gluing.cuspComplementBoundedLog) := by
    intro z hz
    refine ⟨(depth_nonneg_and_le h hz).1, (depth_nonneg_and_le h hz).2, isSmoothNear_depth h hz, fun σ => isRegularFibreDataAt_baseData h σ hz, ?_, ?_⟩
    · intro hne
      rcases (baseGeometry h).mem_sheet_or_mem_latticeDisk z hz with ⟨j, hj⟩ | hj
      · exact absurd ((baseGeometry h).depth_eq_zero_of_mem_deckBase j z hj).2 hne
      · exact hj
    · intro hle
      by_contra hz'
      have : ∃ j k : ℤ, ‖z - K.gluing.torusLattice j k‖ < 1 ∧ 240 < |K.gluing.scaledLogNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))| := by
        by_contra hc
        push_neg at hc
        exact hz' (by simp only [GluingData.cuspComplementBoundedLog, Set.mem_setOf_eq]; exact ⟨hz, hc⟩)
      obtain ⟨j, k, hjk, h240⟩ := this
      have := (mem_latticeDiskRegion_of_scaledLogNorm_gt h hz hjk h240).2.1
      linarith
  refine ⟨part1, ?_⟩
  intro p σ x hx
  obtain ⟨hxz, hah, hXX⟩ := hx
  have hp := part1 _ hxz
  have hwidth_pos : 0 < K.widthOfDepth p (K.baseDepth x) := mul_pos (by unfold BubblingData.fullWidth; linarith) (Real.exp_pos _)
  have h1 : (1 : ℝ) ≤ K.gluing.depth ^ (1 / 20 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨hp.2.2.2.1 σ, hp.2.2.1, Filter.eventually_of_mem ((baseGeometry h).isOpen_cuspComplement.mem_nhds hxz) fun y hy => (part1 y hy).1, ?_, ?_, ?_, ?_⟩
  · linarith
  · exact hp.1
  · exact hp.2.1
  · unfold BubblingData.shiftedHeight BubblingData.widthAt at hXX
    unfold BubblingData.baseDepth at hXX hwidth_pos ⊢
    linarith

instance instFactHyperbolicMetricProperties : Fact StandingHypothesesConsequences := ⟨standingHypothesesConsequences_holds⟩

end MonopoleEquations.BubbleGluing
