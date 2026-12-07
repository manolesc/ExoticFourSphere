import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.AdaptedChartBounds
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem exists_bound_iteratedDeriv_of_isSmoothPositivePart (ρ : ℝ → ℝ) (hρ : IsSmoothPositivePart ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 15 → ∀ s, ‖iteratedDeriv n ρ s‖ ≤ K := by
  have hcont : ∀ n : ℕ, Continuous (iteratedDeriv n ρ) := fun n =>
    hρ.contDiff.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hbd : ∀ n : ℕ, ∃ M, ∀ s ∈ Icc (-1 : ℝ) 1, ‖iteratedDeriv n ρ s‖ ≤ M := fun n =>
    isCompact_Icc.exists_bound_of_continuousOn (hcont n).continuousOn
  choose M hM using hbd
  have hlo : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, s < -1 → iteratedDeriv n ρ s = 0 := by
    intro n hn s hs
    have e : Set.EqOn ρ (fun _ => (0 : ℝ)) (Iio (-1)) := fun y hy => hρ.eq_zero_of_le_neg_one y (le_of_lt hy)
    rw [e.iteratedDeriv_of_isOpen isOpen_Iio n hs, iteratedDeriv_const, if_neg (by omega)]
  have hhi : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, 1 < s → ‖iteratedDeriv n ρ s‖ ≤ 1 := by
    intro n hn s hs
    have e : Set.EqOn ρ id (Ioi 1) := fun y hy => hρ.eq_self_of_one_le y (le_of_lt hy)
    rw [e.iteratedDeriv_of_isOpen isOpen_Ioi n hs, iteratedDeriv_id, if_neg (by omega)]
    split_ifs <;> simp
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range 16, |M i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + ∑ i ∈ Finset.range 16, |M i|, by linarith, ?_⟩
  intro n hn1 hn2 s
  have hMn : |M n| ≤ ∑ i ∈ Finset.range 16, |M i| :=
    Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  rcases lt_or_ge s (-1) with h | h
  · rw [hlo n hn1 s h, norm_zero]; linarith
  rcases lt_or_ge 1 s with h' | h'
  · linarith [hhi n hn1 s h']
  · linarith [hM n s ⟨h, h'⟩, le_abs_self (M n)]

theorem exists_bound_iteratedFDeriv_shiftedDepth (P : LengthIndependentData) (hρ : IsSmoothPositivePart P.cutoff) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 15 → ∀ σ,
    ‖iteratedFDeriv ℝ j (P.shiftedDepth L) σ‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_iteratedDeriv_of_isSmoothPositivePart P.cutoff hρ
  refine ⟨K, hK0, fun L j hj1 hj2 σ => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have e : P.shiftedDepth L = fun s => -P.logDepth L + P.cutoff (s - 1) := by
    funext s; simp only [LengthIndependentData.shiftedDepth]; ring
  rw [e, iteratedDeriv_const_add (by omega) (-P.logDepth L) (f := fun s => P.cutoff (s - 1)),
    iteratedDeriv_comp_sub_const]
  exact hK j hj1 hj2 _

theorem adaptedChart_of_parametrizedBaseChart {c : ConstantChoice} {g : GluingData} {B : BaseDataFamily} {C σ₀ : ℝ} {Wd : Set ℝ} {z₀ : ℂ} {m : ℝ} {ψ : ℂ → ℂ}
    {Zh ph : ℝ × ℂ → ℂ} {Uh bh : ℝ × ℂ → ℝ} {κ : ℂ → ℝ}
    (h : ParametrizedBaseChart c.lengthOffset g.cuspComplement g.torusLattice B.depth B.baseData C σ₀ Wd z₀ m ψ Zh ph Uh bh κ) :
    AdaptedChart c g B C σ₀ Wd z₀ m ψ Zh ph Uh bh κ :=
  ⟨h.map_zero_eq_center, h.mapsTo_ball, h.contDiffOn_phaseCorrection, h.coord_eq_self_at_base, h.jetBoundedOn, h.norm_le_mul_norm_fderiv_coord, h.carriesHolomorphicallyAt, h.exists_smooth_potential_pos, h.exists_analyticAt_harmonic, h.jetBoundedOn_log_cuspDepth, h.exists_finset_card_le_multiplicity⟩

theorem hasUniformChart_lengthFamily_of_modulusChange (hchart : HasUniformChartSpec) (P : LengthIndependentData) (g : GluingData) (hd : P.CoordinateCorrespondence g) (hA : 0 < P.constants.lengthOffset)
    (hbe : ∀ x, 0 ≤ P.cuspDepthOfData x) (hAL : P.constants.lengthOffset ≤ g.depth / 10) {C σ₀ : ℝ} {Wd : Set ℝ} {z₀ : ℂ} {m : ℝ}
    (hσ : σ₀ ∈ Wd) (hz : P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z₀) ≤ 12 / 25 * g.depth)
    (h : HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData
      (fun σ => P.fibreData (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) C σ₀ Wd (P.modulusChange g.depth P.baseModulus z₀) m) (hC : 0 < C) :
    HasUniformChart P.constants.lengthOffset g.cuspComplement g.torusLattice (P.lengthFamily g).depth (P.lengthFamily g).baseData C σ₀ Wd z₀ m := by
  have h1 := hchart.restrict_sublevel hA hbe h
  have h2 := hchart.pullback (N := P.modulusChange g.depth P.baseModulus) (N' := P.modulusChange P.baseModulus g.depth) (lat' := g.torusLattice) hσ hd.contDiff_modulusChange.1 hd.contDiff_modulusChange.2.1
    hd.contDiff_modulusChange.2.2.1 hd.contDiff_modulusChange.2.2.2 (fun z j k => (hd.modulusChange_add_lattice j k).2 z) h1
  refine hchart.mono h2 hC le_rfl le_rfl subset_rfl ?_ (fun σ _ => rfl)
  intro z hz'
  simp only [mem_preimage, mem_ofPred_eq] at hz'
  refine ((hd.mem_cuspComplement_iff z).1).2 ⟨hz'.1, ?_⟩
  linarith [hz'.2]

end MonopoleEquations.AdaptedChartBounds

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.AdaptedChartBounds

theorem chartConditions_holds [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence] [Fact HasUniformChartSpec] : ChartConditions := by
  intro P hStd hH
  obtain ⟨⟨CW, t1W, hCW, ht1W, hW⟩, ⟨CE, t1E, hCE, ht1E, hE⟩⟩ := hH
  have hchart : HasUniformChartSpec := Fact.out
  obtain ⟨K, hK0, hK⟩ := exists_bound_iteratedFDeriv_shiftedDepth P hStd.isAdmissible.isSmoothPositivePart
  obtain ⟨C1, hC1, hrep1⟩ := hchart.exists_const_comp_reparam CW K (by linarith)
  obtain ⟨C2, hC2, hrep2⟩ := hchart.exists_const_comp_reparam CE K (by linarith)
  refine ⟨max C1 C2, max t1W⁻¹ t1E⁻¹ + 1, ?_⟩
  intro C hC g hTH hL
  have par := (Fact.out : DepthParameterHypotheses) P g hTH
  have dict := (Fact.out : GluingDictionary) P g hTH
  have late := (Fact.out : LateTimeIndependence) P hStd
  have ok := hStd.isAdmissible
  have hA : 1 ≤ P.constants.lengthOffset := ok.one_le_lengthOffset
  have hs3 : 0 < P.constants.terminalDepth := by linarith [ok.twenty_le_initialDepth, ok.initialDepth_add_two_le_terminalDepth]
  have hABB0 := (ok.arctanSinh_estimate_of_threshold_le P.baseBound le_rfl).2
  have hbig := hTH.le_depth
  have hl0 := ok.hundred_mul_terminalDepth_add_lengthOffset_le
  have hAL : P.constants.lengthOffset ≤ g.depth / 10 := by nlinarith [Real.pi_pos]
  have hLpos : 0 < g.depth := by linarith
  have hCpos : 0 < C := by linarith [le_max_left C1 C2, le_max_right C1 C2]
  have hCW' : CW ≤ C := by linarith [le_max_left C1 C2]
  have hCE' : CE ≤ C := by linarith [le_max_right C1 C2]
  have hC1' : C1 ≤ C := by linarith [le_max_left C1 C2]
  have hC2' : C2 ≤ C := by linarith [le_max_right C1 C2]
  set t := scaleParameter P.constants g.depth with ht
  have ht0 : 0 ≤ t := le_of_lt par.scaleParameter_spec.2.2.1
  have htt : ∀ t₁ : ℝ, 0 < t₁ → t₁⁻¹ ≤ g.depth → t ≤ t₁ := by
    intro t₁ h0 h1
    rw [ht, scaleParameter]
    exact inv_le_of_inv_le₀ h0 (by linarith)
  have ht1W' : t ≤ t1W := htt t1W ht1W (by linarith [le_max_left t1W⁻¹ t1E⁻¹])
  have ht1E' : t ≤ t1E := htt t1E ht1E (by linarith [le_max_right t1W⁻¹ t1E⁻¹])
  intro σ₀ hσ₀ z₀ hz₀
  set x₀ := P.modulusChange g.depth P.baseModulus z₀ with hx₀
  have hx := ((dict.mem_cuspComplement_iff z₀).2.1).1 hz₀
  have hcond : t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2 := by
    rw [ht, scaleParameter, inv_mul_le_iff₀ (by linarith)]
    linarith [hx.2]
  have hbe0 : ∀ x, 0 ≤ P.cuspDepthOfData x := hStd.cuspDepthProperties.cuspDepth_nonneg
  have hbx := hbe0 x₀
  have hAb : P.constants.lengthOffset + P.cuspDepthOfData x₀ ≤ g.depth := by linarith [hx.2]
  have hd1 := par.scaleParameter_spec.2.2.2.1
  by_cases hd : σ₀ ≤ P.totalDepth g.depth
  · rw [if_pos (show σ₀ ≤ (P.lengthFamily g).deformationTime from hd)]
    set τ₀ := P.shiftedDepth g.depth σ₀ with hτ₀
    have hτ6 : τ₀ ≤ 6 := by
      have h1 := par.monotone.2.1 hd
      have hdd : P.totalDepth g.depth = P.logDepth g.depth + 7 := rfl
      have h2 := (par.rampTime_spec (P.totalDepth g.depth)).2.1 (by rw [hdd]; linarith)
      linarith
    obtain ⟨m, hch, hm⟩ := hW t ht0 ht1W' τ₀ (by linarith) x₀ hx.1 hcond
    have hmaps : MapsTo (P.shiftedDepth g.depth) (Icc (σ₀ - 1) (min (σ₀ + 1) (P.lengthFamily g).deformationTime)) (Icc (τ₀ - 1) (τ₀ + 1)) := by
      intro σ hσ'
      have h1 := hσ'.1
      have h2 := le_trans hσ'.2 (min_le_left _ _)
      have h3 : |P.shiftedDepth g.depth σ - τ₀| ≤ 1 := (par.monotone.2.2 σ σ₀).trans (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [abs_le] at h3
      exact ⟨by linarith, by linarith⟩
    have h2 := hrep1 (P.shiftedDepth g.depth) par.contDiff.1 (hK g.depth) rfl hmaps hch
    have h3 : HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData (fun σ => P.fibreData t (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) C σ₀
        (Icc (σ₀ - 1) (min (σ₀ + 1) (P.lengthFamily g).deformationTime)) x₀ m := by
      refine hchart.mono h2 (by linarith) hC1' le_rfl subset_rfl subset_rfl (fun σ hσ' => ?_)
      have : σ ≤ P.totalDepth g.depth := le_trans hσ'.2 (min_le_right _ _)
      show P.fibreData t (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) = P.fibreData t (P.shiftedDepth g.depth σ) P.baseBound
      rw [(par.collarLength_spec σ).2.2.2.1 this]
    have h4 := hasUniformChart_lengthFamily_of_modulusChange hchart P g dict (by linarith) hbe0 hAL (σ₀ := σ₀) (Wd := Icc (σ₀ - 1) (min (σ₀ + 1) (P.lengthFamily g).deformationTime))
      ⟨by linarith, le_min (by linarith) hd⟩ hx.2 h3 hCpos
    obtain ⟨ψ, Zh, ph, Uh, bh, κ, hG⟩ := h4
    refine ⟨m, ψ, Zh, ph, Uh, bh, κ, adaptedChart_of_parametrizedBaseChart hG, Or.inl ?_⟩
    show m ≤ C * g.depth ∧ (P.cuspDepthOfData x₀ = 0 ∨ m ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀))
    rcases hm with ⟨hb0, hm⟩ | hm
    · refine ⟨?_, Or.inl hb0⟩
      have hl := (hStd.coordinateFamilySpec.contDiff_rampedModulus.2 τ₀).1
      calc m ≤ CW * P.rampedModulus τ₀ := hm
        _ ≤ C * g.depth := mul_le_mul hCW' (par.rampTime_spec σ₀).2.2.2.1 (by linarith [par.scaleParameter_spec.2.2.2.2.1]) (by linarith)
    · have h5 : m ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀) := hm.trans (mul_le_mul_of_nonneg_right hCW' (by linarith))
      exact ⟨h5.trans (mul_le_mul_of_nonneg_left hAb hCpos.le), Or.inr h5⟩
  · rw [if_neg (show ¬ σ₀ ≤ (P.lengthFamily g).deformationTime from hd)]
    push Not at hd
    set B := P.interpolatedBound g.depth σ₀ with hBdef
    have hAB := par.collarLength_spec σ₀
    have hB : P.baseBound ≤ B := by
      have h1 := hAB.1
      have h2 := hAB.2.1
      rw [← h1] at h2
      simp only [LengthIndependentData.collarLength] at h2
      linarith
    have hτ6 : 6 ≤ P.shiftedDepth g.depth σ₀ := ((par.rampTime_spec σ₀).2.2.1).1 hd.le
    obtain ⟨m, hch, hm⟩ := hE t ht0 ht1E' B hB x₀ hx.1 hcond
    have h2 := hrep2 (σ₁ := σ₀) (Wd' := {σ₀}) (fun _ => (0 : ℝ)) contDiff_const
      (fun j hj _ σ => by rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using hK0) rfl
      (fun _ _ => mem_singleton (0 : ℝ)) hch
    have h3 : HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData (fun σ => P.fibreData t (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) C σ₀
        {σ₀} x₀ m := by
      refine hchart.mono h2 (by linarith) hC2' le_rfl subset_rfl subset_rfl (fun σ hσ' => ?_)
      rw [show σ = σ₀ from hσ']
      exact (late t _ B hτ6).1
    have h4 := hasUniformChart_lengthFamily_of_modulusChange hchart P g dict (by linarith) hbe0 hAL (mem_singleton σ₀) hx.2 h3 hCpos
    obtain ⟨ψ, Zh, ph, Uh, bh, κ, hG⟩ := h4
    refine ⟨m, ψ, Zh, ph, Uh, bh, κ, adaptedChart_of_parametrizedBaseChart hG, ?_⟩
    rcases hm with hm | ⟨j, k, hjk, hm⟩
    · left
      show m ≤ C * g.depth ∧ (P.cuspDepthOfData x₀ = 0 ∨ m ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀))
      have h5 : m ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀) := hm.trans (mul_le_mul_of_nonneg_right hCE' (by linarith))
      exact ⟨h5.trans (mul_le_mul_of_nonneg_left hAb hCpos.le), Or.inr h5⟩
    · right
      refine ⟨hd.le, j, k, ?_⟩
      have hZ : ((P.lengthFamily g).baseData σ₀).coord (z₀ + g.torusLattice j k) = P.complexCoordinate 6 B (x₀ + rectangularLatticePoint P.baseModulus j k) := by
        show P.complexCoordinate (P.shiftedDepth g.depth σ₀) B (P.modulusChange g.depth P.baseModulus (z₀ + g.torusLattice j k)) = _
        rw [(dict.modulusChange_add_lattice j k).2 z₀]
        exact congrFun (congrArg HolomorphicFibreData.coord (late t _ B hτ6).1) _
      have hABpos : 0 < P.collarLength B := by
        rw [hAB.1]
        nlinarith [hAB.2.1, Real.pi_pos]
      have hell : π / (P.lengthFamily g).periodScale σ₀ = P.collarLength B / 2 := by
        show π / (2 * π / P.interpolatedCollarLength g.depth σ₀) = _
        rw [← hAB.1]
        field_simp
        rfl
      have hmg : 0 ≤ P.collarMargin := by
        simp only [LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]
        linarith [ok.one_le_neckShift, par.scaleParameter_spec.2.2.2.2.1]
      rw [hZ, hell]
      show _ ≤ P.collarLength B / 2 - P.collarMargin ∧ m ≤ C * (P.collarLength B / 2 - _)
      exact ⟨hjk, hm.trans (mul_le_mul_of_nonneg_right hCE' (by linarith))⟩

instance instFactChartConditions [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence]
    [Fact HasUniformChartSpec] : Fact ChartConditions := ⟨chartConditions_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
