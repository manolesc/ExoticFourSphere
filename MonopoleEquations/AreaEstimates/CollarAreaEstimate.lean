import MonopoleEquations.AreaEstimates.CollarStripCovering
open scoped ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CollarAreaBound
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

variable (P : LengthIndependentData)

lemma collarLength_pos (hS : P.StandardHypotheses) {B : ℝ} (hB : P.baseBound ≤ B) : 0 < P.collarLength B := by
  have := (hS.isAdmissible.arctanSinh_estimate_of_threshold_le B hB).2; have := Real.pi_pos; linarith

lemma lintegral_areaDensity_strip_le (hS : P.StandardHypotheses) (hLc : TwoLogCosecantProfileProperties) {t B : ℝ} (hB : P.baseBound ≤ B) :
    ∫⁻ x in {x | |(P.complexCoordinate 6 B x).re| ≤ P.collarLength B / 2 - P.collarMargin ∧ |(P.complexCoordinate 6 B x).im| ≤ 2 * π}, P.areaDensity t 6 B x ≤
      ENNReal.ofReal (2 * (9 * Real.exp P.massConst) / P.collarMargin) * ENNReal.ofReal (2 * (2 * π)) := by
  have hB' : P.baseBound - 1 < B := by linarith
  obtain ⟨hZc, hZi⟩ := contDiff_complexCoordinate_and_injective P hS (τ := 6) hB'
  have hZd : Differentiable ℝ (P.complexCoordinate 6 B) := hZc.differentiable (by simp)
  have hAB := collarLength_pos P hS hB
  have hmg : 0 < P.collarMargin := by
    simp only [LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]; have := baseModulus_ge_two_thousand P hS; have := hS.isAdmissible.one_le_neckShift; linarith
  have hw0 : 0 ≤ P.collarLength B / 2 - P.collarMargin := by
    obtain ⟨g1, g2⟩ := hS.isAdmissible.arctanSinh_estimate_of_threshold_le B hB
    have h12 := arctanSinh_twelve_nonneg
    have hpi := Real.pi_pos
    have : 0 ≤ TubeModelGeometry.arctanSinh 12 * P.collarLength B / π := by
      apply div_nonneg _ hpi.le; apply mul_nonneg h12; linarith
    linarith
  have hc := hZc.continuous
  have hs : MeasurableSet {x | |(P.complexCoordinate 6 B x).re| ≤ P.collarLength B / 2 - P.collarMargin ∧ |(P.complexCoordinate 6 B x).im| ≤ 2 * π} := by
    apply IsClosed.measurableSet
    exact (isClosed_le (continuous_re.comp hc).abs continuous_const).inter
      (isClosed_le (continuous_im.comp hc).abs continuous_const)
  have key := lintegral_exp_mul_abs_det_le_of_injOn (U := P.density t 6 B) (T := {y : ℂ | |y.re| ≤ P.collarLength B / 2 - P.collarMargin ∧ |y.im| ≤ 2 * π})
    (g := fun y => ENNReal.ofReal (9 * Real.exp P.massConst / (P.collarLength B / 2 - |y.re|) ^ 2)) hZd hZi.injOn hs ?_ ?_
  · refine le_trans (le_of_eq_of_le rfl key) ?_
    have := lintegral_strip_ofReal_div_sub_abs_re_sq_le (9 * Real.exp P.massConst) (P.collarLength B / 2) (P.collarLength B / 2 - P.collarMargin) (2 * π) (by positivity) hw0
      (by linarith) (by positivity)
    rw [show P.collarLength B / 2 - (P.collarLength B / 2 - P.collarMargin) = P.collarMargin by ring] at this
    exact this
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hst := hS.densityProperties.density_eq_twoLogCosecantProfile_of_collar t B hB 6 le_rfl x (by linarith)
    rw [hst.2.2]
    apply ENNReal.ofReal_le_ofReal
    have ha : 0 < P.collarLength B / 2 - |(P.complexCoordinate 6 B x).re| := by linarith
    have hta : (P.collarLength B)⁻¹ * (P.collarLength B / 2 - |(P.complexCoordinate 6 B x).re|) ≤ 2 / 3 := by
      rw [inv_mul_le_iff₀ hAB]; have := abs_nonneg (P.complexCoordinate 6 B x).re; linarith
    have hb := hLc.exp_le_nine_div_sq (P.collarLength B)⁻¹ _ (inv_nonneg.2 hAB.le) ha hta
    rw [Real.exp_add]
    calc _ ≤ 9 / (P.collarLength B / 2 - |(P.complexCoordinate 6 B x).re|) ^ 2 * Real.exp P.massConst :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by ring
  · rintro _ ⟨x, hx, rfl⟩; exact hx

lemma lintegral_areaDensity_thickStrip_le (hS : P.StandardHypotheses) (F : (ℝ × ℝ) × ℂ → ℝ) (be' : ℂ → ℝ) (S' K : Set ℂ) (M : ℝ) {t B : ℝ}
    (hB : P.baseBound ≤ B) (hKc : IsClosed K) (hKS : K ⊆ S') (hS'Y : S' ⊆ P.thickStrip 4)
    (hY : ∀ x, P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4 →
      (x ∈ offPunctures P.baseModulus ↔ P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ S') ∧ (x ∈ offPunctures P.baseModulus →
        P.cuspDepthOfData x = be' (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) ∧
        ∀ t, P.density t 6 B x = F (((P.collarLength B)⁻¹, t), P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))))
    (hM : ∀ Y ∈ K, F (((P.collarLength B)⁻¹, t), Y) ≤ M) :
    ∫⁻ x in {x | P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ K}, P.areaDensity t 6 B x ≤
      ENNReal.ofReal (Real.exp M) * volume K := by
  have hB' : P.baseBound - 1 < B := by linarith
  obtain ⟨hZc, hZi⟩ := contDiff_complexCoordinate_and_injective P hS (τ := 6) hB'
  have hZd : Differentiable ℝ (P.complexCoordinate 6 B) := hZc.differentiable (by simp)
  have hs : MeasurableSet {x | P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ K} :=
    (hKc.preimage (hZc.continuous.sub continuous_const)).measurableSet
  have key := lintegral_exp_mul_abs_det_le_of_injOn (U := P.density t 6 B) (T := (fun y => y + (-((B / 2 : ℝ) : ℂ))) ⁻¹' K)
    (g := fun _ => ENNReal.ofReal (Real.exp M)) hZd hZi.injOn hs ?_ ?_
  · refine le_trans (le_of_eq_of_le rfl key) ?_
    rw [setLIntegral_const, measure_preimage_add_right]
  · intro x hx
    have hx' : P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ K := hx
    obtain ⟨hiff, hrest⟩ := hY x (hS'Y (hKS hx'))
    have hSf := hiff.2 (hKS hx')
    apply ENNReal.ofReal_le_ofReal
    rw [(hrest hSf).2 t]
    exact Real.exp_le_exp.2 (hM _ hx')
  · rintro _ ⟨x, hx, rfl⟩
    show P.complexCoordinate 6 B x + (-((B / 2 : ℝ) : ℂ)) ∈ K
    rw [← sub_eq_add_neg]; exact hx

theorem boundedAreaTimeSix (hS : P.StandardHypotheses) (hE : P.HasLocalEndModel) (hL : P.IsStationaryAfterSix) (hA : TwoArtanhHalfProperties) (hLc : TwoLogCosecantProfileProperties) : P.BoundedAreaTimeSix := by
  intro b
  obtain ⟨F, be', S', O, hS'o, hS'Y, hbe', hO, hF, hOS, hK, hpos, hY⟩ := hE
  obtain ⟨Kb, hKb⟩ : ∃ Kb : Set ℂ,
      Kb = {Y ∈ S' | Y ∈ closure (P.thickStrip 3) ∧ |Y.im| ≤ 2 * π ∧ be' Y ≤ b} := ⟨_, rfl⟩
  have hKbc : IsCompact Kb := hKb ▸ hK b
  have hKbS : Kb ⊆ S' := by rw [hKb]; exact fun Y hY => hY.1
  have hbec : ContinuousOn be' Kb := hbe'.continuousOn.mono hKbS
  obtain ⟨Q0, hQ0d⟩ : ∃ Q0 : Set ((ℝ × ℝ) × ℂ),
      Q0 = (Icc 0 (P.collarLength P.baseBound)⁻¹ ×ˢ Icc 0 (scaleOfModulus P.constants P.baseModulus)) ×ˢ Kb := ⟨_, rfl⟩
  have hQ0 : IsCompact Q0 := hQ0d ▸ (isCompact_Icc.prod isCompact_Icc).prod hKbc
  have hcont : ContinuousOn (fun q : (ℝ × ℝ) × ℂ => q.1.2 * (P.constants.lengthOffset + be' q.2)) Q0 := by
    apply (continuous_snd.comp continuous_fst).continuousOn.mul
    apply continuousOn_const.add
    exact hbec.comp continuous_snd.continuousOn (fun q hq => by rw [hQ0d] at hq; exact hq.2)
  obtain ⟨Q, hQd⟩ : ∃ Q : Set ((ℝ × ℝ) × ℂ),
      Q = Q0 ∩ (fun q : (ℝ × ℝ) × ℂ => q.1.2 * (P.constants.lengthOffset + be' q.2)) ⁻¹' Iic (1 / 2) := ⟨_, rfl⟩
  have hQc : IsCompact Q := by
    rw [hQd]
    exact hQ0.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hQ0.isClosed isClosed_Iic)
      inter_subset_left
  have hQO : Q ⊆ O := by
    rintro ⟨⟨τ', t⟩, Y⟩ hq
    rw [hQd, hQ0d] at hq
    obtain ⟨⟨⟨hτ, ht⟩, hYK⟩, hle⟩ := hq
    have hle' : t * (P.constants.lengthOffset + be' Y) ≤ 1 / 2 := hle
    exact (hpos τ' t hτ.1 hτ.2 ht Y (hKbS hYK) (by linarith)).1
  obtain ⟨M, hM⟩ := hQc.exists_bound_of_continuousOn (hF.continuousOn.mono hQO)
  have hmg : 0 < P.collarMargin := by
    simp only [LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]; have := baseModulus_ge_two_thousand P hS; have := hS.isAdmissible.one_le_neckShift; linarith
  have hCSt : 0 ≤ 2 * (9 * Real.exp P.massConst) / P.collarMargin * (2 * (2 * π)) := by positivity
  have hCTh : 0 ≤ Real.exp M * (volume Kb).toReal := by positivity
  refine ⟨441 * (2 * (9 * Real.exp P.massConst) / P.collarMargin * (2 * (2 * π)) + Real.exp M * (volume Kb).toReal), ?_⟩
  intro t ht B hB
  have hB' : P.baseBound - 1 < B := by linarith
  have hl4 : 4 ≤ P.baseModulus := by linarith [baseModulus_ge_two_thousand P hS]
  obtain ⟨Kt, hKt⟩ : ∃ Kt : Set ℂ, Kt = Kb ∩ (fun Y => t * (P.constants.lengthOffset + be' Y)) ⁻¹' Iic (1 / 2) := ⟨_, rfl⟩
  have hKtc : IsClosed Kt := by
    rw [hKt]
    exact (continuousOn_const.mul (continuousOn_const.add hbec)).preimage_isClosed_of_isClosed
      hKbc.isClosed isClosed_Iic
  have hKtb : Kt ⊆ Kb := by rw [hKt]; exact inter_subset_left
  have hAB0 := collarLength_pos P hS le_rfl
  have hABle : P.collarLength P.baseBound ≤ P.collarLength B := by simp only [LengthIndependentData.collarLength]; linarith
  have hMt : ∀ Y ∈ Kt, F (((P.collarLength B)⁻¹, t), Y) ≤ M := by
    intro Y hYt
    have hq : (((P.collarLength B)⁻¹, t), Y) ∈ Q := by
      rw [hQd, hQ0d]
      refine ⟨⟨⟨⟨inv_nonneg.2 (collarLength_pos P hS hB).le, inv_anti₀ hAB0 hABle⟩, ht⟩, hKtb hYt⟩, ?_⟩
      rw [hKt] at hYt; exact hYt.2
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ hq)
  obtain ⟨Ms, hMs⟩ : ∃ Ms : Set ℂ,
      Ms = {x | |(P.complexCoordinate 6 B x).re| ≤ P.collarLength B / 2 - P.collarMargin ∧ |(P.complexCoordinate 6 B x).im| ≤ 2 * π} := ⟨_, rfl⟩
  obtain ⟨Mt, hMtd⟩ : ∃ Mt : Set ℂ, Mt = {x | P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ Kt} := ⟨_, rfl⟩
  have hone : ∀ c : ℂ, (∀ x, P.areaDensity t 6 B (x + c) = P.areaDensity t 6 B x) →
      ∫⁻ x in (fun x => x + c) ⁻¹' (Ms ∪ Mt), P.areaDensity t 6 B x ≤
        ENNReal.ofReal (2 * (9 * Real.exp P.massConst) / P.collarMargin * (2 * (2 * π))) +
          ENNReal.ofReal (Real.exp M * (volume Kb).toReal) := by
    intro c hc
    rw [setLIntegral_preimage_add_right_eq c hc]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · rw [hMs, ENNReal.ofReal_mul (by positivity)]
      exact lintegral_areaDensity_strip_le P hS hLc hB
    · rw [hMtd]
      refine (lintegral_areaDensity_thickStrip_le P hS F be' S' Kt M hB hKtc (hKtb.trans hKbS) hS'Y (hY B hB) hMt).trans ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hKbc.measure_lt_top.ne]
      gcongr
  have hcov : P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b} ⊆ ⋃ p : (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10),
      (fun x => x + rectangularLatticePoint P.baseModulus p.1.1 p.1.2) ⁻¹' (Ms ∪ Mt) := by
    rintro x ⟨⟨⟨hF0, hSf⟩, htx⟩, hbx⟩
    have hbx' : P.cuspDepthOfData x ≤ b := hbx
    obtain ⟨h1, h2⟩ := bound_of_mem_fundamentalRectangle P hA hl4 x hF0
    obtain ⟨j, hj, k, hk, hc⟩ := exists_latticeShift_mem_strip_or_thickStrip P hS hL hB x h1 h2
    refine mem_iUnion.2 ⟨⟨(j, k), Finset.mem_product.2 ⟨hj, hk⟩⟩, ?_⟩
    show x + rectangularLatticePoint P.baseModulus j k ∈ Ms ∪ Mt
    rcases hc with hc | hc
    · left; rw [hMs]; exact hc
    · right
      have hYr4 : P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k) - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4 := by
        have h3 := hc.1
        simp only [LengthIndependentData.thickStrip, mem_ofPred_eq] at h3 ⊢
        constructor <;> linarith [h3.1, h3.2]
      have hSy : x + rectangularLatticePoint P.baseModulus j k ∈ offPunctures P.baseModulus := (add_latticePoint_mem_offPunctures_iff P hA hl4 x j k).2 hSf
      obtain ⟨hiff, hrest⟩ := hY B hB _ hYr4
      have hbe := (hrest hSy).1
      have hbey : P.cuspDepthOfData (x + rectangularLatticePoint P.baseModulus j k) = P.cuspDepthOfData x := hS.cuspDepthProperties.cuspDepth_add_latticePoint x j k
      rw [hMtd, hKt, hKb]
      refine ⟨⟨hiff.1 hSy, subset_closure hc.1, ?_, ?_⟩, ?_⟩
      · simpa using hc.2
      · rw [← hbe, hbey]; exact hbx'
      · show t * (P.constants.lengthOffset + be' _) ≤ 1 / 2
        rw [← hbe, hbey]; exact htx
  calc ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b}, P.areaDensity t 6 B x
      ≤ ∫⁻ x in ⋃ p : (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10),
          (fun x => x + rectangularLatticePoint P.baseModulus p.1.1 p.1.2) ⁻¹' (Ms ∪ Mt), P.areaDensity t 6 B x := lintegral_mono_set hcov
    _ ≤ ∑' p : (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10),
          ∫⁻ x in (fun x => x + rectangularLatticePoint P.baseModulus p.1.1 p.1.2) ⁻¹' (Ms ∪ Mt), P.areaDensity t 6 B x :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' _p : (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10),
          (ENNReal.ofReal (2 * (9 * Real.exp P.massConst) / P.collarMargin * (2 * (2 * π))) +
            ENNReal.ofReal (Real.exp M * (volume Kb).toReal)) :=
        ENNReal.tsum_le_tsum fun p => hone _ fun x => areaDensity_add_latticePoint P hS hB x _ _
    _ = 441 * (ENNReal.ofReal (2 * (9 * Real.exp P.massConst) / P.collarMargin * (2 * (2 * π))) +
            ENNReal.ofReal (Real.exp M * (volume Kb).toReal)) := by
        have hcard : (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).card = 441 := by
          rw [Finset.card_product, Int.card_Icc]; rfl
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hcard]
        norm_num
    _ = _ := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 441 by norm_num), ENNReal.ofReal_add hCSt hCTh,
          ENNReal.ofReal_ofNat]

end MonopoleEquations.CollarAreaBound

namespace MonopoleEquations.SurfaceDegenerationHypotheses
theorem endAreaEstimate [Fact LateTimeIndependence] [Fact TwoArtanhHalfProperties] [Fact TwoLogCosecantProfileProperties] : EndAreaEstimate := fun P hS hE =>
  MonopoleEquations.CollarAreaBound.boundedAreaTimeSix P hS hE ((Fact.out : LateTimeIndependence) P hS) Fact.out Fact.out
instance instFactEndAreaEstimate [Fact LateTimeIndependence] [Fact TwoArtanhHalfProperties] [Fact TwoLogCosecantProfileProperties] :
    Fact EndAreaEstimate := ⟨endAreaEstimate⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
