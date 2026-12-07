import MonopoleEquations.NeckSplicingLimits.AffineRescaleSegments
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open NeckTransportEstimates

set_option maxHeartbeats 1600000 in
theorem tendstoTransportAcrossNeck [Fact SegmentTransportProperties] [Fact SegmentNeckWeightIntegralBound] [Fact AffinePullbackPropertiesHold] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties] :
    TendstoTransportAcrossNeck := by
  intro r s ι l U A z lam L L₀ z' ρ L' L₀' W att g g' v A' K K' hE hv hK hK' hF hF' hA' ι₀ hι₀ hN
    Y Y' d μ Y₀ Y₀' θ₀ hθ₀ hY hY' hd hμl hμρ hray hne hsegW hsegK' hna hinfU hinf
  obtain ⟨hUo, hWo, hattW⟩ := hE.isOpen_and_isOpen_and_mem
  obtain ⟨hLt, hL₀, hL't, hL₀'⟩ := hE.tendsto_linear_isInvertible
  obtain ⟨yat, hyat, hzat⟩ := hE.exists_tendsto_center
  have hAp := (Fact.out : AffinePullbackPropertiesHold)
  set a₀ := L₀ θ₀ with ha₀_def
  set b₀ := L₀' (Y₀' - att) with hb₀_def
  have ha₀ : a₀ ≠ 0 := by simpa using hna 0 le_rfl
  have hb₀ : b₀ ≠ 0 := by
    intro h
    apply hne
    have := hL₀'.inverse_apply_self (Y₀' - att)
    rw [← hb₀_def, h, map_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have na₀ : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀
  have nb₀ : 0 < ‖b₀‖ := norm_pos_iff.2 hb₀
  obtain ⟨m, hm0, hm⟩ := exists_pos_mul_add_le_norm_smul_add_smul hb₀ hna
  set ε := min (m / 2) (min (‖a₀‖ / 4) (‖b₀‖ / 4)) with hε_def
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hεm : ε ≤ m / 2 := min_le_left _ _
  have hεa : ε ≤ ‖a₀‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ‖b₀‖ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set c := min (1 / 3 : ℝ) (m / 2 / (‖a₀‖ + ‖b₀‖ + m / 2)) with hc_def
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  obtain ⟨θ, hθ, hND⟩ := hN
  obtain ⟨Cs, hCs, hSI⟩ := (Fact.out : SegmentNeckWeightIntegralBound) θ c hθ hc0
  obtain ⟨εW, hεW, hSW⟩ := exists_cthickening_segment_subset hWo hsegW
  have hScpt : IsCompact (cthickening εW (segment ℝ Y₀' att)) := (isCompact_segment _ _).cthickening
  set Th := thickening εW (segment ℝ Y₀' att) with hTh_def
  have hTho : IsOpen Th := isOpen_thickening
  have hThc : Convex ℝ Th := (convex_segment _ _).thickening εW
  have hThK : Th ⊆ cthickening εW (segment ℝ Y₀' att) := thickening_subset_cthickening _ _
  have hThW : Th ⊆ W := hThK.trans hSW
  have hsegT : segment ℝ Y₀' att ⊆ Th := self_subset_thickening hεW _
  have hattT : att ∈ Th := hsegT (right_mem_segment _ _ _)
  have hY₀'T : Y₀' ∈ Th := hsegT (left_mem_segment _ _ _)
  have hPA' := (Fact.out : SegmentTransportProperties) r s Th A' hTho hThc (hA'.mono hThW)
  have hPv := (Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn
  rw [Metric.tendsto_nhds]
  intro e he
  set e' := e / 10 with he'_def
  have he' : 0 < e' := by positivity
  set η := e / (10 * (2 + 4 * Cs)) with hη_def
  have hη : 0 < η := by positivity
  have hcont : ContinuousAt (fun t : ℝ => segmentParallelTransport A' Y₀' (att + t • (Y₀' - att))) 0 := by
    have h1 : ContinuousAt (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport A' w.1 w.2) (Y₀', att + (0 : ℝ) • (Y₀' - att)) := by
      rw [zero_smul, add_zero]
      exact hPA'.2.1.continuousOn.continuousAt ((hTho.prod hTho).mem_nhds ⟨hY₀'T, hattT⟩)
    exact h1.comp (f := fun t : ℝ => (Y₀', att + t • (Y₀' - att))) (by fun_prop)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := Metric.continuousAt_iff.1 hcont e' he'
  obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hinf e' he')
  set R'₀ := max R1 (max (‖Y₀‖ + 1) (max ((‖L₀ Y₀‖ + 1) / (ε / 2)) 1)) with hR'₀_def
  have hR1le : R1 ≤ R'₀ := le_max_left _ _
  have hYle : ‖Y₀‖ + 1 ≤ R'₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hXle : (‖L₀ Y₀‖ + 1) / (ε / 2) ≤ R'₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h1le : (1 : ℝ) ≤ R'₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set δ₀ := min (‖b₀‖ * τ₁) (2 * ‖b₀‖) with hδ₀_def
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨R, hR, δ, hδ, hev⟩ := hND η hη 4 (by norm_num) (R'₀ * ‖a₀‖ / 2) δ₀ hδ₀
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  set R' := 2 * R / ‖a₀‖ with hR'_def
  have hR'a : R' * ‖a₀‖ = 2 * R := by rw [hR'_def]; field_simp
  have hR'ge : R'₀ ≤ R' := by rw [hR'_def, le_div_iff₀ na₀]; linarith
  set τ := δ / (2 * ‖b₀‖) with hτ_def
  have hτ0 : 0 < τ := div_pos hδ.1 (by positivity)
  have hτb : τ * (2 * ‖b₀‖) = δ := by rw [hτ_def]; field_simp
  have hτ1 : τ ≤ 1 := by
    rw [hτ_def, div_le_one (by positivity)]; exact hδ.2.trans (min_le_right _ _)
  have hττ : τ < τ₁ := by
    have : δ ≤ ‖b₀‖ * τ₁ := hδ.2.trans (min_le_left _ _)
    rw [hτ_def, div_lt_iff₀ (by positivity)]; nlinarith
  set Q₀ := att + τ • (Y₀' - att) with hQ₀_def
  set Y1₀ := Y₀ + R' • θ₀ with hY1₀_def
  have hY1₀ne : Y1₀ ≠ 0 := by
    intro h0
    have := norm_sub_norm_le (R' • θ₀) (-Y₀)
    rw [sub_neg_eq_add, norm_neg, norm_smul, hθ₀, Real.norm_of_nonneg (by linarith), add_comm, ← hY1₀_def,
      h0, norm_zero] at this
    linarith
  have hseg1 : segment ℝ Y1₀ Y₀ ⊆ Kᶜ := by
    rw [segment_symm]
    refine segment_subset_of_forall_add_smul_sub_mem fun t ht => ?_
    have : Y₀ + t • (Y1₀ - Y₀) = Y₀ + (t * R') • θ₀ := by rw [hY1₀_def, add_sub_cancel_left, smul_smul]
    rw [this]
    exact hray _ (mul_nonneg ht.1 (by linarith))
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨ε1, hε1, hK1⟩ := exists_cthickening_segment_subset hKo hseg1
  obtain ⟨O1, hO1, hKO1, hUg⟩ := exists_isOpen_superset_eventually_isSmoothUnitaryOn hF.1 (isCompact_segment _ _).cthickening hK1
  have hQ₀S : Q₀ ∈ segment ℝ Y₀' att := mem_segment_of_smul_add_smul_eq hτ0.le hτ1 (by rw [hQ₀_def]; module)
  have hQ₀T : Q₀ ∈ Th := hsegT hQ₀S
  have hseg2 : segment ℝ Y₀' Q₀ ⊆ W \ K' := by
    refine segment_subset_of_forall_add_smul_sub_mem fun t ht => ?_
    have e1 : Y₀' + t • (Q₀ - Y₀') = Y₀' + (t * (1 - τ)) • (att - Y₀') := by rw [hQ₀_def]; module
    have hs' : t * (1 - τ) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 (by linarith), by nlinarith [ht.1, ht.2]⟩
    have hmem : Y₀' + (t * (1 - τ)) • (att - Y₀') ∈ segment ℝ Y₀' att := add_smul_sub_mem_segment hs'
    rw [e1]
    refine ⟨hsegW hmem, fun hK'm => ?_⟩
    have h1 := hsegK' _ hmem hK'm
    have h2 : (1 - t * (1 - τ)) • (Y₀' - att) = 0 := by
      calc (1 - t * (1 - τ)) • (Y₀' - att) = Y₀' + (t * (1 - τ)) • (att - Y₀') - att := by module
        _ = 0 := by rw [h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · nlinarith [ht.1, ht.2]
    · exact hne (sub_eq_zero.1 h3)
  have hW'o : IsOpen (W \ K') := hWo.sdiff hK'.isClosed
  obtain ⟨ε2, hε2, hK2⟩ := exists_cthickening_segment_subset hW'o hseg2
  obtain ⟨O2, hO2, hKO2, hUg'⟩ := exists_isOpen_superset_eventually_isSmoothUnitaryOn hF'.1 (isCompact_segment _ _).cthickening hK2
  set u : ι → RealFourSpace := fun n => L n (Y n) with hu_def
  have hu : Tendsto u l (𝓝 (L₀ Y₀)) := tendsto_apply_of_tendsto hLt hY
  set Y1 : ι → RealFourSpace := fun n => Y n + R' • (L n).inverse (d n) with hY1_def
  have hY1 : Tendsto Y1 l (𝓝 Y1₀) := by
    have := hY.add ((tendsto_apply_of_tendsto (tendsto_inverse_and_eventually_isInvertible hL₀ hLt).1 hd).const_smul R')
    rwa [hL₀.inverse_apply_self] at this
  have hsum : Tendsto (fun n => (ρ n)⁻¹ • (lam n • u n + μ n • d n)) l (𝓝 0) := by
    have := (tendsto_inv_smul_smul_of_div_tendsto_zero hE.tendsto_scale_ratio_zero hu).add (tendsto_inv_smul_smul_of_div_tendsto_zero hμρ hd)
    simpa [smul_add] using this
  set Wp : ι → RealFourSpace := fun n => yat n + (L' n).inverse ((ρ n)⁻¹ • (lam n • u n + μ n • d n)) with hWp_def
  have hWp : Tendsto Wp l (𝓝 att) := tendsto_add_inverse_smul hL₀' hL't hyat hsum
  set Q : ι → RealFourSpace := fun n => Wp n + τ • (Y' n - Wp n) with hQ_def
  have hQ : Tendsto Q l (𝓝 Q₀) := hWp.add ((hY'.sub hWp).const_smul τ)
  set Py : ι → RealFourSpace := fun n => yat n + (L' n).inverse ((ρ n)⁻¹ • (lam n • u n)) with hPy_def
  have hPy : Tendsto Py l (𝓝 att) := tendsto_add_inverse_smul hL₀' hL't hyat (tendsto_inv_smul_smul_of_div_tendsto_zero hE.tendsto_scale_ratio_zero hu)
  set Px : ι → RealFourSpace := fun n => yat n + (L' n).inverse ((ρ n)⁻¹ • (lam n • u n + (R' * lam n) • d n))
    with hPx_def
  have hPx : Tendsto Px l (𝓝 att) := by
    refine tendsto_add_inverse_smul hL₀' hL't hyat ((tendsto_inv_smul_smul_of_div_tendsto_zero hE.tendsto_scale_ratio_zero (hu.add (hd.const_smul R'))).congr fun n => ?_)
    rw [smul_add, smul_smul, mul_comm]
  set bb : ι → RealFourSpace := fun n => (ρ n)⁻¹ • (affineRescale (z' n) (ρ n) (L' n) (Y' n) -
    (affineRescale (z n) (lam n) (L n) (Y n) + μ n • d n)) with hbb_def
  have hbb : Tendsto bb l (𝓝 b₀) := by
    have h1 := (tendsto_apply_of_tendsto hL't (hY'.sub hyat)).sub hsum
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hzat, hE.eventually_scale_pos] with n hz hp
    have hρ : ρ n ≠ 0 := hp.2.1.ne'
    simp only [affineRescale] at hz
    simp only [hbb_def, affineRescale, hz, hu_def]
    have : z' n + ρ n • L' n (Y' n) - (z' n + ρ n • L' n (yat n) + lam n • L n (Y n) + μ n • d n) =
        ρ n • L' n (Y' n - yat n) - (lam n • L n (Y n) + μ n • d n) := by rw [map_sub, smul_sub]; abel
    rw [this, smul_sub, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  have hlm : Tendsto (fun n => lam n / μ n) l (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp hμl
    refine this.congr fun n => ?_
    simp [inv_div]
  have hda : Tendsto (fun n => d n + (lam n / μ n) • u n) l (𝓝 a₀) := by
    have := hd.add (hlm.smul hu)
    simpa using this
  have L1 := tendsto_segmentParallelTransport hF.2 hY1 hY hseg1
  have L6 := tendsto_segmentParallelTransport hF'.2 hY' hQ hseg2
  have Lg : Tendsto (fun n => v.clutchingMap (Y1 n)) l (𝓝 (v.clutchingMap Y1₀)) :=
    ((hv.isClutchingMap.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hY1₀ne)).tendsto).comp hY1
  set K1 := R' + 2 * R / m + 1 with hK1_def
  set κ := δ / (16 * (‖a₀‖ + ε)) with hκ_def
  have hκ : 0 < κ := by
    rw [hκ_def]; apply div_pos hδ.1; linarith
  have ev8 : ∀ᶠ n in (l : Filter ι), ‖d n - a₀‖ ≤ ε / 2 :=
    (Metric.tendsto_nhds.1 hd (ε / 2) (by positivity)).mono fun n hn => by
      rw [dist_eq_norm] at hn; exact hn.le
  have ev9 : ∀ᶠ n in (l : Filter ι), ‖u n‖ ≤ R' * (ε / 2) := by
    filter_upwards [Metric.tendsto_nhds.1 hu 1 one_pos] with n hn
    rw [dist_eq_norm] at hn
    have h1 : ‖u n‖ ≤ ‖L₀ Y₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (u n) (L₀ Y₀); linarith
    have h2 : ‖L₀ Y₀‖ + 1 ≤ R'₀ * (ε / 2) := (div_le_iff₀ (by positivity)).1 hXle
    have h3 : R'₀ * (ε / 2) ≤ R' * (ε / 2) := mul_le_mul_of_nonneg_right hR'ge (by positivity)
    linarith
  have ev10 : ∀ᶠ n in (l : Filter ι), K1 ≤ μ n / lam n := hμl.eventually (eventually_ge_atTop K1)
  have ev11 : ∀ᶠ n in (l : Filter ι), μ n / ρ n < κ :=
    (Metric.tendsto_nhds.1 hμρ κ hκ).mono fun n hn => by
      rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
  have ev12 : ∀ᶠ n in (l : Filter ι), ‖d n + (lam n / μ n) • u n - a₀‖ ≤ ε :=
    (Metric.tendsto_nhds.1 hda ε hε0).mono fun n hn => by rw [dist_eq_norm] at hn; exact hn.le
  have ev13 : ∀ᶠ n in (l : Filter ι), ‖bb n - b₀‖ ≤ ε :=
    (Metric.tendsto_nhds.1 hbb ε hε0).mono fun n hn => by rw [dist_eq_norm] at hn; exact hn.le
  have ev17 := hPy.eventually (hTho.mem_nhds hattT)
  have ev18 := hPx.eventually (hTho.mem_nhds hattT)
  have ev19 := hWp.eventually (hTho.mem_nhds hattT)
  have ev20 := hQ.eventually (hTho.mem_nhds hQ₀T)
  have ev21 := hY'.eventually (hTho.mem_nhds hY₀'T)
  have ev22 := eventually_segment_subset_thickening hY1 hY hε1
  have ev23 := eventually_segment_subset_thickening hY' hQ hε2
  have ev26 := Metric.tendsto_nhds.1 L1 e' he'
  have ev27 := Metric.tendsto_nhds.1 L6 e' he'
  have ev28 := Metric.tendsto_nhds.1 Lg e' he'
  filter_upwards [hE.eventually_scale_pos, hE.eventually_contDiffOn, hE.eventually_mapsTo_of_isCompact _ hSW hScpt, (tendsto_inverse_and_eventually_isInvertible hL₀ hLt).2, (tendsto_inverse_and_eventually_isInvertible hL₀' hL't).2,
    hzat, hev, ev8, ev9, ev10, ev11, ev12, ev13, ev17, ev18, ev19, ev20, ev21, ev22, ev23, hUg, hUg',
    ev26, ev27, ev28] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h17 h18 h19 h20 h21 h22 h23 h24 h25
    h26 h27 h28
  obtain ⟨hlam, hρ, -⟩ := h1
  obtain ⟨σ, hσU, hσA, hσm1, hσm2⟩ := h7
  have hρ0 : ρ n ≠ 0 := hρ.ne'
  set C := rescaledChartPreimage (z' n) (ρ n) (L' n) Th with hC_def
  have hCo : IsOpen C := isOpen_rescaledChartPreimage hTho
  have hCc : Convex ℝ C := convex_rescaledChartPreimage hThc
  have hAC : ContDiffOn ℝ ∞ (A n) C := h2.mono (rescaledChartPreimage_subset h5 hρ0 hThK h3)
  have hR'1 : 1 ≤ R' := h1le.trans hR'ge
  have hmR : 0 ≤ 2 * R / m := by positivity
  have hμge : K1 * lam n ≤ μ n := by have := (le_div_iff₀ hlam).1 h10; linarith
  have hμ0 : 0 < μ n := by
    have : lam n ≤ K1 * lam n := by rw [hK1_def]; nlinarith
    linarith
  have h10' : R' * lam n ≤ μ n := by
    have : R' * lam n ≤ K1 * lam n := by rw [hK1_def]; nlinarith
    linarith
  have h15' : R * lam n < m / 2 * μ n := by
    have e0 : m / 2 * (2 * R / m) = R := by field_simp
    have hpos : 0 < (m / 2 * R' + m / 2) * lam n := by positivity
    calc R * lam n < R * lam n + (m / 2 * R' + m / 2) * lam n := by linarith
      _ = m / 2 * (K1 * lam n) := by rw [hK1_def]; field_simp; ring
      _ ≤ m / 2 * μ n := mul_le_mul_of_nonneg_left hμge (by positivity)
  have hμρ' : μ n < κ * ρ n := (div_lt_iff₀ hρ).1 h11
  have h14' : (‖a₀‖ + ε) * μ n < δ * ρ n / 8 := by
    have h1' : (‖a₀‖ + ε) * μ n < (‖a₀‖ + ε) * (κ * ρ n) := mul_lt_mul_of_pos_left hμρ' (by positivity)
    have e2 : (‖a₀‖ + ε) * (κ * ρ n) = δ * ρ n / 16 := by rw [hκ_def]; field_simp
    have : 0 < δ * ρ n := mul_pos hδ.1 hρ
    linarith
  have h11' : (2 * ‖a₀‖ + ε) * μ n < δ * ρ n := by
    have : (2 * ‖a₀‖ + ε) * μ n ≤ 2 * ((‖a₀‖ + ε) * μ n) := by nlinarith
    have : 0 < δ * ρ n := mul_pos hδ.1 hρ
    linarith
  set y := affineRescale (z n) (lam n) (L n) (Y n) with hy_def
  set w := y + μ n • d n with hw_def
  set p := affineRescale (z' n) (ρ n) (L' n) (Y' n) with hp_def
  set x1 := z n + lam n • u n + (R' * lam n) • d n with hx1_def
  set q := z n + lam n • u n + μ n • d n + (τ * ρ n) • bb n with hq_def
  have hx1e : affineRescale (z n) (lam n) (L n) (Y1 n) = x1 := by
    simp only [hY1_def, hx1_def, hu_def, affineRescale, map_add, map_smul, h4.self_apply_inverse]
    module
  have hwe : w = z n + lam n • u n + μ n • d n := rfl
  have hbbe : (τ * ρ n) • bb n = τ • (p - w) := by
    show (τ * ρ n) • ((ρ n)⁻¹ • (p - w)) = τ • (p - w)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hρ0, mul_one]
  have hqe : q = w + τ • (p - w) := by
    rw [hq_def, hbbe, hwe]
  have hWpe : affineRescale (z' n) (ρ n) (L' n) (Wp n) = w := by
    simp only [hWp_def]
    rw [affineRescale_add_inverse_smul h5 hρ0 h6, hwe, add_assoc]
  have hQe : affineRescale (z' n) (ρ n) (L' n) (Q n) = q := by
    simp only [hQ_def]
    rw [affineRescale_add_smul_sub, hWpe, hqe]
  have hPye : affineRescale (z' n) (ρ n) (L' n) (Py n) = y := by
    simp only [hPy_def]
    rw [affineRescale_add_inverse_smul h5 hρ0 h6]
    rfl
  have hPxe : affineRescale (z' n) (ρ n) (L' n) (Px n) = x1 := by
    simp only [hPx_def]
    rw [affineRescale_add_inverse_smul h5 hρ0 h6, hx1_def, add_assoc]
  have hyC : y ∈ C := by rw [← hPye]; exact affineRescale_mem_rescaledChartPreimage h5 hρ0 h17
  have hx1C : x1 ∈ C := by rw [← hPxe]; exact affineRescale_mem_rescaledChartPreimage h5 hρ0 h18
  have hwC : w ∈ C := by rw [← hWpe]; exact affineRescale_mem_rescaledChartPreimage h5 hρ0 h19
  have hqC : q ∈ C := by rw [← hQe]; exact affineRescale_mem_rescaledChartPreimage h5 hρ0 h20
  have hpC : p ∈ C := affineRescale_mem_rescaledChartPreimage h5 hρ0 h21
  have G1 := norm_bounds_inner_neck_segment (z := z n) (u := u n) (d := d n) (B := δ * ρ n) hlam hR0 na₀ hR'a hεa hε0.le h8 h9 h10' h11'
  have G2 := norm_bounds_outer_neck_segment (z := z n) (u := u n) (bb := bb n) hm hm0 hε0.le hεm hεb hμ0 h12 h13 hτ0.le hτb hρ h14' h15'
  have hg1 : ∀ t ∈ Icc (0 : ℝ) 1, R * lam n < ‖x1 + t • (w - x1) - z n‖ ∧ ‖x1 + t • (w - x1) - z n‖ < δ * ρ n ∧
      c * (‖x1 - z n‖ + t * ‖w - x1‖) ≤ ‖x1 + t • (w - x1) - z n‖ := fun t ht => by
    obtain ⟨a1, a2, a3⟩ := G1.2 t ht
    refine ⟨a1, a2, le_trans ?_ a3⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg (norm_nonneg _) (mul_nonneg ht.1 (norm_nonneg _)))
  have hg2 : ∀ t ∈ Icc (0 : ℝ) 1, R * lam n < ‖w + t • (q - w) - z n‖ ∧ ‖w + t • (q - w) - z n‖ < δ * ρ n ∧
      c * (‖w - z n‖ + t * ‖q - w‖) ≤ ‖w + t • (q - w) - z n‖ := fun t ht => by
    obtain ⟨a1, a2, a3⟩ := G2.2 t ht
    refine ⟨a1, a2, le_trans ?_ a3⟩
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg (norm_nonneg _) (mul_nonneg ht.1 (norm_nonneg _)))
  have hx1s : x1 ∈ segment ℝ w y := by
    refine mem_segment_of_smul_add_smul_eq (a := R' * lam n / μ n) (div_nonneg (by positivity) hμ0.le) ((div_le_one hμ0).2 h10') ?_
    have e : R' * lam n / μ n * μ n = R' * lam n := div_mul_cancel₀ _ hμ0.ne'
    calc (R' * lam n / μ n) • w + (1 - R' * lam n / μ n) • y = y + (R' * lam n / μ n * μ n) • d n := by
          rw [hw_def]; module
      _ = y + (R' * lam n) • d n := by rw [e]
      _ = x1 := rfl
  have hqs : q ∈ segment ℝ p w := mem_segment_of_smul_add_smul_eq hτ0.le hτ1 (by rw [hqe]; module)
  have hsegO1 : segment ℝ (Y1 n) (Y n) ⊆ O1 := h22.trans ((thickening_subset_cthickening _ _).trans hKO1)
  have hx1C' : affineRescale (z n) (lam n) (L n) (Y1 n) ∈ C := by rw [hx1e]; exact hx1C
  have hAP := hAp r s (A n) (z n) (lam n) (L n)
  have hcA : ContinuousOn (affinePullback (A n) (z n) (lam n) (L n)) (segment ℝ (Y1 n) (Y n)) :=
    (hAP.2.2.2.2.1 C hAC).continuousOn.mono (segment_subset_preimage_affineRescale hCc hx1C' hyC)
  have e1 := segmentParallelTransport_gaugeTransform _ _ _ hcA O1 (g n) hO1 hsegO1 h24
  have e2 := hAP.1 (Y1 n) (Y n) (hAC.continuousOn.mono (hCc.segment_subset hx1C' hyC))
  rw [e1, e2, hx1e, dist_eq_norm] at h26
  have hsegO2 : segment ℝ (Y' n) (Q n) ⊆ O2 := h23.trans ((thickening_subset_cthickening _ _).trans hKO2)
  have hQC' : affineRescale (z' n) (ρ n) (L' n) (Q n) ∈ C := by rw [hQe]; exact hqC
  have hAP' := hAp r s (A n) (z' n) (ρ n) (L' n)
  have hcA' : ContinuousOn (affinePullback (A n) (z' n) (ρ n) (L' n)) (segment ℝ (Y' n) (Q n)) :=
    (hAP'.2.2.2.2.1 C hAC).continuousOn.mono (segment_subset_preimage_affineRescale hCc hpC hQC')
  have e1' := segmentParallelTransport_gaugeTransform _ _ _ hcA' O2 (g' n) hO2 hsegO2 h25
  have e2' := hAP'.1 (Y' n) (Q n) (hAC.continuousOn.mono (hCc.segment_subset hpC hQC'))
  rw [e1', e2', hQe, dist_eq_norm] at h27
  have hx1ann : affineRescale (z n) (lam n) (L n) (Y1 n) ∈ annulus (z n) (R * lam n) (4 * R * lam n) := by
    rw [hx1e]; exact mem_annulus G1.1.1 G1.1.2
  have m1 := hσm1 (Y1 n) hx1ann
  rw [hx1e] at m1
  rw [dist_eq_norm] at h28
  have H2 : ‖g n (Y1 n) * star (σ x1) - v.clutchingMap Y1₀‖ ≤ η + e' :=
    calc _ ≤ ‖g n (Y1 n) * star (σ x1) - v.clutchingMap (Y1 n)‖ + ‖v.clutchingMap (Y1 n) - v.clutchingMap Y1₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + e' := add_le_add m1 h28.le
  have hqann : affineRescale (z' n) (ρ n) (L' n) (Q n) ∈ annulus (z n) (δ * ρ n / 4) (δ * ρ n) := by
    rw [hQe]; exact mem_annulus G2.1.1 G2.1.2
  have m2 := hσm2 (Q n) hqann
  rw [hQe] at m2
  have H7 := hR1 R' (hR1le.trans hR'ge)
  rw [dist_eq_norm] at H7
  have H8 := hτ₁' (x := τ) (by rw [dist_zero_right, Real.norm_of_nonneg hτ0.le]; exact hττ)
  simp only [zero_smul, add_zero] at H8
  rw [dist_eq_norm] at H8
  have u1 := h24.mem_unitary _ (hsegO1 (right_mem_segment _ _ _))
  have u2 := h24.mem_unitary _ (hsegO1 (left_mem_segment _ _ _))
  have u6 := h25.mem_unitary _ (hsegO2 (right_mem_segment _ _ _))
  have u7 := h25.mem_unitary _ (hsegO2 (left_mem_segment _ _ _))
  have w1 := (hPv.1 Y1₀ (mem_univ _) Y₀ (mem_univ _)).1
  have w2 := hv.isClutchingMap.2 Y1₀ hY1₀ne
  have w6 := (hPA'.1 Y₀' hY₀'T Q₀ hQ₀T).1
  have HC := norm_transport_across_neck_sub_le hCo hCc hAC hθ (mul_pos hR0 hlam) (mul_pos hδ.1 hρ) hη.le hSI hσU hσA hyC hx1C hwC hqC
    hpC hx1s hqs hg1 hg2 u1 u2 u6 u7 w1 w2 w6 hinfU hι₀ h26.le H2 m2 h27.le H7.le H8.le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt HC ?_
  have : 2 * η + 4 * (η * Cs) = e / 10 := by rw [hη_def]; field_simp
  rw [he'_def]
  linarith

instance instFactNeckLinkConstruction
    [Fact SegmentTransportProperties] [Fact SegmentNeckWeightIntegralBound] [Fact AffinePullbackPropertiesHold] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties] : Fact TendstoTransportAcrossNeck :=
  ⟨tendstoTransportAcrossNeck⟩

end MonopoleEquations
