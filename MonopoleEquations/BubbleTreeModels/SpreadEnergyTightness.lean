import MonopoleEquations.BubbleTreeModels.EnergyConcentrationRescaling
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationRescaling

theorem exists_tendsto_atTop_eventually_not {ι : Type} {l : Filter ι} (Q : ℕ → ι → Prop) (hbad : ∀ j, ∀ᶠ n in l, ¬ Q j n)
    (hgood : ∀ᶠ n in l, ∃ j, Q j n) : ∃ J : ι → ℕ, Tendsto J l atTop ∧ ∀ᶠ n in l, ¬ Q (J n) n := by
  classical
  refine ⟨fun n => if h : ∃ j, Q j n then Nat.find h - 1 else 0, ?_, ?_⟩
  · rw [Filter.tendsto_atTop]
    intro K
    filter_upwards [hgood, (Filter.eventually_all_finset (Finset.range (K + 2))).2 fun i _ => hbad i]
      with n hn hK'
    rw [dif_pos hn]
    have : K + 2 ≤ Nat.find hn := (Nat.le_find_iff hn _).2 fun m hm => hK' m (Finset.mem_range.2 hm)
    omega
  · filter_upwards [hgood, hbad 0] with n hn h0
    rw [dif_pos hn]
    have hpos : 0 < Nat.find hn := Nat.pos_of_ne_zero fun h => h0 (h ▸ Nat.find_spec hn)
    exact Nat.find_min hn (by omega)

end EnergyConcentrationRescaling
open EnergyConcentrationRescaling

theorem spreadEnergyTight [Fact LeftRightMulIsDoubleCover] : SpreadEnergyTight := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 _ p ε₀ k C ι l z χ T S g m lam ch zv gv hc a δ hδ
  classical
  set f : ι → RealFourSpace → ℝ := fun n u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u *
    ((𝒟.metric (z n).time).frame a).volumeDensity u with hf_def
  have hsp : ∀ n y μ, ((BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : B.EquivalentOffFinite) (z n) (χ n)).localModel 𝒟.metric C a none).energySpread y μ =
      massWeightedVariance (f n) ((𝒟.metric (z n).time).frame a y) y μ := fun n y μ => energySpread_ofStabilizedConfiguration _ _ _ _ _ _ _ _
  have hUo : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  obtain ⟨hρU, hρK⟩ := tsupport_innerCutoff_subset_and_isCompact C a
  have he : ∀ t : ℝ, ((𝒟.metric t).frame a).IsSmoothOn (𝒜.chartTarget a) := fun t => (𝒟.metric t).frame_isSmoothOn a
  have hcd : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ ((z n).configuration.potential a) (𝒜.chartTarget a) :=
    hc.eventually_trivialTree_isAdmissible.mono fun n hn => hn.isSolution.isSmoothConfiguration.isConnection.smooth a
  have hper : ∀ᶠ n in (l : Filter ι), ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ y μ, 0 < μ → C.innerCutoff a y ≠ 0 →
      δ ≤ massWeightedVariance (f n) ((𝒟.metric (z n).time).frame a y) y μ → R₀⁻¹ ≤ μ := by
    filter_upwards [hcd] with n hA
    obtain ⟨hfc, hfk, hf0⟩ := cutoffEnergyDensity_continuous_compact_nonneg C a (he (z n).time) hA
    obtain ⟨Bd, hBd⟩ := hρK.exists_bound_of_continuousOn ((he (z n).time).contDiffOn.continuousOn.mono hρU)
    obtain ⟨R₀, hR₀, h⟩ := exists_inv_le_scale_of_le_massWeightedVariance hfc hfk hf0 ((𝒟.metric (z n).time).frame a) {y | C.innerCutoff a y ≠ 0}
      (fun y hy => (he (z n).time).isInvertible y (hρU (subset_tsupport _ hy))) (B := Bd)
      (fun y hy => hBd y (subset_tsupport _ hy)) hδ
    exact ⟨R₀, hR₀, fun y μ hμ hy hs => h y hy μ hμ hs⟩
  set Q : ℝ → ι → Prop := fun R n => ∀ (y : RealFourSpace) (μ : ℝ), 0 < μ → C.innerCutoff a y ≠ 0 →
    δ ≤ ((BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : B.EquivalentOffFinite) (z n) (χ n)).localModel 𝒟.metric C a none).energySpread y μ →
    R⁻¹ ≤ μ ∨ ∃ v, T.basePoint v ∈ (𝒜.chart a).source ∧ μ / lam v n ∈ Icc R⁻¹ R ∧ ∃ Y ∈ closedBall (0 : RealFourSpace) R,
      y = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y with hQ
  show ∃ R : ℝ, 1 < R ∧ ∀ᶠ n in (l : Filter ι), Q R n
  by_contra hne
  have hbad : ∀ j : ℕ, ∀ᶠ n in (l : Filter ι), ¬ Q ((j : ℝ) + 2) n := fun j =>
    Ultrafilter.eventually_not.2 fun h =>
      hne ⟨(j : ℝ) + 2, by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)], h⟩
  have hgood : ∀ᶠ n in (l : Filter ι), ∃ j : ℕ, Q ((j : ℝ) + 2) n := by
    filter_upwards [hper] with n ⟨R₀, hR₀, h⟩
    obtain ⟨j, hj⟩ := exists_nat_ge R₀
    refine ⟨j, fun y μ hμ hy hs => Or.inl ?_⟩
    have h1 := h y μ hμ hy (by rwa [hsp] at hs)
    calc ((j : ℝ) + 2)⁻¹ ≤ R₀⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ ≤ μ := h1
  obtain ⟨J, hJ, hJbad⟩ := exists_tendsto_atTop_eventually_not (fun j n => Q ((j : ℝ) + 2) n) hbad hgood
  set Rn : ι → ℝ := fun n => (J n : ℝ) + 2 with hRn_def
  have hRn : Tendsto Rn l atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hJ)
  set W : ι → RealFourSpace × ℝ → Prop := fun n q => 0 < q.2 ∧ C.innerCutoff a q.1 ≠ 0 ∧
    δ ≤ massWeightedVariance (f n) ((𝒟.metric (z n).time).frame a q.1) q.1 q.2 ∧ q.2 < (Rn n)⁻¹ ∧
    ¬ ∃ v, T.basePoint v ∈ (𝒜.chart a).source ∧ q.2 / lam v n ∈ Icc (Rn n)⁻¹ (Rn n) ∧
      ∃ Y ∈ closedBall (0 : RealFourSpace) (Rn n),
        q.1 = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y with hW_def
  have hex : ∀ᶠ n in (l : Filter ι), ∃ q, W n q := by
    filter_upwards [hJbad] with n hn
    simp only [hQ, not_forall, not_or, not_le] at hn
    obtain ⟨y, μ, hμ, hy, hs, hlt, hv⟩ := hn
    exact ⟨(y, μ), hμ, hy, by rwa [hsp] at hs, hlt, hv⟩
  obtain ⟨yμ, hμpos, hW⟩ : ∃ yμ : ι → RealFourSpace × ℝ, (∀ n, 0 < (yμ n).2) ∧ ∀ᶠ n in (l : Filter ι), W n (yμ n) := by
    refine ⟨fun n => if h : ∃ q, W n q then h.choose else (0, 1), fun n => ?_, ?_⟩
    · by_cases h : ∃ q, W n q
      · dsimp only; rw [dif_pos h]; exact h.choose_spec.1
      · dsimp only; rw [dif_neg h]; norm_num
    · filter_upwards [hex] with n hn
      rw [dif_pos hn]; exact hn.choose_spec
  set y : ι → RealFourSpace := fun n => (yμ n).1 with hy_def
  set μ : ι → ℝ := fun n => (yμ n).2 with hμ_def
  have hyK : ∀ᶠ n in (l : Filter ι), y n ∈ tsupport (C.innerCutoff a) :=
    hW.mono fun n hn => subset_tsupport _ hn.2.1
  obtain ⟨y₀, hy₀K, hy₀⟩ := hρK.ultrafilter_le_nhds (Ultrafilter.map y l)
    (Filter.le_principal_iff.2 (Ultrafilter.mem_map.2 hyK))
  have hyt : Tendsto y l (𝓝 y₀) := by rw [Ultrafilter.coe_map] at hy₀; exact hy₀
  have hy₀U : y₀ ∈ 𝒜.chartTarget a := hρU hy₀K
  have hμ0 : Tendsto μ l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_atTop_zero.comp hRn)
      (Eventually.of_forall fun n => (hμpos n).le) (hW.mono fun n hn => hn.2.2.2.1.le)
  have ht : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (hc.tendsto_changeCharts a).tendsto_base.tendsto_time
  set D : ℝ × RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace := fun q => (𝒟.metric q.1).frame a q.2 with hD_def
  have hDc : ContinuousAt D (T.configuration.time, y₀) :=
    ((𝒟.isSmoothFamily_metric a).continuousOn).continuousAt ((isOpen_univ.prod hUo).mem_nhds ⟨mem_univ _, hy₀U⟩)
  obtain ⟨ε, hε, κ, hκ, hnear⟩ := exists_uniform_bounds_of_continuousAt_isInvertible hDc ((he T.configuration.time).isInvertible y₀ hy₀U)
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hUo y₀ hy₀U
  have hfar : ∀ v, (𝒜.chart a).symm y₀ = (T.changeCharts (ch a)).basePoint v → Tendsto (fun n =>
      |Real.log (μ n / lam v n)| + ‖𝒜.transition a ((T.changeCharts (ch a)).chartIndex v) (y n) - zv a v n‖ / lam v n)
      l atTop := by
    intro v hv
    change (𝒜.chart a).symm y₀ = T.basePoint v at hv
    have hsrc : T.basePoint v ∈ (𝒜.chart a).source := hv ▸ (𝒜.chart a).map_target hy₀U
    have hchv : ch a v = a := (hc.chartChoice_spec a).2 v hsrc
    have hzv : Tendsto (zv a v) l (𝓝 y₀) := by
      have h1 := ((hc.tendsto_changeCharts a).scale_pos_and_tendsto v).2.2
      have e1 : 𝒜.chart ((T.changeCharts (ch a)).chartIndex v) ((T.changeCharts (ch a)).basePoint v) = y₀ := by
        show 𝒜.chart (ch a v) (T.basePoint v) = y₀
        rw [hchv, ← hv]; exact (𝒜.chart a).right_inv hy₀U
      rwa [e1] at h1
    have hlam : ∀ n, 0 < lam v n := ((hc.tendsto_changeCharts a).scale_pos_and_tendsto v).1
    by_contra hnt
    obtain ⟨K, hK⟩ := exists_eventually_lt_of_not_tendsto_atTop hnt
    have hsp1 : ‖((T.changeCharts (ch a)).spinFrame v).1‖ = 1 ∧ ‖((T.changeCharts (ch a)).spinFrame v).2‖ = 1 := by
      have hx : 𝒜.chart (T.chartIndex v) (T.basePoint v) ∈ 𝒜.overlap (T.chartIndex v) (ch a v) := by
        refine ⟨(𝒜.chart (T.chartIndex v)).map_source (hc.tree_isAdmissible.basePoint_mem_chart_source v).1, ?_⟩
        show (𝒜.chart (T.chartIndex v)).symm (𝒜.chart (T.chartIndex v) (T.basePoint v)) ∈ (𝒜.chart (ch a v)).source
        rw [(𝒜.chart (T.chartIndex v)).left_inv (hc.tree_isAdmissible.basePoint_mem_chart_source v).1, hchv]; exact hsrc
      have hu := norm_components_eq_one_of_mem_unitary _ (T.bundle.1.liftedTransition_mem_unitary _ _ _ hx)
      have hT := hc.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v
      show ‖(T.spinFrame v).1 * (T.bundle.1.liftedTransition (T.chartIndex v) (ch a v) (𝒜.chart (T.chartIndex v) (T.basePoint v))).1‖ = 1 ∧
        ‖(T.spinFrame v).2 * (T.bundle.1.liftedTransition (T.chartIndex v) (ch a v) (𝒜.chart (T.chartIndex v) (T.basePoint v))).2.1‖ = 1
      rw [norm_mul, norm_mul, hT.1, hT.2.1, hu.1, hu.2, mul_one]; exact ⟨rfl, rfl⟩
    have hev : ∀ᶠ n in (l : Filter ι), W n (yμ n) ∧
        |Real.log (μ n / lam v n)| + ‖𝒜.transition a ((T.changeCharts (ch a)).chartIndex v) (y n) - zv a v n‖ / lam v n < K ∧
        y n ∈ 𝒜.chartTarget a ∧ dist ((z n).time, zv a v n) (T.configuration.time, y₀) < ε ∧ zv a v n ∈ 𝒜.chartTarget a ∧
        max (Real.exp K) (K / κ) ≤ Rn n := by
      filter_upwards [hW, hK, hyt.eventually (hUo.mem_nhds hy₀U),
        (ht.prodMk_nhds hzv).eventually (Metric.ball_mem_nhds _ hε),
        hzv.eventually (hUo.mem_nhds hy₀U), hRn.eventually (eventually_ge_atTop _)]
        with n h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨n, hWn, hqn, hyU, hdist, hzU, hRbig⟩ := hev.exists
    have hψ : 𝒜.transition a ((T.changeCharts (ch a)).chartIndex v) (y n) = y n := by
      show 𝒜.transition a (ch a v) (y n) = y n
      rw [hchv]; exact (𝒜.chart a).right_inv hyU
    rw [hψ] at hqn
    have hl := hlam n
    have hx : 0 < μ n / lam v n := div_pos (hμpos n) hl
    have hq2 : 0 ≤ ‖y n - zv a v n‖ / lam v n := by positivity
    have hlog : |Real.log (μ n / lam v n)| < K := by linarith
    have hdz : ‖y n - zv a v n‖ / lam v n < K := by linarith [abs_nonneg (Real.log (μ n / lam v n))]
    have hR1 : Real.exp K ≤ Rn n := (le_max_left _ _).trans hRbig
    have hR2 : K / κ ≤ Rn n := (le_max_right _ _).trans hRbig
    have hRpos : 0 < Rn n := lt_of_lt_of_le (Real.exp_pos K) hR1
    apply hWn.2.2.2.2
    refine ⟨v, hsrc, ⟨?_, ?_⟩, ?_⟩
    · have h1 : -K < Real.log (μ n / lam v n) := (abs_lt.1 hlog).1
      rw [Real.lt_log_iff_exp_lt hx] at h1
      calc (Rn n)⁻¹ ≤ (Real.exp K)⁻¹ := inv_anti₀ (Real.exp_pos K) hR1
        _ = Real.exp (-K) := (Real.exp_neg K).symm
        _ ≤ _ := h1.le
    · have h1 : Real.log (μ n / lam v n) < K := (abs_lt.1 hlog).2
      rw [Real.log_lt_iff_lt_exp hx] at h1
      linarith
    · set Lz := (𝒟.metric (z n).time).frame a (zv a v n) with hLz
      have hLi : Lz.IsInvertible := (he _).isInvertible _ hzU
      set Y' := Lz.inverse ((lam v n)⁻¹ • (y n - zv a v n)) with hY'
      refine ⟨leftRightMulCLM ((T.changeCharts (ch a)).spinFrame v).1 ((T.changeCharts (ch a)).spinFrame v).2 Y', ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ hsp1.1 hsp1.2).1]
        have hb := (hnear _ hdist).2.2.2 Y'
        have e2 : D ((z n).time, zv a v n) Y' = (lam v n)⁻¹ • (y n - zv a v n) := apply_inverse_of_isInvertible hLi _
        rw [e2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), inv_mul_eq_div] at hb
        have : ‖Y'‖ ≤ K / κ := by
          rw [le_div_iff₀ hκ]; linarith
        linarith
      · unfold rescalingMap
        rw [leftRightMulCLM_star_apply_leftRightMulCLM hsp1.1 hsp1.2, apply_inverse_of_isInvertible hLi, smul_smul, mul_inv_cancel₀ hl.ne', one_smul,
          add_sub_cancel]
  obtain ⟨c, w₀, hlim⟩ := (hc.tendsto_changeCharts a).exists_single_atom_of_far l le_rfl a y μ y₀ hy₀U hyt hμpos hμ0 hfar
  have hlim' : ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ → Tendsto (fun n => ∫ w, φ w *
      (μ n ^ 4 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (y n + μ n • (𝒟.metric (z n).time).frame a (y n) w))) l
      (𝓝 (c * φ w₀)) := fun φ h1 h2 => by simpa only [rescalingMap_one_one] using hlim φ h1 h2
  set d := |(D (T.configuration.time, y₀)).det| with hd_def
  set η := min ε ε' with hη_def
  have hη : 0 < η := lt_min hε hε'
  set N0 := ‖D (T.configuration.time, y₀)‖ + 1 with hN0_def
  have hN0 : 0 ≤ N0 := by positivity
  have hμs : Tendsto (fun n => 2 * μ n * N0) l (𝓝 0) := by
    have := (hμ0.const_mul 2).mul_const N0; simpa using this
  have hgood' : ∀ᶠ n in (l : Filter ι), Integrable (f n) ∧ 0 ≤ f n ∧
      ((𝒟.metric (z n).time).frame a (y n)).IsInvertible ∧ 0 < μ n ∧
      (∀ w, ‖w‖ ≤ 2 → f n (y n + μ n • (𝒟.metric (z n).time).frame a (y n) w) * |((𝒟.metric (z n).time).frame a (y n)).det| ≤
        3 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (y n + μ n • (𝒟.metric (z n).time).frame a (y n) w)) ∧
      ∀ h : RealFourSpace → ℝ, Continuous h → Integrable fun w => bumpMul h w * (μ n ^ 4 *
        antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (y n + μ n • (𝒟.metric (z n).time).frame a (y n) w)) := by
    filter_upwards [hcd, ht.eventually (Metric.ball_mem_nhds _ hη),
      hyt.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hμs.eventually (Iio_mem_nhds (half_pos hη))]
      with n hA htn hyn hμn
    set e := (𝒟.metric (z n).time).frame a with he_def
    set L := e (y n) with hL_def
    obtain ⟨hfc, hfk, hf0⟩ := cutoffEnergyDensity_continuous_compact_nonneg C a (he (z n).time) hA
    have hdist0 : dist ((z n).time, y n) (T.configuration.time, y₀) < ε := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le htn (min_le_left _ _)) (by linarith [min_le_left ε ε'])
    obtain ⟨-, hd2, hN, -⟩ := hnear _ hdist0
    have hd2' : |L.det| ≤ 3 * d / 2 := hd2
    have hN' : ‖L‖ ≤ N0 := hN
    have hu : ∀ w : RealFourSpace, ‖w‖ ≤ 2 → dist (y n + μ n • L w) y₀ < η := by
      intro w hw
      rw [dist_eq_norm]
      have e3 : y n + μ n • L w - y₀ = (y n - y₀) + μ n • L w := by abel
      rw [e3]
      have e4 : ‖μ n • L w‖ ≤ μ n * (N0 * 2) := by
        rw [norm_smul, Real.norm_of_nonneg (hμpos n).le]
        exact mul_le_mul_of_nonneg_left
          ((L.le_opNorm w).trans (mul_le_mul hN' hw (norm_nonneg _) hN0)) (hμpos n).le
      have e5 := norm_add_le (y n - y₀) (μ n • L w)
      rw [← dist_eq_norm (y n) y₀] at e5
      linarith
    have huU : ∀ w : RealFourSpace, ‖w‖ ≤ 2 → y n + μ n • L w ∈ 𝒜.chartTarget a := fun w hw =>
      hball (lt_of_lt_of_le (hu w hw) (min_le_right _ _))
    have hyU : y n ∈ 𝒜.chartTarget a := by simpa using huU 0 (by simp)
    refine ⟨hfc.integrable_of_hasCompactSupport hfk, hf0, (he _).isInvertible _ hyU, hμpos n,
      fun w hw => ?_, fun h hh => ?_⟩
    · have hdu : dist ((z n).time, y n + μ n • L w) (T.configuration.time, y₀) < ε := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le htn (min_le_left _ _)) (lt_of_lt_of_le (hu w hw) (min_le_left _ _))
      have hdu' : d / 2 ≤ |(e (y n + μ n • L w)).det| := (hnear _ hdu).1
      have hdpos : 0 < d := abs_pos.2 (det_ne_zero_of_isInvertible ((he T.configuration.time).isInvertible y₀ hy₀U))
      set u := y n + μ n • L w with hu_def
      have hE : 0 ≤ antiSelfDualEnergyDensity e ((z n).configuration.potential a) u := by unfold antiSelfDualEnergyDensity; positivity
      show C.outerCutoff a u * antiSelfDualEnergyDensity e ((z n).configuration.potential a) u * |(e u).det|⁻¹ * |L.det| ≤ 3 * antiSelfDualEnergyDensity e ((z n).configuration.potential a) u
      have hq : |(e u).det|⁻¹ * |L.det| ≤ 3 := by
        rw [inv_mul_le_iff₀ (by linarith)]; linarith
      calc C.outerCutoff a u * antiSelfDualEnergyDensity e ((z n).configuration.potential a) u * |(e u).det|⁻¹ * |L.det|
          = C.outerCutoff a u * antiSelfDualEnergyDensity e ((z n).configuration.potential a) u * (|(e u).det|⁻¹ * |L.det|) := by ring
        _ ≤ 1 * antiSelfDualEnergyDensity e ((z n).configuration.potential a) u * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (C.cutoffs_nonneg_le_one a u).2.2.2 hE) hq (by positivity)
              (mul_nonneg zero_le_one hE)
        _ = 3 * antiSelfDualEnergyDensity e ((z n).configuration.potential a) u := by ring
    · set O := {w : RealFourSpace | y n + μ n • L w ∈ 𝒜.chartTarget a}
      have hcu : Continuous fun w : RealFourSpace => y n + μ n • L w := by fun_prop
      have hO : IsOpen O := hUo.preimage hcu
      have hs : tsupport (bumpMul h) ⊆ O := fun w hw => huU w (by simpa using tsupport_bumpMul_subset_closedBall h hw)
      have hg : ContinuousOn (fun w => μ n ^ 4 * antiSelfDualEnergyDensity e ((z n).configuration.potential a) (y n + μ n • L w)) O :=
        continuousOn_const.mul ((continuousOn_antiSelfDualEnergyDensity (he _) hA).comp hcu.continuousOn fun w hw => hw)
      exact (continuous_mul_of_tsupport_subset hO (continuous_bumpMul hh) hs hg).integrable_of_hasCompactSupport
        ((hasCompactSupport_bumpMul h).mul_right)
  have hsmall := eventually_massWeightedVariance_lt f (fun n => antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a))
    (fun n => (𝒟.metric (z n).time).frame a (y n)) y μ c w₀ hgood' hlim' hδ
  obtain ⟨n, h1, h2⟩ := (hsmall.and hW).exists
  exact absurd h2.2.2.1 (not_le.2 h1)

instance instFactSpreadEnergyTight [Fact LeftRightMulIsDoubleCover] : Fact SpreadEnergyTight := ⟨spreadEnergyTight⟩

end MonopoleEquations
