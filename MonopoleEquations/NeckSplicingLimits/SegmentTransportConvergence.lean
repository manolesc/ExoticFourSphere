import MonopoleEquations.NeckSplicingLimits.SegmentParallelTransport
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransportEstimates
variable {r s : ℕ} {ι : Type}

theorem isCompact_segment (a b : RealFourSpace) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

theorem add_smul_sub_mem_segment {x y : RealFourSpace} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ segment ℝ x y := by
  rw [segment_eq_image']; exact ⟨t, ht, rfl⟩

theorem exists_cthickening_segment_subset {W0 : Set RealFourSpace} (hW : IsOpen W0) {a₀ b₀ : RealFourSpace} (h : segment ℝ a₀ b₀ ⊆ W0) :
    ∃ ε > 0, cthickening ε (segment ℝ a₀ b₀) ⊆ W0 := by
  obtain ⟨ε, hε, H⟩ := (isCompact_segment a₀ b₀).exists_cthickening_subset_open hW h
  exact ⟨ε, hε, H⟩

theorem eventually_segment_subset_thickening {l : Filter ι} {a b : ι → RealFourSpace} {a₀ b₀ : RealFourSpace} (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, segment ℝ (a n) (b n) ⊆ thickening ε (segment ℝ a₀ b₀) := by
  have hT : IsOpen (thickening ε (segment ℝ a₀ b₀)) := isOpen_thickening
  have hc : Convex ℝ (thickening ε (segment ℝ a₀ b₀)) := (convex_segment a₀ b₀).thickening ε
  have h1 := ha (hT.mem_nhds (self_subset_thickening hε _ (left_mem_segment ℝ a₀ b₀)))
  have h2 := hb (hT.mem_nhds (self_subset_thickening hε _ (right_mem_segment ℝ a₀ b₀)))
  filter_upwards [h1, h2] with n h1 h2
  exact hc.segment_subset h1 h2

theorem exists_isOpen_superset_eventually_isSmoothUnitaryOn {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {W0 K : Set RealFourSpace} (h : EventuallyUnitaryLocally l g W0)
    (hK : IsCompact K) (hKW : K ⊆ W0) : ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ n in l, IsSmoothUnitaryOn (g n) O := by
  choose ρ hρ H using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (ρ x (hKW hx)))
    (fun x hx => ball_mem_nhds x (hρ x (hKW hx)))
  refine ⟨⋃ x ∈ t, ball (x : RealFourSpace) (ρ x (hKW x.2)), isOpen_biUnion fun _ _ => isOpen_ball, ht, ?_⟩
  have hev : ∀ᶠ n in l, ∀ x ∈ t, IsSmoothUnitaryOn (g n) (ball (x : RealFourSpace) (ρ x (hKW x.2))) :=
    (Filter.eventually_all_finset t).2 fun x _ => H x (hKW x.2)
  filter_upwards [hev] with n hn
  refine ⟨contDiffOn_of_locally_contDiffOn fun y hy => ?_, fun y hy => ?_⟩
  · simp only [mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨_, isOpen_ball, hyx, (hn x hx).contDiffOn.mono inter_subset_right⟩
  · simp only [mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact (hn x hx).mem_unitary y hyx

theorem tendsto_segmentParallelTransport [Fact SegmentTransportProperties] [Fact TendstoSmoothLocallyProperties] {l : Filter ι} {W0 : Set RealFourSpace} {B : ι → GaugePotential r s}
    {A' : GaugePotential r s} (hS : TendstoSmoothLocally l W0 B A') {a b : ι → RealFourSpace} {a₀ b₀ : RealFourSpace} (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hseg : segment ℝ a₀ b₀ ⊆ W0) :
    Tendsto (fun n => segmentParallelTransport (B n) (a n) (b n)) l (𝓝 (segmentParallelTransport A' a₀ b₀)) := by
  obtain ⟨ε, hε, hK⟩ := exists_cthickening_segment_subset hS.isOpen hseg
  set S := segment ℝ a₀ b₀
  set K := cthickening ε S
  set T := thickening ε S
  have hKc : IsCompact K := (isCompact_segment a₀ b₀).cthickening
  have hTK : T ⊆ K := thickening_subset_cthickening ε S
  have hTo : IsOpen T := isOpen_thickening
  have hTc : Convex ℝ T := (convex_segment a₀ b₀).thickening ε
  have hA' : ContDiffOn ℝ ∞ A' T := hS.contDiffOn.mono (hTK.trans hK)
  have hC := (Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) W0 B A'
  obtain ⟨hU, hev⟩ := (hC.1 l hS).2.2.2.1 K hK hKc
  have hP := (Fact.out : SegmentTransportProperties) r s T A' hTo hTc hA'
  have hcont : Tendsto (fun n => segmentParallelTransport A' (a n) (b n)) l (𝓝 (segmentParallelTransport A' a₀ b₀)) := by
    have hmem : (a₀, b₀) ∈ T ×ˢ T := ⟨self_subset_thickening hε _ (left_mem_segment ℝ a₀ b₀),
      self_subset_thickening hε _ (right_mem_segment ℝ a₀ b₀)⟩
    have h1 : ContinuousAt (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport A' w.1 w.2) (a₀, b₀) :=
      hP.2.1.continuousOn.continuousAt ((hTo.prod hTo).mem_nhds hmem)
    have h2 := h1.tendsto.comp (ha.prodMk_nhds hb)
    simpa only [Function.comp_def] using h2
  rw [Metric.tendsto_nhds] at hcont ⊢
  intro e he
  set D := ‖b₀ - a₀‖ + 1
  have hD : 0 < D := by positivity
  have hbd : ∀ᶠ n in l, ‖b n - a n‖ ≤ D := by
    have : Tendsto (fun n => ‖b n - a n‖) l (𝓝 ‖b₀ - a₀‖) := (hb.sub ha).norm
    filter_upwards [this.eventually (ge_mem_nhds (show ‖b₀ - a₀‖ < D by simp [D]))] with n hn
    exact hn
  have hunif := (Metric.tendstoUniformlyOn_iff.1 hU) (e / (8 * D)) (by positivity)
  filter_upwards [hcont (e / 2) (by linarith), hbd, hunif, hev, eventually_segment_subset_thickening ha hb hε] with n h1 h2 h3 h4 h5
  obtain ⟨O, hO, hKO, hsm⟩ := h4
  have hsK : segment ℝ (a n) (b n) ⊆ K := h5.trans hTK
  have hBc : ContinuousOn (B n) (segment ℝ (a n) (b n)) := hsm.continuousOn.mono (hsK.trans hKO)
  have hAc : ContinuousOn A' (segment ℝ (a n) (b n)) := hA'.continuousOn.mono h5
  have hcmp := norm_segmentParallelTransport_sub_le (B n) A' (a n) (b n) hBc hAc
  have hint : (∫ σ in (0 : ℝ)..1, ‖b n - a n‖ * ‖B n (a n + σ • (b n - a n)) - A' (a n + σ • (b n - a n))‖)
      ≤ D * (e / (8 * D)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := D * (e / (8 * D)))
      (f := fun σ => ‖b n - a n‖ * ‖B n (a n + σ • (b n - a n)) - A' (a n + σ • (b n - a n))‖)
      (fun σ hσ => by
        rw [uIoc_of_le zero_le_one] at hσ
        have hp : a n + σ • (b n - a n) ∈ K := hsK (add_smul_sub_mem_segment ⟨hσ.1.le, hσ.2⟩)
        have := h3 _ hp
        rw [dist_eq_norm, norm_sub_rev] at this
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr)
    simp only [sub_zero, abs_one, mul_one] at this
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)
  have : D * (e / (8 * D)) = e / 8 := by field_simp
  rw [dist_eq_norm] at h1 ⊢
  calc ‖segmentParallelTransport (B n) (a n) (b n) - segmentParallelTransport A' a₀ b₀‖
      ≤ ‖segmentParallelTransport (B n) (a n) (b n) - segmentParallelTransport A' (a n) (b n)‖ + ‖segmentParallelTransport A' (a n) (b n) - segmentParallelTransport A' a₀ b₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < e := by linarith

end NeckTransportEstimates
end MonopoleEquations
