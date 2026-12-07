import MonopoleEquations.BubbleTreeModels.SegmentTransportGaugeContinuity
import MonopoleEquations.BubbleTreeModels.SegmentAvoidanceGenericity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SegmentTransportContinuity
variable {r s : ℕ}

theorem norm_sum_smul_le_four_mul (v : RealFourSpace) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : ‖∑ m, v m • w m‖ ≤ 4 * (‖v‖ * ‖w‖) := by
  calc ‖∑ m, v m • w m‖ ≤ ∑ m, ‖v m • w m‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin 4, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun m _ => by
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v m) (PiLp.norm_apply_le w m) (norm_nonneg _)
          (norm_nonneg _)
    _ = 4 * (‖v‖ * ‖w‖) := by simp

theorem sum_smul_sub_sum_smul_eq (v v₀ : RealFourSpace) (a b c : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    ∑ m, v m • a m - ∑ m, v₀ m • c m =
      ∑ m, v m • (a - b) m + ∑ m, v m • (b - c) m + ∑ m, (v - v₀) m • c m := by
  simp only [PiLp.sub_apply, smul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

theorem dist_add_smul_sub_lt (x y x₀ y₀ : RealFourSpace) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {η : ℝ} (hx : dist x x₀ < η)
    (hy : dist y y₀ < η) : dist (x + σ • (y - x)) (x₀ + σ • (y₀ - x₀)) < η := by
  rw [dist_eq_norm]
  have : x + σ • (y - x) - (x₀ + σ • (y₀ - x₀)) = (1 - σ) • (x - x₀) + σ • (y - y₀) := by
    simp only [sub_smul, smul_sub, one_smul]; abel
  rw [this]
  rw [dist_eq_norm] at hx hy
  calc ‖(1 - σ) • (x - x₀) + σ • (y - y₀)‖ ≤ ‖(1 - σ) • (x - x₀)‖ + ‖σ • (y - y₀)‖ := norm_add_le _ _
    _ = (1 - σ) * ‖x - x₀‖ + σ * ‖y - y₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hσ.2]),
          Real.norm_of_nonneg hσ.1]
    _ < η := by
        rcases eq_or_lt_of_le hσ.1 with h | h
        · subst h; simpa using hx
        · nlinarith [hσ.2]

theorem coordinatePotential_eq_coordinateComponents (e : Frame) (G : GaugePotential r s) (u : RealFourSpace) : coordinatePotential e G u = coordinateComponents (e u, G u) := rfl

theorem tendsto_mul_segmentParallelTransport_mul_star [Fact SegmentTransportProperties] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties] (ι : Type) (l : Filter ι)
    (O : Set RealFourSpace) (e : ι → Frame) (e' : Frame) (A : ι → GaugePotential r s) (A' : GaugePotential r s)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (x y : ι → RealFourSpace) (x₀ y₀ : RealFourSpace) (he' : e'.IsSmoothOn O) (hse : TendstoSmoothLocally l O e e')
    (hsA : TendstoSmoothLocally l O (fun n => gaugeTransform (e n) (g n) (A n)) A') (hu : EventuallyUnitaryLocally l g O)
    (hseg : segment ℝ x₀ y₀ ⊆ O) (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => g n (y n) * segmentParallelTransport (coordinatePotential (e n) (A n)) (x n) (y n) * star (g n (x n))) l
      (𝓝 (segmentParallelTransport (coordinatePotential e' A') x₀ y₀)) := by
  have hO : IsOpen O := hse.isOpen
  have hK₀ : IsCompact (segment ℝ x₀ y₀) := isCompact_segment x₀ y₀
  obtain ⟨W, hWo, hK₀W, hWO, hgW⟩ := exists_isOpen_superset_eventually_isSmoothUnitaryOn hO hK₀ hseg hu
  obtain ⟨δ, hδ, hδW⟩ := hK₀.exists_cthickening_subset_open hWo hK₀W
  obtain ⟨K, hKdef⟩ : ∃ K, K = cthickening δ (segment ℝ x₀ y₀) := ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸ hK₀.cthickening
  have hKW : K ⊆ W := hKdef ▸ hδW
  have hKO : K ⊆ O := hKW.trans hWO
  have hK₀K : segment ℝ x₀ y₀ ⊆ K := hKdef ▸ self_subset_cthickening _
  have hsegK : ∀ᶠ n in l, segment ℝ (x n) (y n) ⊆ K := by
    filter_upwards [Metric.tendsto_nhds.1 hx δ hδ, Metric.tendsto_nhds.1 hy δ hδ] with n h1 h2 w hw
    obtain ⟨w0, hw0, hd⟩ := exists_mem_segment_dist_le_max (a := x₀) (b := y₀) hw
    rw [hKdef]
    exact mem_cthickening_of_dist_le w w0 δ _ hw0 (hd.trans (max_le h1.le h2.le))
  obtain ⟨hEu, hEs⟩ := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) O e e').1 l hse).2.2.2.1 K hKO hK
  obtain ⟨hGu, hGs⟩ := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) O
    (fun n => gaugeTransform (e n) (g n) (A n)) A').1 l hsA).2.2.2.1 K hKO hK
  let F : ι → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) := fun n u => (e n u, gaugeTransform (e n) (g n) (A n) u)
  let F₀ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) := fun u => (e' u, A' u)
  have hF0 : ContinuousOn F₀ K :=
    (he'.contDiffOn.continuousOn.mono hKO).prodMk (hsA.contDiffOn.continuousOn.mono hKO)
  have hmaps : MapsTo F₀ K (invertibleFramePairs r s) := fun u hu => he'.isInvertible u (hKO hu)
  have hFconv : TendstoUniformlyOn F F₀ l K := by
    rw [Metric.tendstoUniformlyOn_iff] at hEu hGu ⊢
    intro ε hε
    filter_upwards [hEu ε hε, hGu ε hε] with n h1 h2 u hu
    rw [Prod.dist_eq]
    exact max_lt (h1 u hu) (h2 u hu)
  obtain ⟨hinv, hCconv⟩ := eventually_mapsTo_and_tendstoUniformlyOn_comp coordinateComponents (invertibleFramePairs r s) isOpen_invertibleFramePairs continuousOn_coordinateComponents hK F F₀ hF0 hmaps hFconv
  have hCinf : ContinuousOn (coordinatePotential e' A') K := (continuousOn_coordinateComponents.comp hF0 hmaps).congr fun u _ => coordinatePotential_eq_coordinateComponents _ _ u
  have hcont : ∀ᶠ n in l, ContinuousOn (coordinatePotential (e n) (gaugeTransform (e n) (g n) (A n))) K := by
    filter_upwards [hEs, hGs, hinv] with n h1 h2 hinvn
    obtain ⟨W₁, -, hKV1, hV₁⟩ := h1
    obtain ⟨W₂, -, hKV2, hV₂⟩ := h2
    exact (continuousOn_coordinateComponents.comp ((hV₁.continuousOn.mono hKV1).prodMk (hV₂.continuousOn.mono hKV2)) hinvn).congr
      fun u _ => coordinatePotential_eq_coordinateComponents _ _ u
  have hident : ∀ᶠ n in l, g n (y n) * segmentParallelTransport (coordinatePotential (e n) (A n)) (x n) (y n) * star (g n (x n)) =
      segmentParallelTransport (coordinatePotential (e n) (gaugeTransform (e n) (g n) (A n))) (x n) (y n) := by
    filter_upwards [hgW, hinv, hsegK, hcont] with n hgn hinvn hsegn hcn
    have heqn : ∀ u ∈ K, coordinatePotential (e n) (gaugeTransform (e n) (g n) (A n)) u =
        gaugeTransform Frame.flat (g n) (coordinatePotential (e n) (A n)) u := fun u hu => coordinatePotential_gaugeTransform _ _ _ u (hinvn hu)
    have hB : ContinuousOn (coordinatePotential (e n) (A n)) K := continuousOn_of_gaugeTransform_continuousOn hWo hKW hgn hcn heqn
    have H := ((((Fact.out : SegmentTransportProperties) r s ∅ (coordinatePotential (e n) (A n)) isOpen_empty convex_empty
      contDiffOn_empty).2.2.2 (coordinatePotential (e n) (A n)) (x n) (y n) (hB.mono hsegn) (hB.mono hsegn)).2
      W (g n) hWo (hsegn.trans hKW) hgn)
    rw [← H]
    apply segmentParallelTransport_congr
    intro σ hσ
    have hmem : x n + σ • (y n - x n) ∈ K := hsegn (by rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩)
    simp only [segmentTransportCoeff]
    rw [heqn _ hmem]
  have hv : Tendsto (fun n => y n - x n) l (𝓝 (y₀ - x₀)) := hy.sub hx
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hCinf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (hK₀K (left_mem_segment ℝ x₀ y₀)))
  have huc := hK.uniformContinuousOn_of_continuous hCinf
  have hbd : ∀ c > 0, ∀ᶠ n in l, ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖segmentTransportCoeff (coordinatePotential (e n) (gaugeTransform (e n) (g n) (A n))) (x n) (y n) σ - segmentTransportCoeff (coordinatePotential e' A') x₀ y₀ σ‖ ≤ c := by
    intro c hc
    have hR : 0 < ‖y₀ - x₀‖ + 1 := by positivity
    obtain ⟨η, hη, hηC⟩ := Metric.uniformContinuousOn_iff.1 huc (c / (12 * (‖y₀ - x₀‖ + 1)))
      (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hCconv (c / (12 * (‖y₀ - x₀‖ + 1))) (by positivity),
      Metric.tendsto_nhds.1 hx η hη, Metric.tendsto_nhds.1 hy η hη,
      Metric.tendsto_nhds.1 hv (min 1 (c / (12 * (M + 1)))) (by positivity), hsegK]
      with n h1 h2 h3 h4 hsegn σ hσ
    have hmem : x n + σ • (y n - x n) ∈ K :=
      hsegn (by rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩)
    have hmem0 : x₀ + σ • (y₀ - x₀) ∈ K := hK₀K (by rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩)
    have hvn : ‖y n - x n - (y₀ - x₀)‖ < min 1 (c / (12 * (M + 1))) := by
      rw [← dist_eq_norm]; exact h4
    have hvR : ‖y n - x n‖ ≤ ‖y₀ - x₀‖ + 1 := by
      have := norm_sub_norm_le (y n - x n) (y₀ - x₀)
      have := min_le_left 1 (c / (12 * (M + 1)))
      linarith
    simp only [segmentTransportCoeff]
    set R := ‖y₀ - x₀‖ + 1 with hRdef
    set pn := x n + σ • (y n - x n) with hpn
    set p0 := x₀ + σ • (y₀ - x₀) with hp0
    set Cn := coordinatePotential (e n) (gaugeTransform (e n) (g n) (A n)) with hCn
    set Ci := coordinatePotential e' A' with hCi
    have e1 : ‖Cn pn - Ci pn‖ ≤ c / (12 * R) := by
      have := h1 _ hmem; rw [dist_comm, dist_eq_norm] at this; exact this.le
    have e2 : ‖Ci pn - Ci p0‖ ≤ c / (12 * R) := by
      have := hηC _ hmem _ hmem0 (dist_add_smul_sub_lt _ _ _ _ hσ h2 h3); rw [dist_eq_norm] at this; exact this.le
    have e3 := hM _ hmem0
    rw [sum_smul_sub_sum_smul_eq _ _ _ (Ci pn)]
    have t1 := norm_sum_smul_le_four_mul (y n - x n) (Cn pn - Ci pn)
    have t2 := norm_sum_smul_le_four_mul (y n - x n) (Ci pn - Ci p0)
    have t3 := norm_sum_smul_le_four_mul (y n - x n - (y₀ - x₀)) (Ci p0)
    have b1 : 4 * (‖y n - x n‖ * ‖Cn pn - Ci pn‖) ≤ c / 3 := by
      calc _ ≤ 4 * (R * (c / (12 * R))) := by gcongr
        _ = c / 3 := by field_simp; ring
    have b2 : 4 * (‖y n - x n‖ * ‖Ci pn - Ci p0‖) ≤ c / 3 := by
      calc _ ≤ 4 * (R * (c / (12 * R))) := by gcongr
        _ = c / 3 := by field_simp; ring
    have hq : c / (12 * (M + 1)) * M ≤ c / 12 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have b3 : 4 * (‖y n - x n - (y₀ - x₀)‖ * ‖Ci p0‖) ≤ c / 3 := by
      have h5 : ‖y n - x n - (y₀ - x₀)‖ ≤ c / (12 * (M + 1)) := hvn.le.trans (min_le_right _ _)
      calc _ ≤ 4 * (c / (12 * (M + 1)) * M) := by gcongr
        _ ≤ c / 3 := by linarith
    calc _ ≤ _ := norm_add₃_le
      _ ≤ c := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hident, hbd (ε / 4) (by positivity), hsegK, hcont] with n h1 h2 h3 h4
  rw [dist_eq_norm, h1]
  have := (norm_sub_segmentParallelTransport_le_and_mem_unitary _ (coordinatePotential e' A') (x n) (y n) x₀ y₀ (ε / 4) (h4.mono h3) (hCinf.mono hK₀K) h2).1
  linarith

end SegmentTransportContinuity
end MonopoleEquations
