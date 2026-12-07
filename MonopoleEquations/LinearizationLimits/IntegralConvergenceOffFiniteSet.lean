import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open MeasureTheory Metric Filter Set Topology
noncomputable section
namespace MonopoleEquations
namespace VolumeIntegralConvergence

theorem exists_volume_iUnion_ball_le (F : Finset RealFourSpace) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, volume.real (⋃ p ∈ F, ball p δ) ≤ η := by
  set c := volume.real (ball (0 : RealFourSpace) 1)
  have hc : 0 ≤ c := measureReal_nonneg
  have hb : ∀ (p : RealFourSpace) (δ : ℝ), 0 ≤ δ → volume.real (ball p δ) = δ ^ 4 * c := by
    intro p δ hδ
    simp only [Measure.real, Measure.addHaar_ball _ p hδ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ 4), c]
  set δ := min 1 (η / (F.card * c + 1))
  have hpos : 0 < F.card * c + 1 := by positivity
  have hδ : 0 < δ := lt_min one_pos (div_pos hη hpos)
  refine ⟨δ, hδ, ?_⟩
  refine (measureReal_biUnion_finset_le F _).trans ?_
  rw [Finset.sum_congr rfl fun p _ => hb p δ hδ.le, Finset.sum_const, nsmul_eq_mul]
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ η / (F.card * c + 1) := min_le_right _ _
  have h4 : δ ^ 4 ≤ δ := by
    calc δ ^ 4 = δ * δ ^ 3 := by ring
      _ ≤ δ * 1 := by gcongr; exact pow_le_one₀ hδ.le h1
      _ = δ := mul_one δ
  have h3 : δ * (F.card * c + 1) ≤ η := (le_div_iff₀ hpos).mp h2
  have hF : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hF hc)]

theorem tendsto_setIntegral_of_bounded_of_uniform_off_finset {ι : Type} {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) (F : Finset RealFourSpace)
    {g : ι → RealFourSpace → ℝ} {g' : RealFourSpace → ℝ} {D : ℝ}
    (hg : ∀ᶠ n in l, ContinuousOn (g n) K ∧ ∀ x ∈ K, |g n x| ≤ D)
    (hg' : ContinuousOn g' K) (hD : ∀ x ∈ K, |g' x| ≤ D)
    (hu : ∀ L ⊆ K, IsCompact L → (∀ p ∈ F, p ∉ L) → ∀ ε > 0,
      ∀ᶠ n in l, ∀ x ∈ L, |g n x - g' x| ≤ ε) :
    Tendsto (fun n => ∫ x in K, g n x) l (𝓝 (∫ x in K, g' x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set V := volume.real K
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨δ, hδ, hB⟩ := exists_volume_iUnion_ball_le F (η := ε / (8 * (|D| + 1))) (by positivity)
  set B := ⋃ p ∈ F, ball p δ
  have hBo : IsOpen B := isOpen_biUnion fun p _ => isOpen_ball
  have hL : IsCompact (K \ B) := hK.diff hBo
  have hLF : ∀ p ∈ F, p ∉ K \ B := fun p hp h => h.2 (mem_biUnion hp (mem_ball_self hδ))
  set ε' := ε / (4 * (V + 1))
  have hε' : 0 < ε' := by positivity
  filter_upwards [hg, hu (K \ B) sdiff_subset hL hLF ε' hε'] with n hgn hun
  obtain ⟨hgc, hgD⟩ := hgn
  have hKf : volume K < ⊤ := hK.measure_lt_top
  have hint : IntegrableOn (fun x => g n x - g' x) K :=
    (hgc.integrableOn_compact hK).sub (hg'.integrableOn_compact hK)
  rw [Real.dist_eq, ← integral_sub (hgc.integrableOn_compact hK) (hg'.integrableOn_compact hK),
    ← integral_inter_add_sdiff hBo.measurableSet hint]
  have e1 : ‖∫ x in K ∩ B, (g n x - g' x)‖ ≤ (2 * |D|) * volume.real (K ∩ B) := by
    refine norm_setIntegral_le_of_norm_le_const ((measure_mono inter_subset_left).trans_lt hKf) ?_
    intro x hx
    rw [Real.norm_eq_abs]
    have := abs_sub (g n x) (g' x)
    have h1 := hgD x hx.1
    have h2 := hD x hx.1
    have := le_abs_self D
    linarith
  have e2 : ‖∫ x in K \ B, (g n x - g' x)‖ ≤ ε' * volume.real (K \ B) := by
    refine norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hKf) ?_
    intro x hx
    rw [Real.norm_eq_abs]; exact hun x hx
  have hBf : volume B ≠ ⊤ := ((measure_biUnion_finset_le F _).trans_lt
    (ENNReal.sum_lt_top.2 fun p _ => measure_ball_lt_top)).ne
  have m1 : volume.real (K ∩ B) ≤ ε / (8 * (|D| + 1)) :=
    (measureReal_mono inter_subset_right hBf).trans hB
  have m2 : volume.real (K \ B) ≤ V := measureReal_mono sdiff_subset hKf.ne
  have hD0 : 0 ≤ |D| := abs_nonneg D
  have k1 : (2 * |D|) * volume.real (K ∩ B) ≤ ε / 4 := by
    calc (2 * |D|) * volume.real (K ∩ B) ≤ (2 * |D|) * (ε / (8 * (|D| + 1))) := by gcongr
      _ = ε / 4 * (|D| / (|D| + 1)) := by field_simp; ring
      _ ≤ ε / 4 * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε / 4 := mul_one _
  have k2 : ε' * volume.real (K \ B) ≤ ε / 4 := by
    calc ε' * volume.real (K \ B) ≤ ε' * V := by gcongr
      _ = ε / 4 * (V / (V + 1)) := by simp only [ε']; field_simp
      _ ≤ ε / 4 * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε / 4 := mul_one _
  rw [Real.norm_eq_abs] at e1 e2
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add (e1.trans k1) (e2.trans k2)
    _ < ε := by linarith

end VolumeIntegralConvergence
end MonopoleEquations
