import MonopoleEquations.LinearizationLimits.MollifiedCutoffs
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace MollifiedCutoffConvergence

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem tendsto_convolve_cutoff_smul_nhds_zero {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → W}
    (hw : ∀ φ : RealFourSpace → W, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Tendsto (fun n => ∫ x in tsupport φ, ⟪f n x, φ x⟫) l (𝓝 0))
    {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {ρ : RealFourSpace → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hint : ∀ᶠ n in l, Continuous (fun x => χ x • f n x)) (x : RealFourSpace) :
    Tendsto (fun n => convolve ρ (fun y => χ y • f n y) x) l (𝓝 0) := by
  have key : ∀ w : W, Tendsto (fun n => ⟪w, convolve ρ (fun y => χ y • f n y) x⟫) l (𝓝 0) := by
    intro w
    let φ : RealFourSpace → W := fun y => (ρ (x - y) * χ y) • w
    have hφ : ContDiff ℝ ∞ φ :=
      ((hρ.comp (contDiff_const.sub contDiff_id)).mul hχ).smul contDiff_const
    have hsupp : Function.support φ ⊆ Function.support χ := fun y hy h0 => hy (by simp [φ, h0])
    have hφc : HasCompactSupport φ := hχc.mono hsupp
    have hφU : tsupport φ ⊆ U := (closure_mono hsupp).trans hχU
    refine (hw φ hφ hφc hφU).congr' ?_
    filter_upwards [hint] with n hn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy])]
    have hi : Integrable (fun y => ρ (x - y) • (χ y • f n y)) := by
      refine ((hρ.continuous.comp (continuous_const.sub continuous_id)).smul hn
        ).integrable_of_hasCompactSupport ?_
      exact hχc.mono (fun y hy h0 => hy (by simp [h0]))
    unfold convolve
    rw [← integral_inner hi w]
    congr 1
    ext y
    simp only [φ, inner_smul_right, real_inner_comm]
    ring
  set b := stdOrthonormalBasis ℝ W
  have hb : ∀ n, ∑ i, ⟪b i, convolve ρ (fun y => χ y • f n y) x⟫ • b i =
      convolve ρ (fun y => χ y • f n y) x := fun n => b.sum_repr' _
  have ht : Tendsto (fun n => ∑ i, ⟪b i, convolve ρ (fun y => χ y • f n y) x⟫ • b i) l
      (𝓝 (∑ i, (0 : ℝ) • b i)) :=
    tendsto_finsetSum _ (fun i _ => (key (b i)).smul_const (b i))
  simpa [hb] using ht

theorem eventually_forall_norm_convolve_le {ι : Type} {l : Filter ι} {ρ : RealFourSpace → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    {g : ι → RealFourSpace → W} {M : ℝ}
    (hg : ∀ᶠ n in l, Continuous (g n) ∧ HasCompactSupport (g n) ∧ ∫ y, ‖g n y‖ ≤ M)
    (hpt : ∀ x, Tendsto (fun n => convolve ρ (g n) x) l (𝓝 0)) {L : Set RealFourSpace} (hL : IsCompact L)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, ∀ x ∈ L, ‖convolve ρ (g n) x‖ ≤ δ := by
  set M' := max M 0 + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  have hMM' : M ≤ M' := by have := le_max_left M 0; linarith
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.mp (hρc.uniformContinuous_of_continuous hρ)
    (δ / (2 * M')) (by positivity)
  obtain ⟨t, htL, htf, hcov⟩ := hL.finite_cover_balls hη
  have hev : ∀ᶠ n in l, ∀ x ∈ t, ‖convolve ρ (g n) x‖ < δ / 2 := by
    rw [eventually_all_finite htf]
    intro x _
    have := (hpt x).eventually (ball_mem_nhds (0 : W) (half_pos hδ))
    filter_upwards [this] with n hn
    simpa [dist_zero_right] using hn
  filter_upwards [hev, hg] with n hn ⟨hc, hs, hM⟩
  intro x hx
  obtain ⟨x', hx't, hxx'⟩ := mem_iUnion₂.mp (hcov hx)
  have hint : ∀ z, Integrable (fun y => ρ (z - y) • g n y) := fun z =>
    ((hρ.comp (continuous_const.sub continuous_id)).smul hc).integrable_of_hasCompactSupport
      (hs.mono (fun y hy h0 => hy (by simp [h0])))
  have hdiff : convolve ρ (g n) x - convolve ρ (g n) x' = ∫ y, (ρ (x - y) - ρ (x' - y)) • g n y := by
    unfold convolve
    rw [← integral_sub (hint x) (hint x')]
    congr 1
    ext y
    rw [sub_smul]
  have hbd : ‖convolve ρ (g n) x - convolve ρ (g n) x'‖ ≤ δ / (2 * M') * ∫ y, ‖g n y‖ := by
    rw [hdiff, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hc.norm.integrable_of_hasCompactSupport hs.norm
      |>.const_mul _) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := hu (a := x - y) (b := x' - y) (by
      rw [dist_sub_right]; exact mem_ball.mp hxx')
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]
    exact this.le
  have h2 : δ / (2 * M') * ∫ y, ‖g n y‖ ≤ δ / 2 := by
    calc δ / (2 * M') * ∫ y, ‖g n y‖ ≤ δ / (2 * M') * M' :=
          mul_le_mul_of_nonneg_left (hM.trans hMM') (by positivity)
      _ = δ / 2 := by field_simp
  have h3 := norm_sub_norm_le (convolve ρ (g n) x) (convolve ρ (g n) x')
  have h4 := hn x' hx't
  linarith

end MollifiedCutoffConvergence
end MonopoleEquations
