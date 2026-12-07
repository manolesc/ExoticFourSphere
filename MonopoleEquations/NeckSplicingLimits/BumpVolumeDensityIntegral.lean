import MonopoleEquations.NeckSplicingLimits.VolumeDensityEstimates
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BumpLocalizedIntegral
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem abs_integral_bump_mul_volumeDensity_sub_le {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) (hUo : IsOpen (𝒜.chartTarget a))
    {ι : Type} {l : Filter ι} {tn : ι → ℝ} {t' : ℝ} (ht : Tendsto tn l (𝓝 t'))
    {f : ι → RealFourSpace → ℝ} {f' : RealFourSpace → ℝ} (hfn : ∀ᶠ n in l, ContinuousOn (f n) (𝒜.chartTarget a))
    (hf' : ContinuousOn f' (𝒜.chartTarget a)) {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ) (hB : closedBall y δ ⊆ 𝒜.chartTarget a)
    (hu : TendstoUniformlyOn f f' l (closedBall y δ \ ball y (δ / 2)))
    {c η D : ℝ} (hη : 0 < η)
    (hc : ∀ᶠ n in l, |(∫ x in ball y (δ / 2), f n x * ((M (tn n)).frame a).volumeDensity x) - c| ≤ η)
    (hD : ∀ x ∈ closedBall y δ, |f' x * ((M t').frame a).volumeDensity x| ≤ D)
    (hDv : D * volume.real (closedBall y δ) ≤ η) :
    (∀ᶠ n in l, |(∫ x in 𝒜.chartTarget a, piecewiseLinearBump y δ x * (f n x * ((M (tn n)).frame a).volumeDensity x)) - c| ≤ 3 * η) ∧
    |∫ x in 𝒜.chartTarget a, piecewiseLinearBump y δ x * (f' x * ((M t').frame a).volumeDensity x)| ≤ η := by
  set A := closedBall y δ \ ball y (δ / 2)
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hAB : A ⊆ closedBall y δ := diff_subset
  have hAU : A ⊆ 𝒜.chartTarget a := hAB.trans hB
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD y (mem_closedBall_self hδ.le))
  have hcbf : volume (closedBall y δ) ≠ ⊤ := (isCompact_closedBall y δ).measure_lt_top.ne
  have bnd : ∀ s ⊆ closedBall y δ, |∫ x in s, piecewiseLinearBump y δ x * (f' x * ((M t').frame a).volumeDensity x)| ≤ η := by
    intro s hs
    have e := norm_setIntegral_le_of_norm_le_const (s := s) (μ := volume)
      (f := fun x => piecewiseLinearBump y δ x * (f' x * ((M t').frame a).volumeDensity x)) (C := D)
      ((measure_mono hs).trans_lt (isCompact_closedBall y δ).measure_lt_top) fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (piecewiseLinearBump_nonneg y δ x)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (piecewiseLinearBump_le_one y δ x)).trans (hD x (hs hx))
    rw [Real.norm_eq_abs] at e
    exact e.trans ((mul_le_mul_of_nonneg_left (measureReal_mono hs hcbf) hD0).trans hDv)
  obtain ⟨Cf, hCf⟩ := hAc.exists_bound_of_continuousOn (hf'.mono hAU)
  obtain ⟨W, hW0, hW⟩ := exists_bound_volumeDensity_of_isSmoothFamily hM a hAc hAU t'
  have hnear : ∀ᶠ n in l, tn n ∈ Icc (t' - 1) (t' + 1) :=
    ht (Icc_mem_nhds (by linarith) (by linarith))
  have hJ : Tendsto (fun n => ∫ x in A, piecewiseLinearBump y δ x * (f n x * ((M (tn n)).frame a).volumeDensity x)) l
      (𝓝 (∫ x in A, piecewiseLinearBump y δ x * (f' x * ((M t').frame a).volumeDensity x))) := by
    refine tendsto_setIntegral_of_uniform_approx hAc ?_ (((continuous_piecewiseLinearBump y δ).continuousOn.mul (hf'.mul (continuousOn_volumeDensity_of_isSmoothFamily hM a t'))).mono hAU) ?_
    · filter_upwards [hfn] with n hn
      exact ((continuous_piecewiseLinearBump y δ).continuousOn.mul (hn.mul (continuousOn_volumeDensity_of_isSmoothFamily hM a _))).mono hAU
    · intro ε hε
      set Cm := max Cf 0
      have hCm : 0 ≤ Cm := le_max_right _ _
      have hU1 := Metric.tendstoUniformlyOn_iff.1 hu (ε / (2 * (W + 1))) (div_pos hε (by linarith))
      have hU2 := eventually_abs_volumeDensity_sub_le hM a hAc hAU ht (ε / (2 * (Cm + 1))) (div_pos hε (by linarith))
      filter_upwards [hU1, hU2, hnear] with n h1 h2 htn x hx
      have e1 : |f n x - f' x| ≤ ε / (2 * (W + 1)) := by
        have := (h1 x hx).le; rwa [Real.dist_eq, abs_sub_comm] at this
      have hf'x : |f' x| ≤ Cm := by
        have := hCf x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
      have e := abs_mul_mul_sub_mul_mul_le (piecewiseLinearBump_nonneg y δ x) (piecewiseLinearBump_le_one y δ x) e1 (hW _ htn x hx) hf'x (h2 x hx)
      rw [← mul_assoc, ← mul_assoc]
      refine e.trans ?_
      have k1 : ε / (2 * (W + 1)) * W ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have k2 : Cm * (ε / (2 * (Cm + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  have hJ' := bnd A hAB
  refine ⟨?_, ?_⟩
  · filter_upwards [hc, (Metric.tendsto_nhds.1 hJ) η hη, hfn] with n h1 h2 h3
    rw [setIntegral_piecewiseLinearBump_mul_eq_add (h := fun x => f n x * ((M (tn n)).frame a).volumeDensity x) hUo hδ hB (h3.mul (continuousOn_volumeDensity_of_isSmoothFamily hM a _)),
      show closedBall y δ \ ball y (δ / 2) = A from rfl]
    rw [Real.dist_eq] at h2
    rw [abs_le] at h1 hJ' ⊢
    rw [abs_lt] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hJ'.1, hJ'.2]
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUo.measurableSet hB
      (fun x hx => by rw [piecewiseLinearBump_eq_zero_of_notMem_closedBall hδ hx.2, zero_mul])]
    exact bnd _ subset_rfl

end BumpLocalizedIntegral
end MonopoleEquations
