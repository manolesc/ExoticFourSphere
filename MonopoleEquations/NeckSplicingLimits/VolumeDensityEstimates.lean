import MonopoleEquations.NeckSplicingLimits.ChartBumpFunction
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BumpLocalizedIntegral
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem det_ne_zero_of_isInvertible {F : RealFourSpace →L[ℝ] RealFourSpace} (h : F.IsInvertible) : F.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

theorem continuousOn_prod_volumeDensity_of_isSmoothFamily {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) :
    ContinuousOn (fun z : ℝ × RealFourSpace => ((M z.1).frame a).volumeDensity z.2) (univ ×ˢ 𝒜.chartTarget a) := by
  have hd : ContinuousOn (fun z : ℝ × RealFourSpace => ((M z.1).frame a z.2).det) (univ ×ˢ 𝒜.chartTarget a) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hM a).continuousOn
  exact hd.abs.inv₀ fun z hz => abs_ne_zero.mpr (det_ne_zero_of_isInvertible (((M z.1).frame_isSmoothOn a).isInvertible z.2 hz.2))

theorem continuousOn_volumeDensity_of_isSmoothFamily {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) (t : ℝ) :
    ContinuousOn (fun x => ((M t).frame a).volumeDensity x) (𝒜.chartTarget a) :=
  (continuousOn_prod_volumeDensity_of_isSmoothFamily hM a).comp (Continuous.continuousOn (f := fun x : RealFourSpace => (t, x)) (by fun_prop))
    (fun x hx => ⟨mem_univ _, hx⟩)

theorem exists_bound_volumeDensity_of_isSmoothFamily {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hK : IsCompact K)
    (hKU : K ⊆ 𝒜.chartTarget a) (t' : ℝ) : ∃ W, 0 ≤ W ∧ ∀ t ∈ Icc (t' - 1) (t' + 1), ∀ x ∈ K,
      |((M t).frame a).volumeDensity x| ≤ W := by
  obtain ⟨W, hW⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((continuousOn_prod_volumeDensity_of_isSmoothFamily hM a).mono (prod_mono (subset_univ _) hKU))
  refine ⟨max W 0, le_max_right _ _, fun t ht x hx => ?_⟩
  have := hW (t, x) ⟨ht, hx⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem eventually_abs_volumeDensity_sub_le {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L)
    (hLU : L ⊆ 𝒜.chartTarget a) {ι : Type} {l : Filter ι} {tn : ι → ℝ} {t' : ℝ} (ht : Tendsto tn l (𝓝 t')) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ L, |((M (tn n)).frame a).volumeDensity x - ((M t').frame a).volumeDensity x| ≤ ε := by
  intro ε hε
  have hU := ((isCompact_Icc (a := t' - 1) (b := t' + 1)).prod hL).uniformContinuousOn_of_continuous
    ((continuousOn_prod_volumeDensity_of_isSmoothFamily hM a).mono (prod_mono (subset_univ _) hLU))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hU ε hε
  have hev : ∀ᶠ n in l, dist (tn n) t' < min δ 1 := (Metric.tendsto_nhds.1 ht) _ (lt_min hδ one_pos)
  filter_upwards [hev] with n hn x hx
  have h1 : dist (tn n) t' < 1 := hn.trans_le (min_le_right _ _)
  have hmem : tn n ∈ Icc (t' - 1) (t' + 1) := by
    rw [Real.dist_eq, abs_lt] at h1; constructor <;> linarith
  have hmem' : t' ∈ Icc (t' - 1) (t' + 1) := by constructor <;> linarith
  have := hδ' (tn n, x) ⟨hmem, hx⟩ (t', x) ⟨hmem', hx⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hn.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at this
  exact this.le

theorem abs_mul_mul_sub_mul_mul_le {χ f f' v v' ε1 ε2 Cm W : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hf : |f - f'| ≤ ε1)
    (hv : |v| ≤ W) (hf' : |f'| ≤ Cm) (hvv : |v - v'| ≤ ε2) :
    |χ * f * v - χ * f' * v'| ≤ ε1 * W + Cm * ε2 := by
  have e : χ * f * v - χ * f' * v' = χ * ((f - f') * v + f' * (v - v')) := by ring
  have hε1 : 0 ≤ ε1 := (abs_nonneg _).trans hf
  have hCm : 0 ≤ Cm := (abs_nonneg _).trans hf'
  rw [e, abs_mul, abs_of_nonneg h0]
  have h2 : |(f - f') * v + f' * (v - v')| ≤ ε1 * W + Cm * ε2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hf hv (abs_nonneg _) hε1) (mul_le_mul hf' hvv (abs_nonneg _) hCm)
  calc χ * |(f - f') * v + f' * (v - v')| ≤ 1 * (ε1 * W + Cm * ε2) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem piecewiseLinearBump_eq_zero_of_notMem_closedBall {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ) {x : RealFourSpace} (hx : x ∉ closedBall y δ) :
    piecewiseLinearBump y δ x = 0 := by
  refine piecewiseLinearBump_eq_zero hδ ?_
  by_contra h; exact hx (mem_closedBall.2 (not_le.1 h).le)

theorem setIntegral_piecewiseLinearBump_mul_eq_add {U : Set RealFourSpace} (hU : IsOpen U) {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ) (hB : closedBall y δ ⊆ U)
    {h : RealFourSpace → ℝ} (hh : ContinuousOn h U) :
    ∫ x in U, piecewiseLinearBump y δ x * h x =
      (∫ x in ball y (δ / 2), h x) + ∫ x in closedBall y δ \ ball y (δ / 2), piecewiseLinearBump y δ x * h x := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hB
    (fun x hx => by rw [piecewiseLinearBump_eq_zero_of_notMem_closedBall hδ hx.2, zero_mul])]
  have hint : IntegrableOn (fun x => piecewiseLinearBump y δ x * h x) (closedBall y δ) :=
    ((continuous_piecewiseLinearBump y δ).continuousOn.mul (hh.mono hB)).integrableOn_compact (isCompact_closedBall y δ)
  rw [← integral_inter_add_sdiff measurableSet_ball hint]
  congr 1
  have hsub : closedBall y δ ∩ ball y (δ / 2) = ball y (δ / 2) :=
    inter_eq_right.2 ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [piecewiseLinearBump_eq_one hδ (mem_ball.1 hx).le, one_mul]

end BumpLocalizedIntegral
end MonopoleEquations
