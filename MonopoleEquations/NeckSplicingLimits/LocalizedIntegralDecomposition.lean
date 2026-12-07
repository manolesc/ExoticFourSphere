import MonopoleEquations.NeckSplicingLimits.BumpVolumeDensityIntegral
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BumpLocalizedIntegral
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem globalize_localize_mul (hA : 𝒜.IsAdmissible) (g : X → ℝ) (F : 𝒜.LocalFamily ℝ) (p : X) :
    𝒜.globalize (fun b x => 𝒜.localize g b x * F b x) p = g p * 𝒜.globalize F p := by
  simp only [FiniteAtlas.globalize, FiniteAtlas.localize, Function.comp_apply, (𝒜.chart _).left_inv (hA.mem_chart_chartIndex_source p)]

theorem isContinuous_localize_mul (hA : 𝒜.IsAdmissible) {g : X → ℝ} (hg : Continuous g) {F : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F) :
    𝒜.IsContinuous (fun b x => 𝒜.localize g b x * F b x) := by
  refine ⟨fun a b x hx => ?_, fun a => ((hA.continuous_localize hg).2 a).mul (hF.2 a)⟩
  show 𝒜.localize g a x * F a x = 𝒜.localize g b (𝒜.transition a b x) * F b (𝒜.transition a b x)
  rw [(hA.isCompatible_localize g) a b x hx, hF.1 a b x hx]

theorem isContinuous_sum {κ : Type} (S : Finset κ) {F : κ → 𝒜.LocalFamily ℝ} (h : ∀ i ∈ S, 𝒜.IsContinuous (F i)) :
    𝒜.IsContinuous (fun b x => ∑ i ∈ S, F i b x) :=
  ⟨fun a b x hx => Finset.sum_congr rfl fun i hi => (h i hi).1 a b x hx,
    fun a => continuousOn_finset_sum S fun i hi => (h i hi).2 a⟩

theorem integral_localize_chartBump_mul [T2Space X] [MeasurableSpace X] (hA : 𝒜.IsAdmissible) {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties)
    (a : Fin 𝒜.numCharts) {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall y δ ⊆ 𝒜.chartTarget a) {F : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F) :
    G.integral (fun b x => 𝒜.localize (chartBump (𝒜.chart a) y δ) b x * F b x) =
      ∫ x in 𝒜.chartTarget a, piecewiseLinearBump y δ x * (F a x * (G.frame a).volumeDensity x) := by
  rw [hG.int_eq_setIntegral_chart_of_isCompact a (isContinuous_localize_mul hA (continuous_chartBump _ hδ hB) hF) (isCompact_closedBall y δ) hB
    (fun p hp => by rw [globalize_localize_mul hA, image_eq_zero_of_notMem_tsupport
      (fun h => hp (tsupport_chartBump_subset _ hδ hB h)), zero_mul])]
  refine setIntegral_congr_fun (hA.isOpen_chartTarget a).measurableSet fun x hx => ?_
  show 𝒜.localize (chartBump (𝒜.chart a) y δ) a x * F a x * (G.frame a).volumeDensity x = piecewiseLinearBump y δ x * (F a x * (G.frame a).volumeDensity x)
  rw [show 𝒜.localize (chartBump (𝒜.chart a) y δ) a x = chartBump (𝒜.chart a) y δ ((𝒜.chart a).symm x) from rfl,
    chartBump_symm _ _ _ hx, mul_assoc]

theorem eventually_mul_volume_closedBall_le (y : RealFourSpace) (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), D * volume.real (closedBall y δ) ≤ η := by
  set c := volume.real (ball (0 : RealFourSpace) 1)
  have hb : ∀ δ : ℝ, 0 ≤ δ → volume.real (closedBall y δ) = δ ^ 4 * c := by
    intro δ hδ
    simp only [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball _ y hδ,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ 4), c]
  have ht : Tendsto (fun δ : ℝ => D * (δ ^ 4 * c)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun δ : ℝ => D * (δ ^ 4 * c)) := by fun_prop
    simpa using this.tendsto 0
  have h2 := (tendsto_order.1 ht).2 η hη
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with δ h h0
  rw [hb δ (le_of_lt h0)]; exact h.le

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem eventually_closedBall_subset_and_integral_estimates (hA : 𝒜.IsAdmissible) {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) {q : X}
    (hq : q ∈ (𝒜.chart a).source) {W : Set X} (hWo : IsOpen W) (hqW : q ∈ W)
    {ι : Type} {l : Filter ι} {tn : ι → ℝ} {t' : ℝ} {f : ι → RealFourSpace → ℝ} {f' : RealFourSpace → ℝ}
    (hf' : ContinuousOn f' (𝒜.chartTarget a)) {c η : ℝ} (hη : 0 < η)
    (hc : MassConcentratesAt l (fun n x => f n x * ((M (tn n)).frame a).volumeDensity x) (fun _ => 𝒜.chart a q) (fun _ => 1) c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), closedBall (𝒜.chart a q) δ ⊆ 𝒜.chartTarget a ∧
      (𝒜.chart a).symm '' closedBall (𝒜.chart a q) δ ⊆ W ∧
      (∀ᶠ n in l, |(∫ x in ball (𝒜.chart a q) (δ / 2), f n x * ((M (tn n)).frame a).volumeDensity x) - c| ≤ η) ∧
      ∃ D, (∀ x ∈ closedBall (𝒜.chart a q) δ, |f' x * ((M t').frame a).volumeDensity x| ≤ D) ∧
        D * volume.real (closedBall (𝒜.chart a q) δ) ≤ η := by
  have hy : 𝒜.chart a q ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source hq
  obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.1 (hA.isOpen_chartTarget a) _ hy
  have hW' : (𝒜.chart a).symm ⁻¹' W ∈ 𝓝 (𝒜.chart a q) :=
    (𝒜.chart a).continuousAt_symm hy (hWo.mem_nhds (by rw [(𝒜.chart a).left_inv hq]; exact hqW))
  obtain ⟨ε2, hε2, hb2⟩ := Metric.mem_nhds_iff.1 hW'
  obtain ⟨δ₀, hδ₀, hC⟩ := hc η hη
  have hr0 : closedBall (𝒜.chart a q) (ε1 / 2) ⊆ 𝒜.chartTarget a :=
    (closedBall_subset_ball (by linarith)).trans hb1
  obtain ⟨D0, hD0⟩ := (isCompact_closedBall (𝒜.chart a q) (ε1 / 2)).exists_bound_of_continuousOn
    ((hf'.mul (continuousOn_volumeDensity_of_isSmoothFamily hM a t')).mono hr0)
  have hpos : 0 < min (min ε1 ε2) (min (2 * δ₀) (ε1 / 2)) :=
    lt_min (lt_min hε1 hε2) (lt_min (by linarith) (by linarith))
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min (min ε1 ε2) (min (2 * δ₀) (ε1 / 2)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [h1, self_mem_nhdsWithin, eventually_mul_volume_closedBall_le (𝒜.chart a q) D0 hη] with δ hδ hδ0 hDv
  have hδ0' : (0 : ℝ) < δ := hδ0
  have e1 : δ < ε1 := hδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : δ < ε2 := hδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : δ < 2 * δ₀ := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : δ < ε1 / 2 := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(closedBall_subset_ball e1).trans hb1, ?_, ?_, D0, ?_, hDv⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hb2 (closedBall_subset_ball e2 hx)
  · filter_upwards [hC (δ / 2) ⟨by linarith, by linarith⟩] with n hn
    simpa only [mul_one] using hn
  · intro x hx
    have := hD0 x (closedBall_subset_closedBall e4.le hx)
    rwa [Real.norm_eq_abs] at this

theorem abs_sub_sum_sub_le_of_decomposition {κ : Type} (S : Finset κ) {I I' A A' η : ℝ} {Bn B' c : κ → ℝ}
    (hI : I = A + ∑ q ∈ S, Bn q) (hI' : I' = A' + ∑ q ∈ S, B' q) (h1 : |A - A'| ≤ η)
    (h2 : ∀ q ∈ S, |Bn q - c q| ≤ 3 * η) (h3 : ∀ q ∈ S, |B' q| ≤ η) :
    |I - (I' + ∑ q ∈ S, c q)| ≤ (1 + 4 * S.card) * η := by
  have hs : |∑ q ∈ S, (Bn q - c q - B' q)| ≤ ∑ q ∈ S, 4 * η :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => by
      have e1 := h2 q hq
      have e2 := h3 q hq
      rw [abs_le] at e1 e2 ⊢; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2])
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have e : I - (I' + ∑ q ∈ S, c q) = (A - A') + ∑ q ∈ S, (Bn q - c q - B' q) := by
    rw [hI, hI', Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [e]
  calc _ ≤ |A - A'| + |∑ q ∈ S, (Bn q - c q - B' q)| := abs_add_le _ _
    _ ≤ η + S.card * (4 * η) := add_le_add h1 hs
    _ = (1 + 4 * S.card) * η := by ring

end BumpLocalizedIntegral
end MonopoleEquations
