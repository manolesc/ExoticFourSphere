import MonopoleEquations.LinearizationLimits.VolumeDensityContinuity
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace VolumeIntegralConvergence
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

open Classical in
theorem tendsto_setIntegral_chart_cutoff_mul_volumeDensity (hA : 𝒜.IsAdmissible) {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts)
    {χ : X → ℝ} (hχc : Continuous χ) (hχ0 : ∀ p, 0 ≤ χ p) (hχ1 : ∀ p, χ p ≤ 1)
    (hsupp : tsupport χ ⊆ (𝒜.chart a).source) {ι : Type} {l : Filter ι} {tn : ι → ℝ} {t' : ℝ}
    (ht : Tendsto tn l (𝓝 t')) (S : Finset X) {f : ι → RealFourSpace → ℝ} {f' : RealFourSpace → ℝ} {C : ℝ}
    (hf : ∀ᶠ n in l, ContinuousOn (f n) (𝒜.chartTarget a) ∧ ∀ x ∈ 𝒜.chartTarget a, |f n x| ≤ C)
    (hf' : ContinuousOn f' (𝒜.chartTarget a))
    (hu : ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn f f' l K) :
    Tendsto (fun n => ∫ x in 𝒜.chartTarget a, χ ((𝒜.chart a).symm x) * f n x * ((M (tn n)).frame a).volumeDensity x) l
      (𝓝 (∫ x in 𝒜.chartTarget a, χ ((𝒜.chart a).symm x) * f' x * ((M t').frame a).volumeDensity x)) := by
  obtain ⟨hK, hKU⟩ := hA.isCompact_image_chart a (tsupport χ) (isClosed_tsupport χ) hsupp
  set K := 𝒜.chart a '' tsupport χ
  have hUo : IsOpen (𝒜.chartTarget a) := hA.isOpen_chartTarget a
  have hz : ∀ x ∈ 𝒜.chartTarget a \ K, χ ((𝒜.chart a).symm x) = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun h => hx.2 ⟨_, h, ?_⟩
    exact (𝒜.chart a).right_inv hx.1
  have hχU : ContinuousOn (fun x => χ ((𝒜.chart a).symm x)) (𝒜.chartTarget a) :=
    hχc.comp_continuousOn (𝒜.chart a).continuousOn_symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUo.measurableSet hKU
    (fun x hx => by simp only [hz x hx, zero_mul])]
  refine Tendsto.congr' (f₁ := fun n => ∫ x in K, χ ((𝒜.chart a).symm x) * f n x * ((M (tn n)).frame a).volumeDensity x)
    ?_ ?_
  · exact Eventually.of_forall fun n => (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      hUo.measurableSet hKU (fun x hx => by simp only [hz x hx, zero_mul])).symm
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn (hf'.mono hKU)
  set Cm := max (max C Cf) 0
  have hCm : 0 ≤ Cm := le_max_right _ _
  obtain ⟨W, hW0, hW⟩ := exists_bound_volumeDensity_near hM a hK hKU t'
  have hnear : ∀ᶠ n in l, tn n ∈ Icc (t' - 1) (t' + 1) :=
    ht (Icc_mem_nhds (by linarith) (by linarith))
  have hf'K : ∀ x ∈ K, |f' x| ≤ Cm := fun x hx => by
    have := hCf x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  refine tendsto_setIntegral_of_bounded_of_uniform_off_finset hK (S.image (𝒜.chart a)) (D := 1 * Cm * W) ?_ ?_ ?_ ?_
  · filter_upwards [hf, hnear] with n hn htn
    refine ⟨((hχU.mul hn.1).mul (continuousOn_volumeDensity hM a _)).mono hKU, fun x hx => ?_⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ0 _)]
    have h2 : |f n x| ≤ Cm := (hn.2 x (hKU hx)).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact mul_le_mul (mul_le_mul (hχ1 _) h2 (abs_nonneg _) zero_le_one) (hW _ htn x hx)
      (abs_nonneg _) (by positivity)
  · exact ((hχU.mul hf').mul (continuousOn_volumeDensity hM a _)).mono hKU
  · intro x hx
    have htm : t' ∈ Icc (t' - 1) (t' + 1) := ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ0 _)]
    exact mul_le_mul (mul_le_mul (hχ1 _) (hf'K x hx) (abs_nonneg _) zero_le_one) (hW _ htm x hx)
      (abs_nonneg _) (by positivity)
  · intro L hLK hL hLF ε hε
    have hLS : L ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := by
      intro x hx
      refine ⟨hKU (hLK hx), fun hS => hLF _ (Finset.mem_image.2 ⟨_, hS, ?_⟩) hx⟩
      exact (𝒜.chart a).right_inv (hKU (hLK hx))
    have hU1 := Metric.tendstoUniformlyOn_iff.1 (hu L hLS hL) (ε / (2 * (W + 1))) (by positivity)
    have hU2 := eventually_abs_sub_volumeDensity_le hM a hL (hLK.trans hKU) ht (ε / (2 * (Cm + 1))) (by positivity)
    filter_upwards [hU1, hU2, hnear] with n h1 h2 htn x hx
    have e1 : |f n x - f' x| ≤ ε / (2 * (W + 1)) := by
      have := (h1 x hx).le; rwa [Real.dist_eq, abs_sub_comm] at this
    have e := abs_mul_sub_mul_le_of_abs_sub_le (hχ0 ((𝒜.chart a).symm x)) (hχ1 _) e1 (hW _ htn x (hLK hx)) (hf'K x (hLK hx)) (h2 x hx)
    refine e.trans ?_
    have k1 : ε / (2 * (W + 1)) * W ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have k2 : Cm * (ε / (2 * (Cm + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

end VolumeIntegralConvergence

theorem tendsto_integral_of_tendstoUniformlyOn_offFinite [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] : IntegralTendstoOfBoundedConvergence := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l tn t' S f f' C ht hf' hfn hu
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  obtain ⟨χ, hχ⟩ := hA.exists_isPartitionOfUnity
  have hG : ∀ t, (M t).frameGeometry.IntegralProperties := fun t => (@Fact.out IntegralPropertiesHold _) (M t).frameGeometry
  rw [(hG t').integral_eq_sum_partitionOfUnity hχ hf']
  refine Tendsto.congr' (hfn.mono fun n hn => ((hG (tn n)).integral_eq_sum_partitionOfUnity hχ hn.1).symm) ?_
  refine tendsto_finsetSum _ fun a _ => ?_
  have hχ1 : ∀ p, χ a p ≤ 1 := fun p => by
    rw [← hχ.sum_eq_one p]; exact Finset.single_le_sum (fun b _ => hχ.nonneg b p) (Finset.mem_univ a)
  refine VolumeIntegralConvergence.tendsto_setIntegral_chart_cutoff_mul_volumeDensity hA hM a (hχ.contMDiff a).continuous (hχ.nonneg a) hχ1 (hχ.tsupport_subset a) ht S
    (C := C) ?_ (hf'.2 a) (hu a)
  filter_upwards [hfn] with n hn
  exact ⟨hn.1.2 a, fun x hx => by have := hn.2 a x hx; rwa [Real.norm_eq_abs] at this⟩

instance instFactIntegralTendstoOfBoundedConvergence [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] : Fact IntegralTendstoOfBoundedConvergence :=
  ⟨tendsto_integral_of_tendstoUniformlyOn_offFinite⟩

end MonopoleEquations
