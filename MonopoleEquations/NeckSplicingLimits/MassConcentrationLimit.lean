import MonopoleEquations.NeckSplicingLimits.MassConcentration
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BumpLocalizedIntegral
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem tendsto_integral_add_sum_of_massConcentratesAt [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact IntegralTendstoOfBoundedConvergence] (M : ℝ → CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
    (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} (l : Ultrafilter ι) (tn : ι → ℝ) (t' : ℝ) (S : Finset X)
    (f : ι → 𝒜.LocalFamily ℝ) (f' : 𝒜.LocalFamily ℝ) (ht : Tendsto tn l (𝓝 t')) (hf' : 𝒜.IsContinuous f')
    (hfn : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous (f n))
    (hu : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn (fun n => f n a) (f' a) l K)
    (c : X → ℝ) (hc : ∀ q ∈ S, ∃ a, q ∈ (𝒜.chart a).source ∧ MassConcentratesAt (l : Filter ι)
      (fun n x => f n a x * ((M (tn n)).frame a).volumeDensity x) (fun _ => 𝒜.chart a q) (fun _ => 1) (c q)) :
    Tendsto (fun n => (M (tn n)).frameGeometry.integral (f n)) l (𝓝 ((M t').frameGeometry.integral f' + ∑ q ∈ S, c q)) := by
  have hc' : ∀ q, ∃ a : Fin 𝒜.numCharts, q ∈ S → (q ∈ (𝒜.chart a).source ∧ MassConcentratesAt (l : Filter ι)
      (fun n x => f n a x * ((M (tn n)).frame a).volumeDensity x) (fun _ => 𝒜.chart a q) (fun _ => 1) (c q)) := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨a, ha⟩ := hc q hq; exact ⟨a, fun _ => ha⟩
    · exact ⟨𝒜.chartIndex q, fun h => absurd h hq⟩
  choose aq haq using hc'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : (0 : ℝ) < 1 + 4 * S.card := by positivity
  filter_upwards [eventually_abs_integral_sub_add_sum_le M hP hM l tn t' S f f' ht hf' hfn hu c aq haq
    (η := ε / (2 * (1 + 4 * S.card))) (by positivity)] with n hn
  rw [Real.dist_eq]
  have e : (1 + 4 * (S.card : ℝ)) * (ε / (2 * (1 + 4 * S.card))) = ε / 2 := by
    field_simp
  linarith

theorem massConcentratesAt_zero_of_tendsto_integral [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact IntegralTendstoOfBoundedConvergence] (M : ℝ → CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
    (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} (l : Ultrafilter ι) (tn : ι → ℝ) (t' : ℝ) (S : Finset X)
    (f : ι → 𝒜.LocalFamily ℝ) (f' : 𝒜.LocalFamily ℝ) (ht : Tendsto tn l (𝓝 t')) (hf' : 𝒜.IsContinuous f')
    (hfn : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous (f n))
    (hu : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn (fun n => f n a) (f' a) l K)
    (hpos : ∀ᶠ n in (l : Filter ι), ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f n a x)
    (hlim : Tendsto (fun n => (M (tn n)).frameGeometry.integral (f n)) l (𝓝 ((M t').frameGeometry.integral f'))) :
    ∀ q ∈ S, ∀ a, q ∈ (𝒜.chart a).source → MassConcentratesAt (l : Filter ι)
      (fun n x => f n a x * ((M (tn n)).frame a).volumeDensity x) (fun _ => 𝒜.chart a q) (fun _ => 1) 0 := by
  classical
  intro q0 hq0 a0 ha0
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hG : ∀ t, (M t).frameGeometry.IntegralProperties := fun t => (@Fact.out IntegralPropertiesHold _) (M t).frameGeometry
  obtain ⟨aq, haq⟩ : ∃ aq : X → Fin 𝒜.numCharts, aq = fun q => if q = q0 then a0 else 𝒜.chartIndex q := ⟨_, rfl⟩
  have haqs : ∀ q, q ∈ (𝒜.chart (aq q)).source := by
    intro q
    by_cases h : q = q0
    · have : aq q = a0 := by rw [haq]; simp [h]
      rw [this, h]; exact ha0
    · have : aq q = 𝒜.chartIndex q := by rw [haq]; simp [h]
      rw [this]; exact hA.mem_chart_chartIndex_source q
  have hbdI : ∀ᶠ n in (l : Filter ι), (M (tn n)).frameGeometry.integral (f n) < (M t').frameGeometry.integral f' + 1 :=
    (tendsto_order.1 hlim).2 _ (lt_add_one _)
  have hc : ∀ q, ∃ c : ℝ, 0 ≤ c ∧ MassConcentratesAt (l : Filter ι)
      (fun n x => f n (aq q) x * ((M (tn n)).frame (aq q)).volumeDensity x) (fun _ => 𝒜.chart (aq q) q) (fun _ => 1) c := by
    intro q
    have hy : 𝒜.chart (aq q) q ∈ 𝒜.chartTarget (aq q) := (𝒜.chart (aq q)).map_source (haqs q)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hA.isOpen_chartTarget (aq q)) _ hy
    have hB : closedBall (𝒜.chart (aq q) q) (2 * (ε / 4)) ⊆ 𝒜.chartTarget (aq q) :=
      (closedBall_subset_ball (by linarith)).trans hb
    have hB1 : closedBall (𝒜.chart (aq q) q) (ε / 4) ⊆ 𝒜.chartTarget (aq q) :=
      (closedBall_subset_closedBall (by linarith)).trans hB
    refine exists_massConcentratesAt_of_nonneg_of_integral_le l _ _ (r0 := ε / 4) (Bd := (M t').frameGeometry.integral f' + 1) (by positivity) ?_ ?_ ?_
    · filter_upwards [hfn] with n hn
      exact ((((hn.2 (aq q)).mul (continuousOn_volumeDensity_of_isSmoothFamily hM (aq q) _)).mono hB1).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    · filter_upwards [hpos] with n hn x hx
      exact mul_nonneg (hn (aq q) x (hB1 (ball_subset_closedBall hx))) (volumeDensity_nonneg _ _)
    · filter_upwards [hfn, hpos, hbdI] with n h1 h2 h3
      exact (setIntegral_ball_le_integral_of_nonneg hA (hG (tn n)) (aq q) (by positivity) hB h1 h2).trans h3.le
  choose c hc0 hcC using hc
  have h1 := tendsto_integral_add_sum_of_massConcentratesAt M hP hM l tn t' S f f' ht hf' hfn hu c (fun q _ => ⟨aq q, haqs q, hcC q⟩)
  have hsum : ∑ q ∈ S, c q = 0 := by
    have := tendsto_nhds_unique h1 hlim
    linarith
  have hq0c : c q0 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hc0 q).1 hsum q0 hq0
  have hfin := hcC q0
  have : aq q0 = a0 := by rw [haq]; simp
  rw [this, hq0c] at hfin
  exact hfin

end BumpLocalizedIntegral
end MonopoleEquations
