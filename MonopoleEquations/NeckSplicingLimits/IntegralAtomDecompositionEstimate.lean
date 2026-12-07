import MonopoleEquations.NeckSplicingLimits.LocalizedIntegralDecomposition
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BumpLocalizedIntegral
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem eventually_abs_integral_sub_add_sum_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact IntegralTendstoOfBoundedConvergence] (M : ℝ → CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
    (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} (l : Ultrafilter ι) (tn : ι → ℝ) (t' : ℝ) (S : Finset X)
    (f : ι → 𝒜.LocalFamily ℝ) (f' : 𝒜.LocalFamily ℝ) (ht : Tendsto tn l (𝓝 t')) (hf' : 𝒜.IsContinuous f')
    (hfn : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous (f n))
    (hu : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn (fun n => f n a) (f' a) l K)
    (c : X → ℝ) (aq : X → Fin 𝒜.numCharts) (haq : ∀ q ∈ S, q ∈ (𝒜.chart (aq q)).source ∧ MassConcentratesAt (l : Filter ι)
      (fun n x => f n (aq q) x * ((M (tn n)).frame (aq q)).volumeDensity x) (fun _ => 𝒜.chart (aq q) q) (fun _ => 1) (c q))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in (l : Filter ι),
      |(M (tn n)).frameGeometry.integral (f n) - ((M t').frameGeometry.integral f' + ∑ q ∈ S, c q)| ≤ (1 + 4 * S.card) * η := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hG : ∀ t, (M t).frameGeometry.IntegralProperties := fun t => (@Fact.out IntegralPropertiesHold _) (M t).frameGeometry
  obtain ⟨Wq, hWo, hWd⟩ := S.finite_toSet.t2_separation
  obtain ⟨δ, hδall, hδ⟩ := (((Filter.eventually_all_finset S).2 fun q hq =>
    eventually_closedBall_subset_and_integral_estimates hA hM (aq q) (haq q hq).1 (hWo q).2 (hWo q).1 (t' := t') (f := fun n => f n (aq q))
      (hf'.2 (aq q)) hη (haq q hq).2).and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  obtain ⟨g, hg⟩ : ∃ g : X → X → ℝ, g = fun q => chartBump (𝒜.chart (aq q)) (𝒜.chart (aq q) q) δ := ⟨_, rfl⟩
  have hgq : ∀ q, g q = chartBump (𝒜.chart (aq q)) (𝒜.chart (aq q) q) δ := fun q => by rw [hg]
  have hgc : ∀ q ∈ S, Continuous (g q) := fun q hq => by
    rw [hgq]; exact continuous_chartBump _ hδ0 (hδall q hq).1
  have hg0 : ∀ q p, 0 ≤ g q p := fun q p => by rw [hgq]; exact chartBump_nonneg _ _ _ _
  have hgW : ∀ q ∈ S, ∀ p, g q p ≠ 0 → p ∈ Wq q := by
    intro q hq p hp
    rw [hgq] at hp
    obtain ⟨hs, hb⟩ := mem_source_and_mem_ball_of_chartBump_ne_zero hδ0 hp
    exact (hδall q hq).2.1 ⟨_, ball_subset_closedBall hb, (𝒜.chart (aq q)).left_inv hs⟩
  have hdisj : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ∀ p, g q p ≠ 0 → g q' p = 0 := by
    intro q hq q' hq' hne p hp
    by_contra h'
    exact Set.disjoint_left.1 (hWd (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hq') hne)
      (hgW q hq p hp) (hgW q' hq' p h')
  have hsum : ∀ p, ∀ q ∈ S, g q p ≠ 0 → ∑ q' ∈ S, g q' p = g q p := fun p q hq hp =>
    Finset.sum_eq_single_of_mem q hq fun q' hq' hne => hdisj q hq q' hq' hne.symm p hp
  have hsum1 : ∀ p, 0 ≤ ∑ q ∈ S, g q p ∧ ∑ q ∈ S, g q p ≤ 1 := by
    intro p
    refine ⟨Finset.sum_nonneg fun q _ => hg0 q p, ?_⟩
    by_cases h : ∃ q ∈ S, g q p ≠ 0
    · obtain ⟨q, hq, hp⟩ := h
      rw [hsum p q hq hp, hgq]; exact chartBump_le_one _ _ _ _
    · push_neg at h
      rw [Finset.sum_eq_zero h]; exact zero_le_one
  obtain ⟨O, hO⟩ : ∃ O : Set X, O = ⋃ q ∈ S,
      ((𝒜.chart (aq q)).source ∩ 𝒜.chart (aq q) ⁻¹' ball (𝒜.chart (aq q) q) (δ / 2)) := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hO]; exact isOpen_biUnion fun q _ => (𝒜.chart (aq q)).isOpen_inter_preimage isOpen_ball
  have hGO : ∀ p ∈ O, ∑ q ∈ S, g q p = 1 := by
    intro p hp
    rw [hO] at hp
    obtain ⟨q, hq, hs, hb⟩ := mem_iUnion₂.1 hp
    have h1 : g q p = 1 := by rw [hgq]; exact chartBump_eq_one_of_mem_ball hδ0 hs hb
    rw [hsum p q hq (by rw [h1]; exact one_ne_zero), h1]
  have hKc : IsCompact Oᶜ := hOo.isClosed_compl.isCompact
  have hKS : ∀ q ∈ S, q ∉ Oᶜ := by
    intro q hq h
    apply h; rw [hO]
    exact mem_iUnion₂.2 ⟨q, hq, (haq q hq).1, mem_ball_self (half_pos hδ0)⟩
  obtain ⟨Gf, hGf⟩ : ∃ Gf : X → ℝ, Gf = fun p => 1 - ∑ q ∈ S, g q p := ⟨_, rfl⟩
  have hGc : Continuous Gf := by
    rw [hGf]; exact continuous_const.sub (continuous_finset_sum S fun q hq => hgc q hq)
  have hG01 : ∀ p, |Gf p| ≤ 1 := fun p => by
    rw [hGf]
    show |1 - ∑ q ∈ S, g q p| ≤ 1
    obtain ⟨h0, h1⟩ := hsum1 p
    rw [abs_le]; constructor <;> linarith
  have hGO' : ∀ p ∈ O, Gf p = 0 := fun p hp => by
    rw [hGf]
    show 1 - ∑ q ∈ S, g q p = 0
    rw [hGO p hp, sub_self]
  obtain ⟨Cb, hCb⟩ := hKc.exists_bound_of_continuousOn (hA.continuous_globalize hf').continuousOn
  have hunif := eventually_abs_globalize_sub_lt_of_isCompact hA S (hfn.mono fun n h => h.1) hf'.1 hu hKc hKS 1 one_pos
  have hFev : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous (fun b x => 𝒜.localize Gf b x * f n b x) ∧
      𝒜.IsNormBoundedBy (fun b x => 𝒜.localize Gf b x * f n b x) (|Cb| + 1) := by
    filter_upwards [hfn, hunif] with n h1 h2
    refine ⟨isContinuous_localize_mul hA hGc h1, fun b x hx => ?_⟩
    show ‖Gf ((𝒜.chart b).symm x) * f n b x‖ ≤ |Cb| + 1
    rw [← hA.globalize_chart_symm h1.1 b x hx, Real.norm_eq_abs]
    by_cases hp : (𝒜.chart b).symm x ∈ O
    · rw [hGO' _ hp, zero_mul, abs_zero]; positivity
    · have e1 := h2 _ hp
      have e2 := hCb _ hp
      rw [Real.norm_eq_abs] at e2
      rw [abs_mul]
      have e3 : |𝒜.globalize (f n) ((𝒜.chart b).symm x)| ≤ |Cb| + 1 := by
        have := abs_sub_abs_le_abs_sub (𝒜.globalize (f n) ((𝒜.chart b).symm x)) (𝒜.globalize f' ((𝒜.chart b).symm x))
        have := le_abs_self Cb
        linarith
      calc |Gf ((𝒜.chart b).symm x)| * |𝒜.globalize (f n) ((𝒜.chart b).symm x)| ≤ 1 * (|Cb| + 1) :=
            mul_le_mul (hG01 _) e3 (abs_nonneg _) zero_le_one
        _ = |Cb| + 1 := one_mul _
  have huF : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn
      (fun n => (fun b x => 𝒜.localize Gf b x * f n b x) a) ((fun b x => 𝒜.localize Gf b x * f' b x) a) l K := by
    intro a K hK hKc'
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hu a K hK hKc') ε hε] with n hn x hx
    have := hn x hx
    rw [Real.dist_eq] at this ⊢
    show |𝒜.localize Gf a x * f' a x - 𝒜.localize Gf a x * f n a x| < ε
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hG01 ((𝒜.chart a).symm x))).trans_lt this
  have hIC := (@Fact.out IntegralTendstoOfBoundedConvergence _) r s V X P 𝒜 B M hP hM ι l tn t' S _ _ (|Cb| + 1) ht
    (isContinuous_localize_mul hA hGc hf') hFev huF
  have hnear : ∀ q ∈ S, (∀ᶠ n in (l : Filter ι),
      |(M (tn n)).frameGeometry.integral (fun b x => 𝒜.localize (g q) b x * f n b x) - c q| ≤ 3 * η) ∧
      |(M t').frameGeometry.integral (fun b x => 𝒜.localize (g q) b x * f' b x)| ≤ η := by
    intro q hq
    obtain ⟨hB, hBW, hc, D, hD, hDv⟩ := hδall q hq
    have hann : closedBall (𝒜.chart (aq q) q) δ \ ball (𝒜.chart (aq q) q) (δ / 2) ⊆ 𝒜.chartTargetOver (↑S)ᶜ (aq q) := by
      intro x hx
      refine ⟨hB hx.1, fun hS => ?_⟩
      have hxW : (𝒜.chart (aq q)).symm x ∈ Wq q := hBW ⟨x, hx.1, rfl⟩
      by_cases hqq : (𝒜.chart (aq q)).symm x = q
      · apply hx.2
        have hx' := (𝒜.chart (aq q)).right_inv (hB hx.1)
        rw [hqq] at hx'
        rw [← hx']
        exact mem_ball_self (half_pos hδ0)
      · exact Set.disjoint_left.1 (hWd (Finset.mem_coe.2 hq) hS (Ne.symm hqq)) hxW (hWo _).1
    have hN := abs_integral_bump_mul_volumeDensity_sub_le hM (aq q) (hA.isOpen_chartTarget _) ht (f := fun n => f n (aq q))
      (hfn.mono fun n h => h.2 (aq q)) (hf'.2 (aq q)) hδ0 hB (hu (aq q) _ hann
        ((isCompact_closedBall _ _).diff isOpen_ball)) hη hc hD hDv
    rw [hgq]
    refine ⟨?_, ?_⟩
    · filter_upwards [hN.1, hfn] with n h1 h2
      rw [integral_localize_chartBump_mul hA (hG _) (aq q) hδ0 hB h2]; exact h1
    · rw [integral_localize_chartBump_mul hA (hG _) (aq q) hδ0 hB hf']; exact hN.2
  have hdec : ∀ (t : ℝ) (h : 𝒜.LocalFamily ℝ), 𝒜.IsContinuous h → (M t).frameGeometry.integral h =
      (M t).frameGeometry.integral (fun b x => 𝒜.localize Gf b x * h b x) +
        ∑ q ∈ S, (M t).frameGeometry.integral (fun b x => 𝒜.localize (g q) b x * h b x) := by
    intro t h hh
    rw [← (hG t).integral_finset_sum S (fun q hq => isContinuous_localize_mul hA (hgc q hq) hh),
      ← (hG t).integral_add (isContinuous_localize_mul hA hGc hh) (isContinuous_sum S fun q hq => isContinuous_localize_mul hA (hgc q hq) hh)]
    refine (hG t).integral_congr fun b x _ => ?_
    show h b x = Gf ((𝒜.chart b).symm x) * h b x + ∑ q ∈ S, g q ((𝒜.chart b).symm x) * h b x
    rw [← Finset.sum_mul, hGf]
    show h b x = (1 - ∑ q ∈ S, g q ((𝒜.chart b).symm x)) * h b x + (∑ q ∈ S, g q ((𝒜.chart b).symm x)) * h b x
    ring
  have hnev : ∀ᶠ n in (l : Filter ι), ∀ q ∈ S,
      |(M (tn n)).frameGeometry.integral (fun b x => 𝒜.localize (g q) b x * f n b x) - c q| ≤ 3 * η :=
    (Filter.eventually_all_finset S).2 fun q hq => (hnear q hq).1
  filter_upwards [hfn, (Metric.tendsto_nhds.1 hIC) η hη, hnev] with n hn h1 h2
  rw [Real.dist_eq] at h1
  exact abs_sub_sum_sub_le_of_decomposition S (hdec _ _ hn) (hdec _ _ hf') h1.le h2 fun q hq => (hnear q hq).2

end BumpLocalizedIntegral
end MonopoleEquations
