import MonopoleEquations.NeckSplicingLimits.FarRegionEnergyEstimates
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FarRegionEnergyEstimates

theorem energyConcentratesAwayFromBubbleScales_holds [Fact ChangeChartsPreservesTreeScales] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeEnergyConvergence] [Fact FarChartSingleAtom] [Fact CoordinatePotentialComparison]
    [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact ConnectionContinuousDependence] [Fact CurvatureGaugeCovariant] : EnergyConcentratesAwayFromBubbleScales := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv H l' hl' a y μ y₀
    hy₀ hy hμ hμ0 hfar
  have hll : l' = l := Ultrafilter.eq_of_le hl'
  subst hll
  have hadm : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have CT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l' k z T S g m zv lam gv H
  have hfr : TendstoSmoothLocally (l' : Filter ι) (𝒜.chartTarget a) (frameSeq 𝒟 z a) ((𝒟.metric T.configuration.time).frame a) := CT.2.1 a
  have hAev : ∀ᶠ n in (l' : Filter ι), ContDiffOn ℝ ∞ ((z n).configuration.potential a) (𝒜.chartTarget a) :=
    H.eventually_time_mem_and_isSmoothConfiguration.mono fun n h => h.2.isConnection.smooth _
  have hScl : IsBlowUpSequenceAt (l' : Filter ι) y μ (1, 1) y₀ := ⟨hμ, hμ0, hy, by simp⟩
  have VF := (Fact.out : CoordinatePotentialComparison).2 r s V P 0 hSet.isAdmissible ι l' (𝒜.chartTarget a) (frameSeq 𝒟 z a) ((𝒟.metric T.configuration.time).frame a)
    (potentialSeq z a) y μ (1, 1) y₀ ((𝒟.metric T.configuration.time).frame_isSmoothOn a) hy₀ hfr hAev hScl
  have hxsrc : (𝒜.chart a).symm y₀ ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hy₀
  by_cases hx : (𝒜.chart a).symm y₀ ∈ S
  · classical
    let ch'' : Fin T.numVertices → Fin 𝒜.numCharts := fun v => if T.basePoint v = (𝒜.chart a).symm y₀ then a else T.chartIndex v
    have hch : T.IsChartAssignment ch'' := fun v => ⟨by
        by_cases h : T.basePoint v = (𝒜.chart a).symm y₀
        · simp only [ch'', if_pos h, h]; exact hxsrc
        · simp only [ch'', if_neg h]; exact (H.basePoint_mem_source v).1,
      fun u hu => by
        obtain ⟨-, h1, h2⟩ := H.parent_lt_and_basePoint_eq v u hu
        simp only [ch'', h1, h2]⟩
    have H' := ((Fact.out : ChangeChartsPreservesTreeScales) r s V X P 𝒜 B hB 𝒟 hSet p ι l' k z T S g m zv lam gv H ch'' hch).1
    have CT' := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l' k z (T.changeCharts ch'') S g m _ lam _ H'
    have CE' := (Fact.out : BubbleTreeEnergyConvergence) r s V X P 𝒜 B hB 𝒟 hSet p ι l' k z (T.changeCharts ch'') S g m _ lam _ H'
    obtain ⟨v₀, hv₀r, hv₀x, -⟩ := CT'.2.2.2.2 _ hx
    have hch0 : (T.changeCharts ch'').chartIndex v₀ = a := if_pos hv₀x
    have hbase : (T.changeCharts ch'').chartBasePoint v₀ = y₀ := by
      show 𝒜.chart (ch'' v₀) (T.basePoint v₀) = y₀
      rw [show ch'' v₀ = a from if_pos hv₀x, show T.basePoint v₀ = (𝒜.chart a).symm y₀ from hv₀x]
      exact (𝒜.chart a).right_inv hy₀
    have hShr := VF.1
    rw [← hbase] at hShr
    have hfar' : ∀ v, IsDescendant (T.changeCharts ch'').parent v v₀ → Tendsto (fun n => |Real.log (μ n / lam v n)| +
        ‖y n - T.changeChartsCentre ch'' zv v n‖ / lam v n) l' atTop := by
      intro v hv
      have hpt : T.basePoint v = (𝒜.chart a).symm y₀ := ((CT'.2.2.2.1 v v₀ hv).1).trans hv₀x
      have hchv : ch'' v = a := if_pos hpt
      have hp : T.chartBasePoint v ∈ 𝒜.overlap (T.chartIndex v) a := ⟨(𝒜.chart (T.chartIndex v)).map_source (H.basePoint_mem_source v).1, by
        show (𝒜.chart (T.chartIndex v)).symm (𝒜.chart (T.chartIndex v) (T.basePoint v)) ∈ (𝒜.chart a).source
        rw [(𝒜.chart (T.chartIndex v)).left_inv (H.basePoint_mem_source v).1, hpt]; exact hxsrc⟩
      have hyab : y₀ ∈ 𝒜.overlap a (T.chartIndex v) := ⟨hy₀, by
        show (𝒜.chart a).symm y₀ ∈ (𝒜.chart (T.chartIndex v)).source
        rw [← hpt]; exact (H.basePoint_mem_source v).1⟩
      have hpy : 𝒜.transition (T.chartIndex v) a (T.chartBasePoint v) = y₀ := by
        show 𝒜.chart a ((𝒜.chart (T.chartIndex v)).symm (𝒜.chart (T.chartIndex v) (T.basePoint v))) = y₀
        rw [(𝒜.chart (T.chartIndex v)).left_inv (H.basePoint_mem_source v).1, hpt]; exact (𝒜.chart a).right_inv hy₀
      obtain ⟨K, hK, hKev⟩ := eventually_norm_transition_sub_le_mul 𝒜 hadm a (T.chartIndex v) y₀ _ hyab hp hpy y (zv v) hy (H.isBlowUpSequenceAt v).tendsto_center
      have h0 := hfar v hpt.symm
      have hrez : ∀ n, T.changeChartsCentre ch'' zv v n = 𝒜.transition (T.chartIndex v) a (zv v n) := fun n => by
        simp only [BubbleTree.changeChartsCentre, hchv]
      simp only [hrez]
      refine tendsto_add_atTop_of_le_mul _ _ _ K hK ?_ (fun n => abs_nonneg _)
        (fun n => div_nonneg (norm_nonneg _) ((H.isBlowUpSequenceAt v).scale_pos n).le) h0
      filter_upwards [hKev] with n hn
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hn ((H.isBlowUpSequenceAt v).scale_pos n).le
    obtain ⟨c, w, hcw⟩ := (Fact.out : FarChartSingleAtom) ι (Fin (T.changeCharts ch'').numVertices) l' _ _ _ _ _ _ _ CT'.1 _ _ CE'.1
      v₀ hv₀r y μ _ _ hShr hfar'
    refine ⟨c, w, fun φ hφ hφc => ?_⟩
    have := hcw φ hφ hφc
    simp only [hch0] at this
    exact this
  · have hOopen : IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := hadm.isOpen_chartImage _ S.finite_toSet.isClosed.isOpen_compl a
    have hy₀O : y₀ ∈ 𝒜.chartTargetOver (↑S)ᶜ a := ⟨hy₀, hx⟩
    have hOU : 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a := inter_subset_left
    have he'O : ((𝒟.metric T.configuration.time).frame a).IsSmoothOn (𝒜.chartTargetOver (↑S)ᶜ a) :=
      ⟨hOopen, ((𝒟.metric T.configuration.time).frame_isSmoothOn a).contDiffOn.mono hOU, fun y hy => ((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible y (hOU hy)⟩
    have hfrO := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (𝒜.chartTarget a) _ _).1 l' hfr).2.2.2.2 _ hOU hOopen
    have hcc := (Fact.out : ConnectionContinuousDependence) r s V P 0 hSet.isAdmissible ι l' _ _ _ _ _ he'O hfrO (H.tendstoModGaugeOffFinite.tendsto_potential a)
    have hF := hcc.2.2.2.1
    obtain ⟨ρ₁, hρ₁, C, hC⟩ := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace _ _ _ _).1 l' hF).1 y₀ hy₀O 0
    obtain ⟨ρ₂, hρ₂, hU⟩ := H.tendstoModGaugeOffFinite.eventuallyUnitary a y₀ hy₀O
    obtain ⟨ρ₃, hρ₃, hsub⟩ := Metric.isOpen_iff.1 hOopen y₀ hy₀O
    have hρ : 0 < min (min ρ₁ ρ₂) ρ₃ := lt_min (lt_min hρ₁ hρ₂) hρ₃
    have hbU : ball y₀ (min (min ρ₁ ρ₂) ρ₃) ⊆ 𝒜.chartTarget a :=
      (ball_subset_ball (min_le_right _ _)).trans (hsub.trans hOU)
    have hb1 : ball y₀ (min (min ρ₁ ρ₂) ρ₃) ⊆ ball y₀ ρ₁ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    have hb2 : ball y₀ (min (min ρ₁ ρ₂) ρ₃) ⊆ ball y₀ ρ₂ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨0, 0, fun φ hφ hφc => ?_⟩
    simp only [zero_mul]
    refine tendsto_integral_mul_pow_four_nhds_zero _ μ hμ0 ((‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ * C) ^ 2) φ hφ hφc fun R => ?_
    filter_upwards [VF.2.2.2.1 _ hρ R, hC, hU, hAev] with n hn hCn hUn hAn
    intro u hu
    have hmem := hn.2 hu
    have heS : ((𝒟.metric (z n).time).frame a).IsSmoothOn (ball y₀ (min (min ρ₁ ρ₂) ρ₃)) :=
      ⟨isOpen_ball, ((𝒟.metric (z n).time).frame_isSmoothOn a).contDiffOn.mono hbU,
        fun y hy => ((𝒟.metric (z n).time).frame_isSmoothOn a).isInvertible y (hbU hy)⟩
    have hle := antiSelfDualEnergyDensity_le_gaugeTransform _ _ _ (g n a) heS (hAn.mono hbU)
      ⟨hUn.contDiffOn.mono hb2, fun x hx => hUn.mem_unitary x (hb2 hx)⟩ _ hmem
    refine ⟨by unfold antiSelfDualEnergyDensity; positivity, hle.trans ?_⟩
    have := hCn.2.2 0 le_rfl _ (hb1 hmem)
    rw [norm_iteratedFDeriv_zero] at this
    gcongr

instance instFactBubbleTreeFarRegion
    [Fact ChangeChartsPreservesTreeScales] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeEnergyConvergence] [Fact FarChartSingleAtom] [Fact CoordinatePotentialComparison]
    [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact ConnectionContinuousDependence] [Fact CurvatureGaugeCovariant] : Fact EnergyConcentratesAwayFromBubbleScales := ⟨energyConcentratesAwayFromBubbleScales_holds⟩

end MonopoleEquations
