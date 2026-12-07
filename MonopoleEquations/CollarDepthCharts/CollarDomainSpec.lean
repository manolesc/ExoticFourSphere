import MonopoleEquations.CollarDepthCharts.CollarDomainConditions
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CollarDomainCover

theorem collarDomainSpec_holds [Fact BaseHeightSpec] [Fact DepthCompatibilitySpec] [Fact DeckFoldRelationSpec] [Fact CollarHeightSpec] [Fact DepthFunctionProperties] [Fact TubeDepthProperties]
    [Fact ExtendedCoverCoordsPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] [Fact TubeStripPropertiesHold] [Fact NormalizationPropertiesHold] [Fact ParameterBoundsHold] [Fact CompactPiecesSaturate] : CollarDomainSpec := by
  have hH0 := (Fact.out : BaseHeightSpec)
  have hcompat := (Fact.out : DepthCompatibilitySpec)
  have hRel := (Fact.out : DeckFoldRelationSpec)
  have hDB := (Fact.out : DepthFunctionProperties)
  have hLam := (Fact.out : TubeDepthProperties)
  unfold BaseHeightSpec EventuallyForAllGluings at hH0
  unfold DepthCompatibilitySpec EventuallyForAllGluings at hcompat
  unfold DeckFoldRelationSpec EventuallyForAllGluings at hRel
  unfold CollarDomainSpec EventuallyForAllGluings
  filter_upwards [hH0, hcompat, hRel, hDB, hLam] with c ⟨C0, _, hH0c⟩ ⟨C1, _, hZDc⟩ ⟨C2, _, hRelc⟩ hDBc hLamc
  obtain ⟨hPiece, hs0, hA1, -, -, -, -, -, -, hDD⟩ := hDBc
  refine ⟨1, le_rfl, ?_⟩
  filter_upwards [hH0c, hZDc, hRelc, eventually_sixteenthRoot_bounds (|C0| + |c.lengthOffset| + 2 * |c.initialDepth| + 10),
    eventually_ge_atTop (1000 * c.parameters.neckLength)] with L hH0L hZDL hRelL ⟨hb1, hb2, hb3, hb4⟩ hT
  intro g hgk hgL be hbe X hX
  subst hgL
  have hadm : g.IsAdmissible := ⟨hgk ▸ hPiece, hgk ▸ hT⟩
  have hH0g := hH0L g hgk rfl be hbe
  have hZDg := hZDL g hgk rfl be hbe
  have hRelg := hRelL g hgk rfl be hbe
  have hRX := hRelg.2.2 X hX
  have hPPg := (Fact.out : ParameterBoundsHold) g hadm
  have hc0 : 0 < g.params.cutoffRadius := hPPg.tubeRadius_bounds.2.1
  have hc1 : g.params.cutoffRadius < 1 / 1000 := hPPg.tubeRadius_bounds.2.2.1
  have hs0p : 0 ≤ depthThreshold c.parameters := by
    unfold depthThreshold; rw [← hgk]
    have : 1 ≤ 10 / g.params.cutoffRadius := by rw [le_div_iff₀ hc0]; linarith
    have := Real.log_nonneg this; linarith
  have hs1 : 0 ≤ c.initialDepth := by linarith
  have habs := le_abs_self C0; have habs2 := le_abs_self c.lengthOffset; have habs3 := le_abs_self c.initialDepth
  have habs4 := abs_nonneg C0; have habs5 := abs_nonneg c.lengthOffset; have habsDepth := abs_nonneg c.initialDepth
  have hHH := (Fact.out : CollarHeightSpec) c g.depth hA1 (by linarith)
  obtain ⟨-, hHHf, hHHm⟩ := hHH
  have DH : CollarDomainConditions c g be X C0 :=
    { thousand_le_depth := hb4
      sixteenthRoot_depth_pos := hb3
      add_two_sixteenthRoot_le_depth_div := by linarith
      isAdaptedExtendedCollar := hX
      collarHeight_neg := fun h => (hHHf h).2.1
      strictMono_collarHeight := hHHm
      abs_collarHeight_half_invTubeRadius_lt := (hHHf (1 / 2)).2.2.1 (by norm_num [abs_of_pos])
      depth_div_le_sub_collarHeight := fun h hh => (hHHf h).2.2.2.2 hh
      neg_le_of_mem_cuspComplement := fun z hz => ((hH0g.2.2.2 z hz).2.2.2.1)
      isOpen_chartDomain := hZDg.1
      expChart_mem_extendedCoverDomain := hZDg.2.1
      depth_eq_of_hasExtendedCoverCoords := hZDg.2.2
      eventually_forall_lt_radius_of_rel := hRX.2.2
      exists_angleShift_eq_of_isDeckOrFoldRelated := hRX.2.1 }
  have CH : CoverConditions c g be X :=
    { params_eq := hgk
      thousand_le_depth := hb4
      sixteenthRoot_pos := hb3
      initialDepth_nonneg := hs1
      two_mul_initialDepth_add_three_le := by linarith
      sixteenthRoot_le_depth := by linarith
      initialDepth_add_one_le_depth := by linarith
      extendedCoverCoordsProperties := (Fact.out : ExtendedCoverCoordsPropertiesHold) g hadm
      mem_middleDomain_iff := (Fact.out : MemMiddleDomainIffTubeCoords) g hadm
      stripProperties := (Fact.out : TubeStripPropertiesHold) g hadm
      normProperties := (Fact.out : NormalizationPropertiesHold) g hadm
      cutoffProfileProperties := hPPg
      middlePieceAwayFromCorners_subset := ((Fact.out : CompactPiecesSaturate) g hadm).1 (.middle, true) |>.2
      depth_spec := hLamc
      mem_tubeDomain_of_mem_deepLocus := fun D p hp => ((hDD D).2.1 p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])).1
      depth_horizontal_eq_logConformalFactor := hZDg.2.2
      strictMono_heightProfile := by rw [hX.1]; exact hHHm
      foldRelated_collarChart := fun y hy => (hRX.1 y hy).2.2.2.2 }
  exact ⟨isOpen_domainAwayFromTube DH, innerRegion_subset_domainAwayFromTube DH, exists_coverCoords_depth_sum_gt DH, exists_coverCoords_not_mem_modelFrameRegion DH, collarChart_mem_domainAwayFromTube_of_lt DH, logConformalFactor_lt_or_lt_of_mem_modelFrameRegion DH, mem_modelFrameRegion_or_exists_relAfterWalls CH⟩

instance instFactCollarDomainSpec
    [Fact BaseHeightSpec] [Fact DepthCompatibilitySpec] [Fact DeckFoldRelationSpec] [Fact CollarHeightSpec] [Fact DepthFunctionProperties] [Fact TubeDepthProperties]
    [Fact ExtendedCoverCoordsPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] [Fact TubeStripPropertiesHold] [Fact NormalizationPropertiesHold] [Fact ParameterBoundsHold] [Fact CompactPiecesSaturate] : Fact CollarDomainSpec :=
  ⟨collarDomainSpec_holds⟩

end MonopoleEquations.BubbleGluing
