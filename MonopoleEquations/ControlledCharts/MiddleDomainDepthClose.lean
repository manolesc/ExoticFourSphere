import MonopoleEquations.ControlledCharts.ScaledLogNormRadiusSectorBounds
open scoped Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.GluingDepthEstimates

theorem memMiddleDomainOfDepthClose [Fact TubeDepthEstimate] [Fact HeightOverBoundaryEstimate] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] :
    MemMiddleDomainOfDepthClose := by
  have hN := (Fact.out : TubeDepthEstimate); have hH := (Fact.out : HeightOverBoundaryEstimate)
  have hD := (Fact.out : DepthFunctionProperties); have hLa := (Fact.out : TubeDepthProperties)
  unfold MemMiddleDomainOfDepthClose
  filter_upwards [hN, hH, hD, hLa] with c hNc hHc hDc hLc
  obtain ⟨CN, hCN⟩ := hNc
  obtain ⟨CH, hCH⟩ := hHc
  filter_upwards [hCH, eventually_ge_atTop (10 ^ 7 * (c.lengthOffset + c.initialDepth + max CN 0 + max CH 0 + 1)),
    eventually_ge_atTop (1000 * c.parameters.neckLength)] with L hHL hL hLT
  intro g hk hgL u hu hS u' hu' hcl
  subst hgL
  obtain ⟨hPK, hs1, hA, -, -, -, -, -, -, hDB⟩ := hDc
  have hadm : g.IsAdmissible := ⟨hk ▸ hPK, by rw [hk]; exact hLT⟩
  have hPP := (Fact.out : ParameterBoundsHold) g hadm
  have hNr := (Fact.out : NormalizationPropertiesHold) g hadm
  obtain ⟨-, hc0, hc1, -⟩ := hPP.tubeRadius_bounds
  rw [hk] at hc0 hc1
  have hs0 : 0 ≤ depthThreshold c.parameters := by
    unfold depthThreshold
    have : 1 ≤ 10 / c.parameters.cutoffRadius := by rw [le_div_iff₀ hc0]; linarith
    linarith [Real.log_nonneg this]
  have H : GluingHypotheses c g (max CN 0) (max CH 0) :=
    { params_eq := hk
      tubeErrorConst_nonneg := le_max_right _ _
      heightBound_nonneg := le_max_right _ _
      depthThreshold_nonneg := hs0
      two_mul_depthThreshold_add_two_le_initialDepth := hs1
      one_le_lengthOffset := hA
      cutoffRadius_lt_one := by linarith
      sum_constants_le_depth := hL
      depth_nonneg := fun D u hu => ((hLc D).1 u hu).2.1
      exists_mem_deepLocus_of_le_depth := fun D u hu => ((hLc D).1 u hu).2.2.1
      exists_mem_tubeDomain_of_depth_ne_zero := fun D u hu h => by
        obtain ⟨p, hp, ht, -⟩ := ((hLc D).1 u hu).2.2.2 h
        exact ⟨p, hp, ht⟩
      depth_tubeChart_eq_tubeLogWeight_of_mem_deepLocus := fun D p hp => ⟨((hLc D).2.1 p hp).1, ((hLc D).2.1 p hp).2.1⟩
      mem_tubeDomain_of_mem_deepLocus := fun D p hp => ((hDB D).2.1 p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])).1
      endDepth_le_two_of_depthThreshold_le := fun D w j j' hj h => (hDB D).2.2.2.2.1 w j j' hj h
      abs_depth_tubeChart_sub_max_le := fun D p hp => ⟨(hCN D p hp).1.trans (le_max_left _ _),
        fun j => ((hCN D p hp).2 j).trans (le_max_left _ _)⟩
      heightOverBoundary_close := fun D p hp => (hHL g hk rfl D p hp).trans (le_max_left _ _)
      exists_fromNormalized_eq := fun D p hp => hNr.exists_fromNormalized_eq D p (by rw [hk]; exact hp)
      tubeOverlapsAtCorners := hPK.tubeOverlapsAtCorners }
  exact ⟨hu', fun D p' hp' ht => H.neg_one_lt_scaledLogNorm_of_tubeChart_eq hu hS hu' hcl D p' hp' ht,
    fun i κ hI => H.lt_scaledLogNormRadius_of_inSector hu hS hu' hcl i κ hI⟩

instance instFactMemMiddleDomainOfDepthClose
    [Fact TubeDepthEstimate] [Fact HeightOverBoundaryEstimate] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] :
    Fact MemMiddleDomainOfDepthClose := ⟨memMiddleDomainOfDepthClose⟩

end MonopoleEquations.BubbleGluing
