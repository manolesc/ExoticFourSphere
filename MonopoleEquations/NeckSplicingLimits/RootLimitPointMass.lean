import MonopoleEquations.NeckSplicingLimits.MassConcentrationCriterion
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassConcentration

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨Le, rfl⟩ := hL
  exact (LinearEquiv.isUnit_det' Le.toLinearEquiv).ne_zero

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  unfold Frame.volumeDensity
  exact ((ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn).abs).inv₀
    fun x hx => abs_ne_zero.2 (det_ne_zero_of_isInvertible (he.isInvertible x hx))

theorem antiSelfDualEnergyCoordDensity_nonneg {r s : ℕ} (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyCoordDensity e A x := by
  unfold antiSelfDualEnergyCoordDensity antiSelfDualEnergyDensity Frame.volumeDensity; positivity

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem continuousOn_antiSelfDualEnergyCoordDensity [Fact HasSmoothOperations] (hv : P.IsQuaternionicUnitary) {B' : LiftedPrincipalBundle P 𝒜} (M' : CompatibleMetric B') {A : Fin 𝒜.numCharts → GaugePotential r s}
    (hA : M'.IsConnection A) (a : Fin 𝒜.numCharts) : ContinuousOn (antiSelfDualEnergyCoordDensity (M'.frame a) (A a)) (𝒜.chartTarget a) := by
  have hM := (‹Fact HasSmoothOperations›).out M' (fun _ => 1) hv
  have h := continuousOn_finsetSum Finset.univ fun f _ => (hM.isContinuous_factorNormSq_of_antiSelfDual (hM.isSmoothSection_antiSelfDualFieldStrength hA) f).2 a
  show ContinuousOn (fun x => antiSelfDualEnergyDensity (M'.frame a) (A a) x * (M'.frame a).volumeDensity x) _
  refine (h.congr fun x _ => ?_).mul (continuousOn_volumeDensity (M'.frame_isSmoothOn a))
  simp only [antiSelfDualEnergyDensity, sum_factorNormSq_eq_norm_sq]

open Classical in
theorem exists_closedBall_subset_chartTarget_not_mem (hadm : 𝒜.IsAdmissible) (S : Finset X) {q : X} {a : Fin 𝒜.numCharts} (hqa : q ∈ (𝒜.chart a).source) :
    ∃ r₀ > 0, closedBall (𝒜.chart a q) r₀ ⊆ 𝒜.chartTarget a ∧
      ∀ p ∈ S, p ≠ q → p ∈ (𝒜.chart a).source → 𝒜.chart a p ∉ closedBall (𝒜.chart a q) r₀ := by
  set T : Finset RealFourSpace := (S.filter fun p => p ≠ q ∧ p ∈ (𝒜.chart a).source).image (𝒜.chart a)
  have hx : 𝒜.chart a q ∉ (T : Set RealFourSpace) := by
    intro h
    simp only [T, Finset.coe_image, Finset.coe_filter, mem_image, Set.mem_ofPred_eq] at h
    obtain ⟨p, ⟨-, hpq, hps⟩, he⟩ := h
    exact hpq (by rw [← (𝒜.chart a).left_inv hps, he, (𝒜.chart a).left_inv hqa])
  have hU : 𝒜.chartTarget a ∈ 𝓝 (𝒜.chart a q) := (hadm.isOpen_chartTarget a).mem_nhds ((𝒜.chart a).map_source hqa)
  have hT : (T : Set RealFourSpace)ᶜ ∈ 𝓝 (𝒜.chart a q) := (T.finite_toSet.isClosed).isOpen_compl.mem_nhds hx
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hT)
  refine ⟨ε / 2, by positivity, fun y hy => (hεs (closedBall_subset_ball (by linarith) hy)).1,
    fun p hp hpq hps hpb => ?_⟩
  have := (hεs (closedBall_subset_ball (by linarith) hpb)).2
  apply this
  simp only [T, Finset.coe_image, Finset.coe_filter]
  exact ⟨p, ⟨hp, hpq, hps⟩, rfl⟩

end PointMassConcentration

open PointMassConcentration in
theorem rootLimitAtomConvergence [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp]
    [Fact UniformContDiffBoundClosure] : RootLimitAtomConvergence := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hcfg m hAt q hq a hqa
  classical
  have hadm : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜
  refine ⟨tendstoSmoothLocally_param_of_contDiffOn (hadm.isOpen_chartTarget a) (fun z : ℝ × RealFourSpace => (M z.1).frame a z.2) (hM a) tn t' hR.tendsto_time, ?_⟩
  obtain ⟨r₀, hr₀, hsub, hfar⟩ := exists_closedBall_subset_chartTarget_not_mem hadm S hqa
  refine ⟨tendsto_const_nhds, Eventually.of_forall fun _ => ⟨one_pos, le_rfl⟩, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := Function.ne_iff.1 (hAt.multiplicity_ne_zero q hq)
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hf)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))
  · show MassConcentratesAt _ _ (fun _ => 𝒜.chart a q) (fun _ => 1) _
    refine massConcentratesAt_of_tendsto_integral_mul (u' := antiSelfDualEnergyCoordDensity ((M t').frame a) (c'.potential a)) hr₀ ?_
      ((continuousOn_antiSelfDualEnergyCoordDensity hP _ hR.limit_isConfiguration.isConnection a).mono hsub) ?_
    · filter_upwards [hcfg] with n hn
      exact ⟨(continuousOn_antiSelfDualEnergyCoordDensity hP _ hn.2.isConnection a).mono hsub, fun x _ => antiSelfDualEnergyCoordDensity_nonneg _ _ x⟩
    · intro ρ hρ hρr Ψ hΨ hs
      have hs' : tsupport Ψ ⊆ 𝒜.chartTarget a := hs.trans ((closedBall_subset_closedBall hρr.le).trans hsub)
      have hc : HasCompactSupport Ψ :=
        IsCompact.of_isClosed_subset (isCompact_closedBall _ ρ) (isClosed_tsupport Ψ) hs
      have h1 := tendsto_finsetSum Finset.univ fun f _ => (hAt.tendsto_integral_factorNormSq _ (continuous_chartExtendByZero a hΨ hc hs') f).2
      have hMt := (‹Fact HasSmoothOperations›).out (B'.metric M t') (fun _ => 1) hP
      rw [Finset.sum_add_distrib, sum_integral_chartExtendByZero_mul_factorNormSq hadm _ ((‹Fact IntegralPropertiesHold›).out _) a hΨ hc hs'
        (fun b => antiSelfDualFieldStrength ((M t').frame b) (c'.potential b)) (fun f => hMt.isContinuous_factorNormSq_of_antiSelfDual (hMt.isSmoothSection_antiSelfDualFieldStrength hR.limit_isConfiguration.isConnection) f)] at h1
      have hat : ∑ f, ∑ x ∈ S, 8 * Real.pi ^ 2 * (m x f : ℝ) * chartExtendByZero 𝒜 a Ψ x =
          8 * Real.pi ^ 2 * ((∑ f, m q f : ℕ) : ℝ) * Ψ (𝒜.chart a q) := by
        have hone : ∀ f, ∑ x ∈ S, 8 * Real.pi ^ 2 * (m x f : ℝ) * chartExtendByZero 𝒜 a Ψ x =
            8 * Real.pi ^ 2 * (m q f : ℝ) * Ψ (𝒜.chart a q) := by
          intro f
          rw [Finset.sum_eq_single_of_mem q hq]
          · simp only [chartExtendByZero, if_pos hqa]
          · intro x hx hxq
            have : chartExtendByZero 𝒜 a Ψ x = 0 := by
              unfold chartExtendByZero
              split_ifs with h
              · exact image_eq_zero_of_notMem_tsupport fun h' =>
                  hfar x hx hxq h (closedBall_subset_closedBall hρr.le (hs h'))
              · rfl
            rw [this, mul_zero]
        rw [Finset.sum_congr rfl fun f _ => hone f, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hat] at h1
      refine h1.congr' ?_
      filter_upwards [hcfg] with n hn
      have hMn := (‹Fact HasSmoothOperations›).out ((Bn n).metric M (tn n)) (fun _ => 1) hP
      exact sum_integral_chartExtendByZero_mul_factorNormSq hadm _ ((‹Fact IntegralPropertiesHold›).out _) a hΨ hc hs'
        (fun b => antiSelfDualFieldStrength ((M (tn n)).frame b) ((cn n).potential b)) (fun f => hMn.isContinuous_factorNormSq_of_antiSelfDual (hMn.isSmoothSection_antiSelfDualFieldStrength hn.2.isConnection) f)

instance instFactRootLimitAtomConvergence [Fact AtlasPropertiesHold]
    [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure] :
    Fact RootLimitAtomConvergence := ⟨rootLimitAtomConvergence⟩

end MonopoleEquations
