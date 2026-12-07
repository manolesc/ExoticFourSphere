import MonopoleEquations.NeckSplicingLimits.TopologicalChargeIntegral
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open TopologicalChargeIntegral in
theorem limitRegularity_holds [Fact TopologicalChargeIndepMetric] [Fact OperatorsTendstoModGauge] [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact IntegralPropertiesHold]
    [Fact HasSmoothOperations] : BaseLimitInRegion := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p b ε c hCh hc ι l z hz
  have hv : P.IsQuaternionicUnitary := hS.isAdmissible
  have hε1 : ε ^ 2 ≤ 1 := by nlinarith [hCh.isAdmissible_and_pos.2.2.1, hCh.isAdmissible_and_pos.2.2.2]
  have hgam : ∀ᶠ n in (l : Filter ι), ‖(z n).spinorParameter‖ ≤ 1 ∧ ‖(z n).curvatureParameter‖ ≤ 1 := by
    filter_upwards [hz] with n h
    exact norm_le_one_of_normSq_le_one 𝒟.metric (z n) (by linarith [h.2.2])
  have hfam : IsBoundedSolutionFamilyOnUnitInterval (l : Filter ι) 𝒟 p b (fun _ => ⟨B, hB⟩) z := by
    filter_upwards [hz, hgam] with n h hγ
    obtain ⟨hphi, -, -, hcurv⟩ := hCh.bounds_of_memThickenedRegion _ _ h.1 h.2.1
    exact ⟨h.1.isSolution, h.2.1, hphi, hγ.1, hγ.2, h.1.levelGe, hcurv⟩
  obtain ⟨B', z', S, g, m, hT⟩ := hCh.exists_solutionFamilyLimit ι l (fun _ => ⟨B, hB⟩) z hfam
  obtain ⟨κ₀, hκ₀⟩ := hCh.exists_bound_words
  have hbd : ∀ᶠ n in (l : Filter ι), IsBoundedSolution 𝒟 p (max b κ₀) ⟨B, hB⟩ (z n) := by
    filter_upwards [hz, hgam] with n h hγ
    obtain ⟨hphi, -, -, hcurv⟩ := hCh.bounds_of_memThickenedRegion _ _ h.1 h.2.1
    exact ⟨h.1.isSolution, ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
      fun a x hx => (hphi a x hx).le.trans (le_max_left _ _), hγ.1, hγ.2, h.1.levelGe,
      fun a x hx => (hcurv a x hx).trans (le_max_left _ _),
      fun i w hw a x hx => (hκ₀ _ _ h.1 h.2.1 i w hw a x hx).trans (le_max_right _ _)⟩
  have ht' : z'.time ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hT.tendstoModGauge.tendsto_time (by filter_upwards [hz] with n h; exact h.2.1)
  have hR0 : ∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (z n) := hz.mono fun n h => h.1
  have hCW := (‹Fact TopologicalChargeIndepMetric›).out (B := B) hv
  have key : ∀ f, (B'.metric 𝒟.metric z'.time).topologicalCharge f z'.configuration.potential =
      (𝒟.metric z'.time).topologicalCharge f (𝒟.referencePotential z'.time) + ∑ x ∈ S, (m x f : ℝ) := by
    intro f
    obtain ⟨h1, h2⟩ := hT.energyConcentration.tendsto_integral_factorNormSq (fun _ => 1) continuous_const f
    simp only [FiniteAtlas.localize, Function.comp_apply, one_mul, mul_one] at h1 h2
    have hlim := h1.sub h2
    have hev : ∀ᶠ n in (l : Filter ι), 8 * Real.pi ^ 2 * (𝒟.metric z'.time).topologicalCharge f (𝒟.referencePotential z'.time) =
        (𝒟.metric (z n).time).frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) x)) -
        (𝒟.metric (z n).time).frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) x)) := by
      filter_upwards [hR0] with n h
      have hpot : (𝒟.metric (z n).time).IsConnection (z n).configuration.potential := h.isSolution.isSmoothConfiguration.isConnection
      rw [← topologicalCharge_eq_integral_sub hv _ hpot f, (hCW.1 (𝒟.metric z'.time) (𝒟.metric (z n).time) (𝒟.referencePotential z'.time) (𝒟.isConnection_referencePotential z'.time)).2
        (fun a x hx => hCW.2 𝒟.metric 𝒟.isSmoothFamily_metric z'.time (z n).time a x hx) _ hpot f]
    have hc := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
    have hpot' : (B'.metric 𝒟.metric z'.time).IsConnection z'.configuration.potential := hT.isSolution_limit.isSmoothConfiguration.isConnection
    have hl' : 8 * Real.pi ^ 2 * (B'.metric 𝒟.metric z'.time).topologicalCharge f z'.configuration.potential =
        (𝒟.metric z'.time).frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength ((𝒟.metric z'.time).frame a) (z'.configuration.potential a) x)) -
        (𝒟.metric z'.time).frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength ((𝒟.metric z'.time).frame a) (z'.configuration.potential a) x)) :=
      topologicalCharge_ofSameSpinTransitions_eq hv (𝒟.metric z'.time) B'.2.1 hpot' f
    have hsum : ∑ x ∈ S, 8 * Real.pi ^ 2 * (m x f : ℝ) = 8 * Real.pi ^ 2 * ∑ x ∈ S, (m x f : ℝ) := by
      rw [Finset.mul_sum]
    have hpi : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
    have hl'' : 8 * Real.pi ^ 2 * (B'.metric 𝒟.metric z'.time).topologicalCharge f z'.configuration.potential =
        8 * Real.pi ^ 2 * ((𝒟.metric z'.time).topologicalCharge f (𝒟.referencePotential z'.time) + ∑ x ∈ S, (m x f : ℝ)) := by
      rw [mul_add, ← hsum, hc, hl']
      ring
    exact mul_left_cancel₀ hpi.ne' hl''
  have hlev : TopologicalChargeGE 𝒟 B' z'.time z'.configuration.potential := fun f => by
    rw [key f]
    linarith [Finset.sum_nonneg (fun x (_ : x ∈ S) => Nat.cast_nonneg (α := ℝ) (m x f))]
  refine ⟨max b κ₀, B', z', S, g, m, hbd, hbd, hT, ?_, ht', fun hne => ⟨hlev, ?_⟩⟩
  rotate_left
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨f, hf⟩ := Function.ne_iff.1 (hT.energyConcentration.multiplicity_ne_zero x hx)
    refine ⟨f, ?_⟩
    rw [key f]
    have h1 := Finset.single_le_sum (f := fun x => (m x f : ℝ)) (fun _ _ => Nat.cast_nonneg _) hx
    have h2 : (0 : ℝ) < m x f := Nat.cast_pos.2 (Nat.pos_of_ne_zero hf)
    linarith
  have hev2 : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧
      (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration := by
    filter_upwards [hz] with n h
    exact ⟨⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩, h.1.isSolution.isSmoothConfiguration⟩
  obtain ⟨⟨-, hρSD, -, hρP, -⟩, ⟨-, hκSD, -, hκP, -⟩, ⟨-, -, hgP, -⟩, -⟩ :=
    (‹Fact StandardRepresentationsCompatible›).out r s V X P 𝒜 B (𝒟.metric 0) hv
  obtain ⟨-, ⟨-, hκSD', -, hκP', -⟩, -, -⟩ := (‹Fact StandardRepresentationsCompatible›).out r s V X P 𝒜 B'.1 (B'.metric 𝒟.metric z'.time) hv
  have hSP := (‹Fact ConvergentSectionsCalculus›).out r s V X P 𝒜 B 𝒟.metric hv 𝒟.isSmoothFamily_metric ι l (fun _ => ⟨B, hB⟩)
    (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g hT.tendstoModGauge hev2
  have hOC := (‹Fact OperatorsTendstoModGauge›).out r s V X P 𝒜 B 𝒟.metric hv 𝒟.isSmoothFamily_metric ι l (fun _ => ⟨B, hB⟩)
    (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g hT.tendstoModGauge hev2
  have hΦ : 𝒜.IsNormBoundedBy z'.configuration.matterField b := by
    refine (hSP V P.positiveAction hρP (fun n => (z n).configuration.matterField) z'.configuration.matterField ?_ ?_ ?_).1 b ?_
    · filter_upwards [hR0] with n h
      show (B.associatedCocycle P.positiveAction).IsSmoothSection _
      rw [hκP]; exact h.isSolution.isSmoothConfiguration.isSmoothSection
    · rw [hκP']; exact hT.isSolution_limit.isSmoothConfiguration.isSmoothSection
    · rw [hgP]; exact hT.tendstoModGauge.tendsto_matterField
    · filter_upwards [hz] with n h
      exact fun a x hx => ((hCh.bounds_of_memThickenedRegion _ _ h.1 h.2.1).1 a x hx).le
  have hF : 𝒜.IsNormBoundedBy ((𝒟.metric z'.time).localSelfDualCurvature z'.configuration.potential) b := by
    refine (hSP (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) selfDualTensorAction hρSD _ _ ?_ ?_ hOC.1).1 b ?_
    · filter_upwards [hR0] with n h
      show (B.associatedCocycle selfDualTensorAction).IsSmoothSection _
      rw [hκSD]; exact ((‹Fact HasSmoothOperations›).out (𝒟.metric (z n).time) (fun _ => 1) hv).isSmoothSection_selfDualFieldStrength h.isSolution.isSmoothConfiguration.isConnection
    · rw [hκSD']; exact ((‹Fact HasSmoothOperations›).out (B'.metric 𝒟.metric z'.time) (fun _ => 1) hv).isSmoothSection_selfDualFieldStrength hT.isSolution_limit.isSmoothConfiguration.isConnection
    · filter_upwards [hz] with n h
      exact fun a x hx => (hCh.bounds_of_memThickenedRegion _ _ h.1 h.2.1).2.2.2 a x hx
  obtain ⟨Ω', hΩ', hcl, hmem⟩ := hCh.exists_closed_domain_unitInterval
  refine ⟨hT.isSolution_limit, fun a x hx => (hΦ a x hx).trans_lt (by linarith),
    fun a x hx => (hF a x hx).trans_lt (by linarith),
    lt_of_le_of_lt (le_of_tendsto hT.tendsto_normSq (by filter_upwards [hz] with n h; exact h.2.2)) hc, hlev,
    hΩ' (hcl.mem_of_tendsto (hT.tendstoModGauge.tendsto_time.prodMk_nhds hT.tendsto_blockSqNorms) ?_)⟩
  filter_upwards [hz] with n h
  exact hmem _ _ h.1 h.2.1

instance instFactRegularLimit
    [Fact TopologicalChargeIndepMetric] [Fact OperatorsTendstoModGauge] [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] :
    Fact BaseLimitInRegion := ⟨limitRegularity_holds⟩

end MonopoleEquations
