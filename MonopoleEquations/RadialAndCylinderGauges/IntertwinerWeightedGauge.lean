import MonopoleEquations.RadialAndCylinderGauges.IntertwiningCoefficientDecayAwayFromOrigin
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace IntertwiningCoefficient
open PlanarFieldEquations

theorem exists_weightedL2Bound_sub_one_of_gaugeAction [Fact AwayFromOriginCalculus] [Fact BasePointOrbitFree] [Fact ActionKernelProperties] [Fact WeightedVariationCharacterization] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {y : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} {g : ℂ → AmbientAlgebra} (hc : WeightedConfiguration τ y c) (hc' : WeightedConfiguration τ y c') (hg : IsSmoothUnitaryGauge puncturedPlane g)
    (hcc : ∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) (hlim : Tendsto g (cocompact ℂ) (𝓝 1)) :
    ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C fun z => g z - 1 := by
  obtain ⟨hcs, -, hcf, -, -, -, hct, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  obtain ⟨hc's, -, hc'f, -, -, -, hc't, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c' hc'
  obtain ⟨h1G, -, hG, -⟩ := (Fact.out : ActionKernelProperties)
  obtain ⟨C0, hC0⟩ := (Fact.out : BasePointOrbitFree)
  set K := max C0 0 with hK
  set P : ℂ → FieldSpace × FieldSpace := fun z => (c z - hyperbolicProductSeed z, c' z - hyperbolicProductSeed z) with hPdef
  have h1s : ContDiffOn ℝ ∞ (fun z => c z - hyperbolicProductSeed z) puncturedPlane := hcs.sub contDiff_hyperbolicProductSeed.contDiffOn
  have h2s : ContDiffOn ℝ ∞ (fun z => c' z - hyperbolicProductSeed z) puncturedPlane := hc's.sub contDiff_hyperbolicProductSeed.contDiffOn
  have hl := (ContinuousLinearMap.inl ℝ FieldSpace FieldSpace).contDiff.comp_contDiffOn h1s
  have hr := (ContinuousLinearMap.inr ℝ FieldSpace FieldSpace).contDiff.comp_contDiffOn h2s
  have hPf : AllDerivsWeightedL2AwayFromOrigin P := allDerivsWeightedL2AwayFromOrigin_congr_of_eqOn (hl.add hr) (allDerivsWeightedL2AwayFromOrigin_add hl (allDerivsWeightedL2AwayFromOrigin_clm_apply h1s hcf _) hr (allDerivsWeightedL2AwayFromOrigin_clm_apply h2s hc'f _))
    (fun z _ => by simp [hPdef])
  obtain ⟨CP, hCP⟩ := hPf 0
  have hP : Tendsto P (cocompact ℂ) (𝓝 0) := hct.prodMk_nhds hc't
  have t1 : ∀ᶠ z in cocompact ℂ, ‖g z - 1‖ < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds (by norm_num))
  have t2' : Tendsto (fun z => K * (2 * ‖P z‖)) (cocompact ℂ) (𝓝 (K * (2 * ‖(0 : FieldSpace × FieldSpace)‖))) :=
    (hP.norm.const_mul 2).const_mul K
  rw [norm_zero, mul_zero, mul_zero] at t2'
  have t2 : ∀ᶠ z in cocompact ℂ, K * (2 * ‖P z‖) < 1 := t2'.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨R, hR⟩ := exists_forall_le_norm_of_eventually_cocompact (t1.and t2)
  refine ((Fact.out : AwayFromOriginCalculus) AmbientAlgebra (FieldSpace × FieldSpace) AmbientAlgebra).2.2.1 (fun z => g z - 1) P (2 * K) (max R 1)
    (hg.contDiffOn.continuousOn.sub continuousOn_const) (h1s.continuousOn.prodMk h2s.continuousOn) ⟨CP, hCP⟩
    (fun z hz => ?_)
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hz0 : z ∈ puncturedPlane := fun h => by
    rw [Set.mem_singleton_iff] at h; rw [h, norm_zero] at hz1; norm_num at hz1
  obtain ⟨hA, hB⟩ := hR z (le_trans (le_max_left _ _) hz)
  obtain ⟨γ, hγu, hγa, hγb⟩ := hC0 (g z) (hg.mem_unitary z hz0)
  have hsnd : (c' z).snd = bifundamentalDoubletFirstRep.groupAction (g z) (c z).snd := by rw [hcc z hz0]; rfl
  have hx : ‖bifundamentalDoubletFirstRep.groupAction (g z) basePointSpinor - basePointSpinor‖ ≤ 2 * ‖P z‖ := by
    have e : bifundamentalDoubletFirstRep.groupAction (g z) basePointSpinor - basePointSpinor = bifundamentalDoubletFirstRep.groupAction (g z) (basePointSpinor - (c z).snd) + ((c' z).snd - basePointSpinor) := by
      rw [map_sub, hsnd]; abel
    have n1 : ‖basePointSpinor - (c z).snd‖ ≤ ‖P z‖ := by
      rw [norm_sub_rev]
      exact (WithLp.norm_snd_le (x := c z - hyperbolicProductSeed z)).trans (norm_fst_le (P z))
    have n2 : ‖(c' z).snd - basePointSpinor‖ ≤ ‖P z‖ :=
      (WithLp.norm_snd_le (x := c' z - hyperbolicProductSeed z)).trans (norm_snd_le (P z))
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_groupAction_of_mem_unitary (hg.mem_unitary z hz0)]
    linarith
  have hgγ : ‖g z - γ‖ ≤ K * (2 * ‖P z‖) :=
    hγb.trans (mul_le_mul (le_max_left _ _) hx (norm_nonneg _) (le_max_right _ _))
  have hγ1 : γ = 1 := by
    refine ((hG γ ⟨hγu, hγa⟩).2.2.2.1 1 h1G).2 ?_
    have : ‖γ - 1‖ ≤ ‖g z - γ‖ + ‖g z - 1‖ := by
      calc ‖γ - 1‖ = ‖(g z - 1) - (g z - γ)‖ := by congr 1; abel
        _ ≤ ‖g z - 1‖ + ‖g z - γ‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  rw [hγ1] at hgγ
  show ‖g z - 1‖ ≤ 2 * K * ‖P z‖
  linarith

end IntertwiningCoefficient
open PlanarFieldEquations IntertwiningCoefficient

theorem intertwinerIsWeightedGauge [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact LinearFirstOrderSystemExtension] [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] [Fact BasePointOrbitFree]
    [Fact ActionKernelProperties] : IntertwinerIsWeightedGauge := by
  intro τ hτ y c c' g hc hc' hg heq hcc hlim
  obtain ⟨hcs, -, -, -, hAf, hHf, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  obtain ⟨hc's, -, -, -, hA'f, hH'f, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c' hc'
  obtain ⟨C, hC⟩ := exists_weightedL2Bound_sub_one_of_gaugeAction hτ hc hc' hg hcc hlim
  have FC := ((Fact.out : AwayFromOriginCalculus) AmbientAlgebra AmbientAlgebra AmbientAlgebra).2.2.2.2 g 1 (intertwiningCoeff (potentialRe (warpedMetric τ) c) (potentialRe (warpedMetric τ) c'))
    (intertwiningCoeff (potentialIm (warpedMetric τ) c) (potentialIm (warpedMetric τ) c')) hg.contDiffOn (contDiffOn_intertwiningCoeff (contDiffOn_potentialRe hτ hcs) (contDiffOn_potentialRe hτ hc's))
    (contDiffOn_intertwiningCoeff (contDiffOn_potentialIm hτ hcs) (contDiffOn_potentialIm hτ hc's)) ⟨1, fun z hz => norm_le_one_of_mem_unitary (hg.mem_unitary z hz)⟩ ⟨C, hC⟩
    (allDerivsWeightedL2AwayFromOrigin_intertwiningCoeff (contDiffOn_potentialRe hτ hcs) (contDiffOn_potentialRe hτ hc's) hAf hA'f) (allDerivsWeightedL2AwayFromOrigin_intertwiningCoeff (contDiffOn_potentialIm hτ hcs) (contDiffOn_potentialIm hτ hc's) hHf hH'f)
    (fun z hz => derivAlong_eq_intertwiningCoeff_of_gaugeAction hτ hg hcs hcc hz)
  exact ⟨⟨hg.contDiffOn, heq, exists_scaledDerivBoundNearOrigin_of_gaugeAction_eq hτ hc hc' hg hcc, FC.2⟩, hg.mem_unitary⟩

instance instFactIntertwinerIsWeightedGauge
    [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact LinearFirstOrderSystemExtension] [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] [Fact BasePointOrbitFree]
    [Fact ActionKernelProperties] : Fact IntertwinerIsWeightedGauge := ⟨intertwinerIsWeightedGauge⟩

end MonopoleEquations
