import MonopoleEquations.RadialAndCylinderGauges.ParallelSpinorUniqueness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace ParallelSpinorGauge
open PlanarFieldEquations

private theorem continuousSMul_fieldStrength : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul

attribute [local instance] continuousSMul_fieldStrength

theorem zero_isEquivariant (z : ℂ) : ((0 : ℂ → BoundedPolynomialMap) z).IsEquivariant := by
  intro g _
  funext d
  ext v
  simp [BoundedPolynomialMap.conjugate]

theorem tendsto_exp_ofReal_atTop_cocompact : Tendsto (fun x : ℝ => Complex.exp x) atTop (Filter.cocompact ℂ) :=
  tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (by
    simpa [dist_zero_right, Complex.norm_exp_ofReal] using Real.tendsto_exp_atTop)

theorem parallelSpinorGaugeToSeed_of_chartProperties [Fact ExistsRadialGaugeOnPlane] [Fact CylinderCoverProperties] [Fact EquationsChartCompatibility] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas] [Fact WeightedVariationCharacterization]
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FreeActionNearOrbit] [Fact ActionKernelProperties] [Fact CylinderChartProperties] : ParallelSpinorGaugeToSeed := by
  intro t₀ t' h0 h1 y c hc hdef
  have hτ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hcs, -, -, -, -, -, hlim, -⟩ := ((Fact.out : WeightedVariationCharacterization) 1 hτ).2.2 y c hc
  have CZ := (Fact.out : CylinderCoverProperties).2.1 c
  have hC : ContDiff ℝ ∞ (toCylinderFrame c) := CZ.2.2.2.2.1 hcs
  have hphZ : ∀ w, spinorPlaneFrame (toCylinderFrame c) w = spinorField c (Complex.exp w) := CZ.2.1
  have hdC : ∀ w, planarDefectDensity t₀ t' (cylinderMetric 1) (toCylinderFrame c) w = 0 := by
    intro w
    have := (((Fact.out : EquationsChartCompatibility) t₀ t' 0 c c hcs hcs zero_isEquivariant).2.1 1 hτ w).2.2.2.1
    rw [this, warpedMetric_one_eq_hyperbolicPlaneProductMetric]; exact hdef _ (Complex.exp_ne_zero w)
  obtain ⟨hAc, hBc⟩ := contDiff_potentialRe_and_potentialIm hC
  obtain ⟨g, hg, -, hrad⟩ := (Fact.out : ExistsRadialGaugeOnPlane) _ _ hAc hBc
  have GF := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 1) Set.univ cylinderMetric_one_isSmoothPositiveOn_univ g hg (toCylinderFrame c) hC.contDiffOn
  have hc₁s : ContDiff ℝ ∞ (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) := contDiffOn_univ.1 GF.1
  have hd₁ : ∀ w, planarDefectDensity t₀ t' (cylinderMetric 1) (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) w = 0 := fun w => by
    rw [(GF.2.2.2 w trivial).2.2.2.2.2.2.2.2.2.1 t₀ t']; exact hdC w
  have hr₁ : ∀ z : ℂ, z.re • potentialRe (cylinderMetric 1) (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) z +
      z.im • potentialIm (cylinderMetric 1) (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) z = 0 := fun z => by
    obtain ⟨eA, eB, -⟩ := GF.2.2.2 z trivial
    rw [eA, eB]; exact hrad z
  have hconst := spinorPlaneFrame_eq_spinorPlaneFrame_zero_of_radialGauge h0 h1 hc₁s hd₁ hr₁
  have hZ1 : ∀ w, spinorPlaneFrame (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) w = bifundamentalDoubletFirstRep.groupAction (g w) (spinorField c (Complex.exp w)) := fun w => by
    rw [← hphZ]
    exact (groupAction_quaternionMul _ _ _).symm
  have hlimph : Tendsto (fun x : ℝ => spinorField c (Complex.exp x) - basePointSpinor) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (c (Complex.exp x) - hyperbolicProductSeed (Complex.exp x))) atTop
        (𝓝 (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace 0)) :=
      ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.tendsto 0).comp (hlim.comp tendsto_exp_ofReal_atTop_cocompact)
    rw [map_zero] at h2
    refine h2.congr fun x => ?_
    rw [map_sub]; rfl
  have hcont : Continuous fun h : GaugeAmbientAlgebra 2 2 => bifundamentalDoubletFirstRep.groupAction h basePointSpinor :=
    bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.continuous.clm_apply continuous_const
  have hK : IsCompact ((fun h : GaugeAmbientAlgebra 2 2 => bifundamentalDoubletFirstRep.groupAction h basePointSpinor) '' (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2))) :=
    isCompact_coe_unitary.image hcont
  have hmem : spinorPlaneFrame (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) 0 ∈
      closure ((fun h : GaugeAmbientAlgebra 2 2 => bifundamentalDoubletFirstRep.groupAction h basePointSpinor) '' (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2))) := by
    refine mem_closure_of_tendsto (f := fun x : ℝ => bifundamentalDoubletFirstRep.groupAction (g x) basePointSpinor) (b := atTop) ?_
      (Eventually.of_forall fun x => ⟨g x, hg.mem_unitary _ trivial, rfl⟩)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ x : ℝ, ‖bifundamentalDoubletFirstRep.groupAction (g x) basePointSpinor - spinorPlaneFrame (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) 0‖ =
        ‖spinorField c (Complex.exp x) - basePointSpinor‖ := fun x => by
      rw [← hconst x, hZ1, ← map_sub, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hg.mem_unitary _ trivial), norm_sub_rev]
    simp only [e]
    simpa using hlimph.norm
  rw [hK.isClosed.closure_eq] at hmem
  obtain ⟨g0, hg0, hg0e⟩ := hmem
  let k : ℂ → GaugeAmbientAlgebra 2 2 := fun w => star g0 * g w
  have hk : IsSmoothUnitaryGauge Set.univ k :=
    ⟨contDiffOn_const.mul hg.contDiffOn, fun w _ => mul_mem (Unitary.star_mem hg0) (hg.mem_unitary w trivial)⟩
  refine ⟨k, hk, ?_⟩
  have GK := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 1) Set.univ cylinderMetric_one_isSmoothPositiveOn_univ k hk (toCylinderFrame c) hC.contDiffOn
  have hSs : ContDiffOn ℝ ∞ hyperbolicProductSeed puncturedPlane := (Fact.out : SeedReferenceProperties).1.contDiffOn
  have CS := (Fact.out : CylinderCoverProperties).2.1 hyperbolicProductSeed
  refine eq_of_defectDensity_eq_zero_of_spinorPlaneFrame_eq h0 h1 (CS.2.2.2.2.1 hSs) (contDiffOn_univ.1 GK.1) ?_ ?_ ?_ ?_
  · intro w
    have := (((Fact.out : EquationsChartCompatibility) t₀ t' 0 hyperbolicProductSeed hyperbolicProductSeed hSs hSs zero_isEquivariant).2.1 1 hτ w).2.2.2.1
    rw [this, warpedMetric_one_eq_hyperbolicPlaneProductMetric]
    exact ((Fact.out : SeedReferenceProperties).2.2.2.2.1 t₀ t' _).2.1
  · intro w
    rw [(GK.2.2.2 w trivial).2.2.2.2.2.2.2.2.2.1 t₀ t']; exact hdC w
  · intro w; rw [CS.2.1 w]; rfl
  · intro w
    have e1 : spinorPlaneFrame (planarGaugeAction (cylinderMetric 1) k (toCylinderFrame c)) w = bifundamentalDoubletFirstRep.groupAction (star g0) (spinorPlaneFrame (planarGaugeAction (cylinderMetric 1) g (toCylinderFrame c)) w) := by
      simp only [spinorPlaneFrame]
      rw [groupAction_quaternionMul]
      congr 1
      show bifundamentalDoubletFirstRep.groupAction (star g0 * g w) _ = bifundamentalDoubletFirstRep.groupAction (star g0) (bifundamentalDoubletFirstRep.groupAction (g w) _)
      rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl
    rw [e1, hconst w, ← hg0e, ← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self hg0]; rfl

end ParallelSpinorGauge

theorem parallelSpinorGaugeToSeed_holds [Fact ExistsRadialGaugeOnPlane] [Fact CylinderCoverProperties] [Fact EquationsChartCompatibility] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas]
    [Fact WeightedVariationCharacterization] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FreeActionNearOrbit] [Fact ActionKernelProperties] [Fact CylinderChartProperties] : ParallelSpinorGaugeToSeed :=
  ParallelSpinorGauge.parallelSpinorGaugeToSeed_of_chartProperties

instance instFactEndParametrization
    [Fact ExistsRadialGaugeOnPlane] [Fact CylinderCoverProperties] [Fact EquationsChartCompatibility] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas]
    [Fact WeightedVariationCharacterization] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FreeActionNearOrbit] [Fact ActionKernelProperties] [Fact CylinderChartProperties] : Fact ParallelSpinorGaugeToSeed :=
  ⟨parallelSpinorGaugeToSeed_holds⟩

end MonopoleEquations
