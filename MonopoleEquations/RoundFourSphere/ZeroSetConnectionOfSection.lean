import MonopoleEquations.RoundFourSphere.StereographicFlatConnection
open scoped Topology ContDiff Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualZeroSet

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : InversionChartPair X} {r s : ℕ} {v : TwoChartConnection r s}

theorem chartTarget_eq_univ (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) : T.toFiniteAtlas.chartTarget a = univ := T.chart_target_eq_univ a

theorem mem_overlap_infinity_origin_iff_ne_zero (T : InversionChartPair X) (x : RealFourSpace) : x ∈ T.toFiniteAtlas.overlap T.infinityChartIndex T.originChartIndex ↔ x ≠ 0 := by
  show x ∈ (T.chart 1).target ∩ (T.chart 1).symm ⁻¹' (T.chart 0).source ↔ _
  rw [T.chart_target_eq_univ]; simp [T.symm_mem_source_iff_ne_zero 1 0 (by decide)]

theorem configurationFibre_ext_of_fst_eq (p q : ConfigurationFibre r s ZeroDimensionalInnerProductSpace) (h : p.fst = q.fst) : p = q := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; congr 1; exact Prod.ext h (Subsingleton.elim _ _)

theorem zeroRepresentation_scaledMomentMap (t : GaugeFactor r s → ℝ) (x y : ZeroDimensionalInnerProductSpace) : (zeroRepresentation r s).scaledMomentMap t x y = 0 := by
  rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; ext a; simp [QuaternionicRepresentation.scaledMomentMap]

theorem fst_mem_smoothSections (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) :
    (fun a y => (u.1 a y).fst : T.toFiniteAtlas.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))) ∈ (Γ.bundleData.bundle.cotangentTensorCocycle Γ.bundleData.bundle.adjointCocycle).smoothSections := by
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · exact (orthogonalSumFst _ _).contDiff.comp_contDiffOn (u.2.1.1 a)
  · dsimp only; rw [u.2.1.2 a b x hx]; rfl
  · simp [chartTarget_eq_univ] at hx

theorem mk_zero_mem_smoothSections (Γ : AntiSelfDualGaugeSystem v T) (w : T.toFiniteAtlas.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s)))
    (hw : w ∈ (Γ.bundleData.bundle.cotangentTensorCocycle Γ.bundleData.bundle.adjointCocycle).smoothSections) :
    (fun a y => WithLp.toLp 2 (w a y, (0 : ZeroDimensionalInnerProductSpace)) : T.toFiniteAtlas.LocalFamily (ConfigurationFibre r s ZeroDimensionalInnerProductSpace)) ∈ Γ.bundleData.bundle.configCocycle.smoothSections := by
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · exact (orthogonalSumProd (ContinuousLinearMap.id ℝ _) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] ZeroDimensionalInnerProductSpace)).contDiff.comp_contDiffOn
      (hw.1.1 a)
  · apply configurationFibre_ext_of_fst_eq; dsimp only; rw [hw.1.2 a b x hx]; rfl
  · simp [chartTarget_eq_univ] at hx

theorem connectionOfSection_eq_addRoundOneForm (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) : Γ.connectionOfSection u = v.addRoundOneForm (fun a y => (u.1 a y).fst) := rfl

theorem scaledSystem_equation_zero_eq_zero_iff [Fact GeometricSystemCorrespondence] (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) :
    Γ.scaledSystem.equation 0 u = 0 ↔ ∀ a : Fin T.toFiniteAtlas.numCharts, ∀ y, selfDualFieldStrength Frame.stereographicSphere (fun x => v.roundPotentials a x + (u.1 a x).fst) y = 0 := by
  have gd := (Fact.out : GeometricSystemCorrespondence) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic 0
  rw [gd.2.2.2.2.2.1 u]
  have hcfg := gd.1 u
  have hA : ∀ a, (Γ.deformationPath.configuration 0 u.1).potential a = fun x => v.roundPotentials a x + (u.1 a x).fst := fun a => by
    funext x; simp [DeformationPath.configuration, Γ.referencePotential_eq]
  have he : ∀ a, (Γ.deformationPath.metric 0).frame a = Frame.stereographicSphere := fun a => by rw [Γ.metric_eq]; exact Γ.bundleData.frame_eq_stereographicSphere a
  constructor
  · intro h a y
    have := (h.isSolutionOn a).curvatureResidual_eq y (by rw [chartTarget_eq_univ]; trivial)
    rw [QuaternionicRepresentation.curvatureResidual, zeroRepresentation_scaledMomentMap, sub_zero, he, Γ.perturbation_eq_zero, hA] at this
    simpa using this
  · intro h
    refine ⟨hcfg, fun a => ⟨hcfg.isConnection.smooth a, hcfg.isSmoothSection.1 a, fun x _ => ?_, fun x _ => Subsingleton.elim _ _⟩⟩
    rw [QuaternionicRepresentation.curvatureResidual, zeroRepresentation_scaledMomentMap, sub_zero, he, Γ.perturbation_eq_zero, hA]
    simpa using h a x

theorem selfDualFieldStrength_roundPotentials_one_eq_zero [Fact ClutchedBundleFlatCorrespondence] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (v' : TwoChartConnection r s)
    (hv' : v'.IsSmoothAntiSelfDual) (hg : v'.clutchingMap = v.clutchingMap) : ∀ y, selfDualFieldStrength Frame.stereographicSphere (v'.roundPotentials 1) y = 0 := by
  have sd := ((Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) X T v hv).2.2.2 Γ.bundleData
  have hpot := sd.1 v' hv' hg
  have h0 : ∀ y, selfDualFieldStrength Frame.stereographicSphere (v'.roundPotentials 0) y = 0 := fun y => by
    show selfDualFieldStrength Frame.stereographicSphere (fun y => roundConformalFactor y • v'.potential y) y = 0
    rw [selfDualFieldStrength_stereographicSphere_smul _ hv'.contDiff_potential, hv'.selfDualFieldStrength_eq_zero, smul_zero]
  have h1 : ∀ y, y ≠ 0 → selfDualFieldStrength Frame.flat v'.potentialAtInfinity y = 0 := by
    intro y hy
    have hx : y ∈ T.toFiniteAtlas.overlap T.infinityChartIndex T.originChartIndex := (mem_overlap_infinity_origin_iff_ne_zero T y).2 hy
    have htr := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (Γ.bundleData.metric.isTransition T.infinityChartIndex T.originChartIndex) (hpot.smooth T.originChartIndex)
      (fun x hx => hpot.eq_transitionPotential T.infinityChartIndex T.originChartIndex x hx) y hx).2.1
    rw [Γ.bundleData.frame_eq_stereographicSphere, Γ.bundleData.frame_eq_stereographicSphere] at htr
    have h0' : selfDualFieldStrength Frame.stereographicSphere (v'.roundPotentials T.originChartIndex) (T.toFiniteAtlas.transition T.infinityChartIndex T.originChartIndex y) = 0 := h0 _
    rw [h0', map_zero] at htr
    have : selfDualFieldStrength Frame.stereographicSphere (fun y => roundConformalFactor y • v'.potentialAtInfinity y) y = 0 := htr
    rw [selfDualFieldStrength_stereographicSphere_smul _ hv'.contDiff_potentialAtInfinity] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (roundConformalFactor_pos y).ne')
  intro y
  show selfDualFieldStrength Frame.stereographicSphere (fun y => roundConformalFactor y • v'.potentialAtInfinity y) y = 0
  rw [selfDualFieldStrength_stereographicSphere_smul _ hv'.contDiff_potentialAtInfinity]
  by_cases hy : y = 0
  · subst hy; rw [apply_zero_of_continuous_of_eq_zero_of_ne_zero _ (continuous_selfDualFieldStrength_flat _ hv'.contDiff_potentialAtInfinity) h1, smul_zero]
  · rw [h1 y hy, smul_zero]

theorem isSmoothAntiSelfDual_connectionOfSection_iff [Fact ClutchedBundleFlatCorrespondence] [Fact GeometricSystemCorrespondence] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] (hv : v.IsSmoothAntiSelfDual)
    (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) : (Γ.connectionOfSection u).IsSmoothAntiSelfDual ↔ Γ.scaledSystem.equation 0 u = 0 := by
  have sd := ((Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) X T v hv).2.2.2 Γ.bundleData
  have hadd := sd.2.2.2.2.2.2.1 _ (fst_mem_smoothSections Γ u)
  rw [scaledSystem_equation_zero_eq_zero_iff, connectionOfSection_eq_addRoundOneForm]
  constructor
  · intro h
    have key : ∀ a : Fin 2, ∀ y, selfDualFieldStrength Frame.stereographicSphere (fun x => v.roundPotentials a x + (u.1 a x).fst) y = 0 := by
      rw [Fin.forall_fin_two]
      refine ⟨hadd.2.1 h, fun y => ?_⟩
      have h1 := selfDualFieldStrength_roundPotentials_one_eq_zero hv Γ _ h rfl y
      convert h1 using 2
      exact (hadd.1 1).symm
    exact key
  · intro h; exact hadd.2.2 (h T.originChartIndex)

theorem connectionOfSection_injective (Γ : AntiSelfDualGaugeSystem v T) (u u' : Γ.smoothConfigSections) (h : Γ.connectionOfSection u = Γ.connectionOfSection u') : u = u' := by
  rw [connectionOfSection_eq_addRoundOneForm, connectionOfSection_eq_addRoundOneForm] at h
  have h0 := congrArg TwoChartConnection.potential h
  have h1 := congrArg TwoChartConnection.potentialAtInfinity h
  simp only [TwoChartConnection.addRoundOneForm] at h0 h1
  have key : ∀ a : Fin 2, ∀ y, (u.1 a y).fst = (u'.1 a y).fst := by
    rw [Fin.forall_fin_two]
    constructor
    · intro y
      have := congrFun h0 y
      rw [add_right_inj] at this
      exact smul_right_injective _ (inv_ne_zero (roundConformalFactor_pos y).ne') this
    · intro y
      have := congrFun h1 y
      rw [add_right_inj] at this
      exact smul_right_injective _ (inv_ne_zero (roundConformalFactor_pos y).ne') this
  apply Subtype.ext; funext a y; exact configurationFibre_ext_of_fst_eq _ _ (key a y)

end AntiSelfDualZeroSet
end MonopoleEquations
