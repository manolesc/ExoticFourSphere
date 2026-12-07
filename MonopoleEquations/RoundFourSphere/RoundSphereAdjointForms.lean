import MonopoleEquations.RoundFourSphere.RoundSphereIntegration
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RoundSphereClutching
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {T : InversionChartPair X} {v : TwoChartConnection r s}

theorem hasOrthogonalAssociatedCocycles_trivial (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P T.toFiniteAtlas) : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial T.toFiniteAtlas ℝ) :=
  (@Fact.out HasAssociatedBundleCocycles _) (TransitionCocycle.trivial T.toFiniteAtlas ℝ) hP

theorem isOrthogonalCocycle_cotangentTensorCocycle (hP : P.IsQuaternionicUnitary) (S : RoundClutchedBundle v P T) : (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).IsOrthogonalCocycle :=
  ((@Fact.out HasSmoothSectionCalculus _) S.metric.frameGeometry S.bundle.adjointCocycle S.bundle.adjointCocycle).cotangentTensor_isOrthogonalCocycle (hasOrthogonalAssociatedCocycles_trivial hP S.bundle).adjointCocycle_isOrthogonalCocycle

theorem cotangentTensorCocycle_originChart_infinityChart (S : RoundClutchedBundle v P T) (y : RealFourSpace) :
    (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle) T.originChartIndex T.infinityChartIndex y = pullbackTensorMap (SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y) (InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y)) := by
  show pullbackTensorMap (SpinGaugeMonoid.frameChange (S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex) y) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex) y)) = _
  rw [bundle_liftedTransition_eq_clutchingTransition S]; rfl

theorem mem_smoothSections_iff_isAdjointOneForm (hP : P.IsQuaternionicUnitary) (S : RoundClutchedBundle v P T)
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y)
    (u : T.toFiniteAtlas.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))) : u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections ↔
      v.IsAdjointOneForm (fun y => (roundConformalFactor y)⁻¹ • u T.originChartIndex y) fun y => (roundConformalFactor y)⁻¹ • u T.infinityChartIndex y := by
  rw [mem_smoothSections_iff T (isOrthogonalCocycle_cotangentTensorCocycle hP S)]
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨contDiff_inv_roundConformalFactor.smul h0, contDiff_inv_roundConformalFactor.smul h1, fun y hy => ?_⟩
    show (roundConformalFactor y)⁻¹ • u T.originChartIndex y = ‖y‖⁻¹ ^ 0 •
      pullbackTensorMap (fderiv ℝ quaternionNegInv y) (InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y)) ((roundConformalFactor (quaternionNegInv y))⁻¹ • u T.infinityChartIndex (quaternionNegInv y))
    rw [pow_zero, one_smul, h y hy, cotangentTensorCocycle_originChart_infinityChart S, inv_roundConformalFactor_smul_cotangentTensorMap_frameChange hO hy]
  · rintro ⟨h0, h1, h⟩
    have e : ∀ a, u a = fun y => roundConformalFactor y • ((roundConformalFactor y)⁻¹ • u a y) := fun a => funext fun y => by
      rw [smul_smul, mul_inv_cancel₀ (roundConformalFactor_ne_zero y), one_smul]
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rw [e]; exact contDiff_roundConformalFactor.smul h0
    · rw [e]; exact contDiff_roundConformalFactor.smul h1
    · have h' := h y hy
      simp only [pow_zero, one_smul] at h'
      rw [← inv_roundConformalFactor_smul_cotangentTensorMap_frameChange hO hy, ← cotangentTensorCocycle_originChart_infinityChart S] at h'
      exact smul_right_injective _ (inv_ne_zero (roundConformalFactor_ne_zero y)) h'

theorem selfDualFieldStrength_stereographicSphere_smul (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) (y : RealFourSpace) :
    selfDualFieldStrength Frame.stereographicSphere (fun z => roundConformalFactor z • A z) y = roundConformalFactor y ^ 2 • selfDualFieldStrength Frame.flat A y := by
  show selfDualComponents _ (fieldStrength (Frame.flat.conformalRescale roundConformalFactor) (fun z => roundConformalFactor z • A z) y) = roundConformalFactor y ^ 2 • selfDualComponents _ (fieldStrength Frame.flat A y)
  rw [gaugeConformalChange.fieldStrength_conformalRescale (Frame.isSmoothOn_flat isOpen_univ) contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) y
    trivial (hA.differentiable (by simp) y), map_smul]

theorem roundPotentials_addRoundOneForm_and_iff (hP : P.IsQuaternionicUnitary) (hv : v.IsSmoothAntiSelfDual) (S : RoundClutchedBundle v P T)
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y)
    (u : T.toFiniteAtlas.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hu : u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections) :
    (∀ a : Fin 2, (v.addRoundOneForm u).roundPotentials a = v.roundPotentials a + u a) ∧
      ((v.addRoundOneForm u).IsSmoothAntiSelfDual ↔ ∀ y, selfDualFieldStrength Frame.stereographicSphere (v.roundPotentials 0 + u T.originChartIndex) y = 0) := by
  obtain ⟨h0, h1, h01⟩ := (mem_smoothSections_iff T (isOrthogonalCocycle_cotangentTensorCocycle hP S) u).1 hu
  have hrA : ∀ a : Fin 2, (v.addRoundOneForm u).roundPotentials a = v.roundPotentials a + u a := by
    intro a
    fin_cases a <;> funext y <;>
      simp [TwoChartConnection.roundPotentials, TwoChartConnection.addRoundOneForm, smul_add, smul_smul, mul_inv_cancel₀ (roundConformalFactor_ne_zero y)]
  refine ⟨hrA, ?_⟩
  have hsm0 : ContDiff ℝ ∞ (v.addRoundOneForm u).potential := hv.contDiff_potential.add (contDiff_inv_roundConformalFactor.smul h0)
  have hsm1 : ContDiff ℝ ∞ (v.addRoundOneForm u).potentialAtInfinity := hv.contDiff_potentialAtInfinity.add (contDiff_inv_roundConformalFactor.smul h1)
  have hF : ∀ y, selfDualFieldStrength Frame.stereographicSphere (v.roundPotentials 0 + u T.originChartIndex) y = roundConformalFactor y ^ 2 • selfDualFieldStrength Frame.flat (v.addRoundOneForm u).potential y := by
    intro y
    rw [← selfDualFieldStrength_stereographicSphere_smul _ hsm0 y, ← hrA 0]
    rfl
  constructor
  · intro h y
    rw [hF, h.selfDualFieldStrength_eq_zero y, smul_zero]
  · intro h
    refine ⟨hv.isClutchingMap, hsm0, hsm1, fun y hy => ?_, fun y => ?_⟩
    · show v.potential y + (roundConformalFactor y)⁻¹ • u T.originChartIndex y = gaugeTransform Frame.flat v.clutchingMap
        (pullbackPotential (fun z => v.potentialAtInfinity z + (roundConformalFactor z)⁻¹ • u T.infinityChartIndex z) quaternionNegInv (fderiv ℝ quaternionNegInv)) y
      rw [gaugeTransform_pullbackPotential_add (B := fun z => (roundConformalFactor z)⁻¹ • u T.infinityChartIndex z), ← hv.potential_eq_gaugeTransform_pullback_of_ne_zero y hy]
      show v.potential y + (roundConformalFactor y)⁻¹ • u T.originChartIndex y = v.potential y +
        pullbackTensorMap (fderiv ℝ quaternionNegInv y) (InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y)) ((roundConformalFactor (quaternionNegInv y))⁻¹ • u T.infinityChartIndex (quaternionNegInv y))
      rw [← inv_roundConformalFactor_smul_cotangentTensorMap_frameChange hO hy, h01 y hy, cotangentTensorCocycle_originChart_infinityChart S]
    · have := h y
      rw [hF] at this
      exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (roundConformalFactor_ne_zero y))

theorem exists_mem_smoothSections_addRoundOneForm_eq (hP : P.IsQuaternionicUnitary) (hv : v.IsSmoothAntiSelfDual) (S : RoundClutchedBundle v P T)
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y)
    (v' : TwoChartConnection r s) (hv' : v'.IsSmoothAntiSelfDual) (hg : v'.clutchingMap = v.clutchingMap) :
    ∃ u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections, v.addRoundOneForm u = v' := by
  have hMA := (@Fact.out HasSmoothOperations _) S.metric 0 hP
  have hs := hMA.isSmoothSection_sub_of_isConnection (isConnection_roundPotentials hP S hO v hv rfl) (isConnection_roundPotentials hP S hO v' hv' hg)
  refine ⟨fun a x => v'.roundPotentials a x - v.roundPotentials a x, ⟨hs, fun a x hx => ?_⟩, ?_⟩
  · rw [chartTarget_eq_univ] at hx; exact absurd trivial hx
  · obtain ⟨g', A0', A1'⟩ := v'
    simp only at hg
    simp only [TwoChartConnection.addRoundOneForm, TwoChartConnection.mk.injEq]
    refine ⟨hg.symm, funext fun y => ?_, funext fun y => ?_⟩ <;>
      simp [TwoChartConnection.roundPotentials, ← smul_sub, smul_smul, inv_mul_cancel₀ (roundConformalFactor_ne_zero y)]

theorem iso_of_isGauge (S : RoundClutchedBundle v P T) (g : T.toFiniteAtlas.LocalFamily (GaugeAmbientAlgebra r s)) (v' v'' : TwoChartConnection r s)
    (hG : S.bundle.IsGaugeTransformation g) (hg1 : g T.infinityChartIndex 0 = 1) (h' : v'.clutchingMap = v.clutchingMap) (h'' : v''.clutchingMap = v.clutchingMap)
    (hA : ∀ a, v''.roundPotentials a = gaugeTransform Frame.stereographicSphere (g a) (v'.roundPotentials a)) : v'.BasedIsomorphism v'' (g T.originChartIndex) (g T.infinityChartIndex) := by
  have hU : ∀ a, IsSmoothUnitaryOn (g a) univ := fun a => ⟨by have := hG.smooth a; rwa [chartTarget_eq_univ] at this,
    fun x _ => hG.mem_unitary a x (by rw [chartTarget_eq_univ]; trivial)⟩
  refine ⟨hU T.originChartIndex, hU T.infinityChartIndex, hg1, fun y hy => ?_, funext fun y => ?_, funext fun y => ?_⟩
  · have := hG.mul_gaugePart_eq T.originChartIndex T.infinityChartIndex y (by rw [overlap_origin_infinity_eq_compl_zero]; exact hy)
    rw [bundle_liftedTransition_eq_clutchingTransition S, transition_origin_infinity_apply T hy] at this
    rw [h', h'']
    exact this
  · have := congrFun (hA T.originChartIndex) y
    change roundConformalFactor y • v''.potential y = gaugeTransform (Frame.flat.conformalRescale roundConformalFactor) (g T.originChartIndex) (fun z => roundConformalFactor z • v'.potential z) y at this
    rw [gaugeTransform_conformalRescale_flat] at this
    exact smul_right_injective _ (roundConformalFactor_ne_zero y) this
  · have := congrFun (hA T.infinityChartIndex) y
    change roundConformalFactor y • v''.potentialAtInfinity y = gaugeTransform (Frame.flat.conformalRescale roundConformalFactor) (g T.infinityChartIndex) (fun z => roundConformalFactor z • v'.potentialAtInfinity z) y at this
    rw [gaugeTransform_conformalRescale_flat] at this
    exact smul_right_injective _ (roundConformalFactor_ne_zero y) this
end

end RoundSphereClutching
end MonopoleEquations
