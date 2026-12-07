import MonopoleEquations.ConnectionsAndCurvature.MomentMapSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations.SmoothSectionOperators
open MonopoleEquations

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem isSmoothSection_zerothOrderDeformation (hP : P.IsQuaternionicUnitary) (hG : GaugeConnectionIdentities) (hS : PrincipalSymbolEquivariance) (t : GaugeFactor r s → ℝ) {Φ u}
    (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) (hu : ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle).IsSmoothSection u) :
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).IsSmoothSection fun a x => P.zerothOrderDeformation t (Φ a x) (u a x) := by
  have hb := hG.isParallelBilinear_maps (P := P) Frame.flat Set.univ 0 hP
  obtain ⟨β1, hβ1, -⟩ := hb.2.2.1 t
  obtain ⟨β0, hβ0, -⟩ := hb.2.2.2.1
  obtain ⟨β2, hβ2, -⟩ := hb.2.2.2.2.2
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · have hsnd : ContDiffOn ℝ ∞ (fun x => (u a x).snd) (𝒜.chartTarget a) :=
      (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn (hu.1 a)
    have hfst : ContDiffOn ℝ ∞ (fun x => (u a x).fst) (𝒜.chartTarget a) :=
      (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn (hu.1 a)
    have h := contDiffOn_orthogonalSum_mk (contDiffOn_orthogonalSum_mk (contDiffOn_bilinear_apply β0 (hΦ.1 a) hsnd).neg
      ((contDiffOn_bilinear_apply β1 (hΦ.1 a) hsnd).const_smul (-(2 : ℝ)))) (contDiffOn_bilinear_apply β2 hfst (hΦ.1 a))
    simp only [hβ0, hβ1, hβ2] at h
    exact h
  · show P.zerothOrderDeformation t (Φ a x) (u a x) = _
    rw [hΦ.2 a b x hx, hu.2 a b x hx]
    exact hS.zerothOrderDeformation_equivariant t (Φ b (𝒜.transition a b x)) (u b (𝒜.transition a b x)).fst (u b (𝒜.transition a b x)).snd hP
      (B.liftedTransition_mem_unitary a b x hx)

theorem isSmoothSection_deformationOperator (hP : P.IsQuaternionicUnitary) (hCo : HasSmoothSectionCalculus) (hB : HasAssociatedBundleCocycles) (hH : HasEquivariantBundleMaps) (hC : HasMetricConnectionCalculus)
    (hG : GaugeConnectionIdentities) (hT : ConnectionTransitionCovariance) (hS : PrincipalSymbolEquivariance) (t : GaugeFactor r s → ℝ) {c : Configuration 𝒜 r s V} {u}
    (hc : M.IsSmoothConfiguration c) (hu : ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle).IsSmoothSection u) :
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).IsSmoothSection fun a =>
      P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (u a) := by
  have hb := hB (B := B) B.adjointCocycle hP
  have hH' := hH M B.adjointCocycle hP hb.adjointCocycle_isOrthogonalCocycle
  have cA := (hC M.frameGeometry).2.2 B.adjointCocycle _ B.adjointCocycle (fun a => MonopoleEquations.adjointConnection (c.potential a)) hb.adjointCocycle_isOrthogonalCocycle
    (isMetricConnection_adjointConnection M hP hG hT hc.isConnection)
  have hvT : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsOrthogonalCocycle := (hCo M.frameGeometry B.adjointCocycle B.adjointCocycle).cotangentTensor_isOrthogonalCocycle hb.adjointCocycle_isOrthogonalCocycle
  have cT := (hC M.frameGeometry).2.2 (B.adjointCocycle.cotangentTensor M.frameGeometry) _ (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) 0 hvT cA.cotangentTensor_isMetricConnection
  have hfst := (hCo M.frameGeometry ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle) (B.adjointCocycle.cotangentTensor M.frameGeometry)).isSmoothSection_map
    (hCo M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).hom_orthogonalSumFst hu
  have hsnd := (hCo M.frameGeometry ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle) B.positiveActionCocycle).isSmoothSection_map
    (hCo M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).hom_orthogonalSumSnd hu
  have h1 := cT.isSmoothSection_firstOrderOperator hH'.codiffSelfDualSymbol_isConstantBundleMap hfst
  have h2 := isSmoothSection_chiralOperator M hP hB hH hC hG hT hc.isConnection hsnd
  have h3 := (hCo M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.negativeActionCocycle).isSmoothSection_pair h1 h2
  have h4 := isSmoothSection_zerothOrderDeformation M hP hG hS t hc.isSmoothSection hu
  exact (hCo M.frameGeometry ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle)
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle)).isSmoothSection_add h3 h4

theorem isSolution_congr (hAt : 𝒜.IsAdmissible) (hCo : HasSmoothSectionCalculus) {t : GaugeFactor r s → ℝ} {η η' c c'}
    (h : M.IsSolution t η c) (hη : 𝒜.EqOnTargets η' η) (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) :
    M.IsSolution t η' c' where
  isSmoothConfiguration := ⟨isConnection_congr M hAt h.isSmoothConfiguration.isConnection hA, (hCo M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_congr h.isSmoothConfiguration.isSmoothSection hΦ⟩
  isSolutionOn a :=
    { contDiffOn_potential := (h.isSolutionOn a).contDiffOn_potential.congr (hA a)
      contDiffOn_section := (h.isSolutionOn a).contDiffOn_section.congr (hΦ a)
      curvatureResidual_eq := fun x hx => by
        have hAe : c'.potential a =ᶠ[𝓝 x] c.potential a :=
          Filter.eventuallyEq_of_mem ((hAt.isOpen_chartTarget a).mem_nhds hx) (hA a)
        rw [hη a hx, ← (h.isSolutionOn a).curvatureResidual_eq x hx]
        simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength_congr_of_eventuallyEq hAe, hΦ a hx]
      chiralOperator_eq_zero := fun x hx => by
        have hΦe : c'.matterField a =ᶠ[𝓝 x] c.matterField a :=
          Filter.eventuallyEq_of_mem ((hAt.isOpen_chartTarget a).mem_nhds hx) (hΦ a)
        rw [← (h.isSolutionOn a).chiralOperator_eq_zero x hx]
        exact chiralOperator_congr (hA a hx) hΦe }

end MonopoleEquations.SmoothSectionOperators
