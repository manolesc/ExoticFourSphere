import MonopoleEquations.RoundFourSphere.CurvatureLinearQuadraticParts
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualCurvatureExpansion
open ConnectionSectionTopology

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : InversionChartPair X} {r s : ℕ} {v : TwoChartConnection r s}

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem stereographicSphere_eq_conformalRescale_flat : Frame.stereographicSphere = Frame.flat.conformalRescale roundConformalFactor := rfl

theorem antiSelfDualCurvatureFamily_originChart [Fact GaugeConformalChange] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) (y : RealFourSpace) :
    antiSelfDualCurvatureFamily Γ u.1 T.originChartIndex y = roundConformalFactor y ^ 2 • antiSelfDualFieldStrength Frame.flat (Γ.connectionOfSection u).potential y := by
  have he : Γ.bundleData.metric.frame T.originChartIndex = Frame.stereographicSphere := Γ.bundleData.frame_eq_stereographicSphere _
  have hA : (fun y => v.roundPotentials T.originChartIndex y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 T.originChartIndex y)) =
      fun y => roundConformalFactor y • (Γ.connectionOfSection u).potential y := by
    funext y
    show roundConformalFactor y • v.potential y + (u.1 T.originChartIndex y).fst = roundConformalFactor y • (v.potential y + (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst)
    rw [smul_add, smul_smul, mul_inv_cancel₀ (roundConformalFactor_pos y).ne', one_smul]
  show antiSelfDualFieldStrength (Γ.bundleData.metric.frame T.originChartIndex) (fun y => v.roundPotentials T.originChartIndex y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 T.originChartIndex y)) y = _
  rw [hA, he, stereographicSphere_eq_conformalRescale_flat]
  have h := (Fact.out : GaugeConformalChange).fieldStrength_conformalRescale (e := Frame.flat) (U := univ) (φ := roundConformalFactor) (A := (Γ.connectionOfSection u).potential)
    flat_isSmoothOn_univ contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) y (mem_univ y)
    ((contDiff_connectionOfSection_potential hv Γ u).contDiffAt.differentiableAt (by simp))
  simp only [antiSelfDualFieldStrength, h, map_smul]

set_option maxHeartbeats 1600000 in
theorem exists_contDiff_antiSelfDualCurvatureMap [Fact ClutchedBundleFlatCorrespondence] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles]
    [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties] [Fact GaugeConformalChange]
    (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) :
    (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).IsOrthogonalCocycle ∧
    ∃ (σ : InnerProductScale (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).smoothSections) (Fm : Γ.ConfigCompletion → σ.CompletedLevel 7), IsEquivalentToCoordinateNorm σ ∧ ContDiff ℝ ∞ Fm ∧
      ∀ u, ∃ f, Fm (Γ.toConfigCompletion u) = σ.toCompletedLevel 7 f ∧ ∀ y, f.1 T.originChartIndex y = roundConformalFactor y ^ 2 • antiSelfDualFieldStrength Frame.flat (Γ.connectionOfSection u).potential y := by
  have hκ' : (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).IsOrthogonalCocycle := by
    have h := (@Fact.out HasAssociatedBundleCocycles _) (B := Γ.bundleData.bundle) Γ.bundleData.bundle.adjointCocycle (zeroRepresentation_valid r s)
    exact h.antiSelfDualCocycle_isOrthogonalCocycle h.adjointCocycle_isOrthogonalCocycle
  refine ⟨hκ', ?_⟩
  have hκX := configCocycle_valid Γ
  obtain ⟨σ, hσ, -⟩ := ((Fact.out : ExistsCoordinateScale) X T.toFiniteAtlas _ _ hκ').1 Γ.bundleData.metric.frameGeometry
  have hMk' := (Fact.out : LocalOperatorsExist) X T.toFiniteAtlas _ _ hκ' _ _ hκ'
  have hU : ∀ a : Fin T.toFiniteAtlas.numCharts, ∀ x : RealFourSpace, x ∈ T.toFiniteAtlas.chartTarget a := fun a x => by
    rw [show T.toFiniteAtlas.chartTarget a = univ from T.chart_target_eq_univ a]; exact mem_univ x
  choose P hP using fun u : Γ.smoothConfigSections => hMk'.2.1 _ (isSmoothSection_curvatureLinearPart hv Γ u)
  choose Q hQ using fun u w : Γ.smoothConfigSections => hMk'.2.1 _ (isSmoothSection_curvatureQuadraticPolarization hv Γ u w)
  obtain ⟨f0, hf0⟩ := hMk'.2.1 _ (isSmoothSection_antiSelfDualCurvature hv Γ 0)
  have hPv : ∀ u a x, (P u).1 a x = antiSelfDualCovariantDeriv (Γ.bundleData.metric.frame a) (v.roundPotentials a) (fun y => orthogonalSumFst _ ZeroDimensionalInnerProductSpace (u.1 a y)) x :=
    fun u a x => (hP u a (hU a x)).trans (curvatureLinearPart_eq hv Γ u a x)
  have hQv : ∀ u w a x, (Q u w).1 a x = symmetrizedBracketCLM r s ZeroDimensionalInnerProductSpace (u.1 a x) (w.1 a x) :=
    fun u w a x => (hQ u w a (hU a x)).trans (curvatureQuadraticPolarization_eq hv Γ u w a x)
  let Pm : Γ.smoothConfigSections →ₗ[ℝ] (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).smoothSections :=
    { toFun := P
      map_add' := fun u w => hMk'.1 _ _ fun a x _ => by
        rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, hPv, hPv, hPv,
          ← antiSelfDualCovariantDeriv_add (differentiableAt_orthogonalSumFst_section Γ u a x) (differentiableAt_orthogonalSumFst_section Γ w a x)]
        congr 1
      map_smul' := fun c u => hMk'.1 _ _ fun a x _ => by
        rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hPv, hPv, RingHom.id_apply, ← antiSelfDualCovariantDeriv_smul]
        congr 1 }
  let Qm : Γ.smoothConfigSections →ₗ[ℝ] Γ.smoothConfigSections →ₗ[ℝ] (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).smoothSections :=
    LinearMap.mk₂ ℝ Q
      (fun u u' w => hMk'.1 _ _ fun a x _ => by
        simp only [Submodule.coe_add, Pi.add_apply, hQv, map_add, add_apply])
      (fun c u w => hMk'.1 _ _ fun a x _ => by
        simp only [Submodule.coe_smul, Pi.smul_apply, hQv, map_smul, smul_apply])
      (fun u w w' => hMk'.1 _ _ fun a x _ => by
        simp only [Submodule.coe_add, Pi.add_apply, hQv, map_add])
      (fun c u w => hMk'.1 _ _ fun a x _ => by
        simp only [Submodule.coe_smul, Pi.smul_apply, hQv, map_smul])
  have hDiff : IsFirstOrderDiffOp Pm := ⟨fun a => antiSelfDualDerivFirstOrderCoeff r s ZeroDimensionalInnerProductSpace (Γ.bundleData.metric.frame a), fun a => antiSelfDualDerivZeroOrderCoeff ZeroDimensionalInnerProductSpace (Γ.bundleData.metric.frame a) (v.roundPotentials a),
    fun a => contDiffOn_antiSelfDualDerivFirstOrderCoeff (Γ.bundleData.metric.frame_isSmoothOn a), fun a => contDiffOn_antiSelfDualDerivZeroOrderCoeff (Γ.bundleData.metric.frame_isSmoothOn a) (contDiff_roundPotentials hv a).contDiffOn,
    fun u a x _ => by
      show (P u).1 a x = _
      rw [hPv, antiSelfDualCovariantDeriv_orthogonalSumFst ((contDiff_smoothConfigSections_apply Γ u a).contDiffAt.differentiableAt (by simp))]
      rfl⟩
  have hBil : IsPointwiseBilinear Qm := ⟨fun _ _ => symmetrizedBracketCLM r s ZeroDimensionalInnerProductSpace, fun a => contDiffOn_const, fun u w a x _ => hQv u w a x⟩
  have hco := Γ.isGeodesic.configScale_isEquivalentToCoordinateNorm
  have hPb : Γ.scaledSystem.configScale.IsBoundedLinear σ (7 + 1) 7 Pm :=
    ((Fact.out : CoordinateScaleDifferentialBounds) X T.toFiniteAtlas _ _ hκX _ _ hκ' Γ.scaledSystem.configScale σ hco hσ Pm 7).1 hDiff
  obtain ⟨C, hC⟩ := (((Fact.out : CoordinateScaleBilinearBounds) X T.toFiniteAtlas _ _ hκX _ _ hκX _ _ hκ' Γ.scaledSystem.configScale Γ.scaledSystem.configScale σ hco hco hσ Qm
    hBil) (7 + 1) 7 (by norm_num) (by norm_num)).1
  have hmono : ∀ w, Γ.scaledSystem.configScale.levelNorm 7 w ≤ Γ.scaledSystem.configScale.levelNorm (7 + 1) w := fun w =>
    ((Fact.out : ContinuousExtensionProperties) _ Γ.scaledSystem.configScale _ Γ.scaledSystem.configScale (7 + 1) 7).2.2.2.2.1 w (by norm_num)
  have hQb : Γ.scaledSystem.configScale.IsBoundedBilinear Γ.scaledSystem.configScale σ (7 + 1) (7 + 1) 7 Qm := by
    refine ⟨max C 0, fun u w => (hC u w).trans ?_⟩
    have h0 : 0 ≤ Γ.scaledSystem.configScale.levelNorm (7 + 1) u := Real.sqrt_nonneg _
    have h1 : 0 ≤ Γ.scaledSystem.configScale.levelNorm 7 w := Real.sqrt_nonneg _
    calc C * Γ.scaledSystem.configScale.levelNorm (7 + 1) u * Γ.scaledSystem.configScale.levelNorm 7 w
        ≤ max C 0 * Γ.scaledSystem.configScale.levelNorm (7 + 1) u * Γ.scaledSystem.configScale.levelNorm 7 w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h0) h1
      _ ≤ max C 0 * Γ.scaledSystem.configScale.levelNorm (7 + 1) u * Γ.scaledSystem.configScale.levelNorm (7 + 1) w :=
          mul_le_mul_of_nonneg_left (hmono w) (mul_nonneg (le_max_right _ _) h0)
  refine ⟨σ, fun x => σ.toCompletedLevel 7 f0 + Γ.scaledSystem.configScale.continuousExtension σ (7 + 1) 7 Pm x +
    Γ.scaledSystem.configScale.bilinearExtension Γ.scaledSystem.configScale σ (7 + 1) (7 + 1) 7 Qm x x, hσ, ?_, fun u => ⟨f0 + Pm u + Qm u u, ?_, fun y => ?_⟩⟩
  · exact (contDiff_const.add (ContinuousLinearMap.contDiff _)).add
      ((ContinuousLinearMap.contDiff _).clm_apply contDiff_id)
  · have e1 := ((Fact.out : ContinuousExtensionProperties) _ Γ.scaledSystem.configScale _ σ (7 + 1) 7).2.2.2.2.2.2.2.1 Pm hPb u
    have e2 := (((Fact.out : ContinuousExtensionProperties) _ Γ.scaledSystem.configScale _ Γ.scaledSystem.configScale (7 + 1) (7 + 1)).2.2.2.2.2.2.2.2.2.2.2 _ σ 7).2.1
      Qm hQb u u
    show σ.toCompletedLevel 7 f0 + Γ.scaledSystem.configScale.continuousExtension σ (7 + 1) 7 Pm (Γ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) +
      Γ.scaledSystem.configScale.bilinearExtension Γ.scaledSystem.configScale σ (7 + 1) (7 + 1) 7 Qm (Γ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) (Γ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = _
    rw [e1, e2, map_add, map_add]
  · have hq := curvatureQuadraticPart_eq hv Γ u T.originChartIndex y
    have h0 := hf0 T.originChartIndex (hU T.originChartIndex y)
    have hp := hP u T.originChartIndex (hU T.originChartIndex y)
    rw [Submodule.coe_zero] at h0
    rw [← antiSelfDualCurvatureFamily_originChart hv Γ u y]
    show f0.1 T.originChartIndex y + (P u).1 T.originChartIndex y + (Q u u).1 T.originChartIndex y = _
    rw [h0, hp, hQv, symmetrizedBracketCLM_self, ← orthogonalSumFst_apply, ← hq]
    simp only [curvatureQuadraticPart]
    abel

end
end AntiSelfDualCurvatureExpansion

open AntiSelfDualCurvatureExpansion in
theorem antiSelfDualCurvatureMapSmooth_holds [Fact ClutchedBundleFlatCorrespondence] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles]
    [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties] [Fact GaugeConformalChange] : AntiSelfDualCurvatureMapSmooth := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ
  exact exists_contDiff_antiSelfDualCurvatureMap hv Γ

instance instFactGaugeSystemIdentities
    [Fact ClutchedBundleFlatCorrespondence] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles]
    [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties] [Fact GaugeConformalChange] :
    Fact AntiSelfDualCurvatureMapSmooth := ⟨antiSelfDualCurvatureMapSmooth_holds⟩

end MonopoleEquations
