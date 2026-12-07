import MonopoleEquations.SectionSpacesAndFibreAlgebras.VolumeRatioBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace VolumeRatio

theorem exists_volumeRatio_smul_isSmoothZerothOrderPath [Fact LocalOperatorsExist] [Fact ContDiffFamilyDifferentialOperator] [Fact CoordinateScaleDifferentialBounds] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact LocalIsometryNaturality]
    [Fact AtlasPropertiesHold] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) : ∃ w : ℝ → κ.smoothSections →ₗ[ℝ] κ.smoothSections,
    (∀ t ψ a, ∀ x ∈ 𝒜.chartTarget a, (w t ψ).1 a x = (((𝒟.metric t).frame a).volumeDensity x / ((𝒟.metric 0).frame a).volumeDensity x) • ψ.1 a x) ∧
    ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → σ.IsSmoothZerothOrderPath σ w ∧ (ZerothInnerEqIntegral (𝒟.metric 0).frameGeometry σ → ∀ t,
      (∀ ψ ψ', σ.innerForm 0 (w t ψ) ψ' = (𝒟.metric t).l2Inner ψ.1 ψ'.1) ∧ ∃ c > 0, ∀ ψ, c * σ.innerForm 0 ψ ψ ≤ σ.innerForm 0 (w t ψ) ψ) := by
  have hcoc : TransitionCocycle.SmoothSectionCalculus (𝒟.metric 0).frameGeometry κ κ := (Fact.out (p := HasSmoothSectionCalculus)) (𝒟.metric 0).frameGeometry κ κ
  have hmk := (Fact.out (p := LocalOperatorsExist)) X 𝒜 W κ hκ W κ hκ
  have hex : ∀ t, ∃ T : κ.smoothSections →ₗ[ℝ] κ.smoothSections, ∀ u, 𝒜.EqOnTargets (T u).1 (fun a x => volumeRatio 𝒟 t a x • u.1 a x) :=
    fun t => hmk.2.2.1 (fun u a x => volumeRatio 𝒟 t a x • u a x)
      (fun u => hcoc.isSmoothSection_smul (isCompatible_volumeRatio 𝒟 t) (isSmooth_volumeRatio 𝒟 t) u.2.1)
      (fun u v a x _ => by simp [smul_add])
      (fun c u a x _ => by simp only [Submodule.coe_smul, Pi.smul_apply]; exact smul_comm _ _ _)
  choose w hw using hex
  have hw' : ∀ t ψ a, ∀ x ∈ 𝒜.chartTarget a, (w t ψ).1 a x = volumeRatio 𝒟 t a x • ψ.1 a x :=
    fun t ψ a x hx => hw t ψ a hx
  refine ⟨w, hw', fun σ hσ => ⟨fun k => ⟨fun t => ?_, ?_⟩, fun hL2 t => ?_⟩⟩
  · exact ((Fact.out (p := CoordinateScaleDifferentialBounds)) X 𝒜 W κ hκ W κ hκ σ σ hσ hσ (w t) k).2.1
      ⟨fun a x => volumeRatio 𝒟 t a x • ContinuousLinearMap.id ℝ W,
        fun a => (isSmooth_volumeRatio 𝒟 t a).smul contDiffOn_const, fun u a x hx => by simp [hw' t u a x hx]⟩
  · exact ((Fact.out (p := ContDiffFamilyDifferentialOperator)) X 𝒜 W κ hκ W κ hκ σ σ hσ hσ w (fun _ _ _ => 0)
      (fun t a x => volumeRatio 𝒟 t a x • ContinuousLinearMap.id ℝ W) (fun _ => contDiffOn_const)
      (fun a => (contDiffOn_volumeRatio 𝒟 a).smul contDiffOn_const)
      (fun t u a x hx => by simp [firstOrderOp, hw' t u a x hx]) k).2 (fun _ => rfl)
  · have hM := (Fact.out (p := IntegralPropertiesHold)) (𝒟.metric 0).frameGeometry
    have hinner : ∀ ψ ψ' : κ.smoothSections, 𝒜.IsContinuous (fun a x => ⟪ψ.1 a x, ψ'.1 a x⟫) :=
      fun ψ ψ' => (hcoc.isSmooth_inner hκ ψ.2.1 ψ'.2.1).1
    have hip : ∀ ψ ψ' : κ.smoothSections, σ.innerForm 0 (w t ψ) ψ' =
        (𝒟.metric 0).frameGeometry.integral (fun a x => volumeRatio 𝒟 t a x * ⟪ψ.1 a x, ψ'.1 a x⟫) := by
      intro ψ ψ'
      rw [hL2]
      exact hM.integral_congr fun a x hx => by
        show ⟪(w t ψ).1 a x, ψ'.1 a x⟫ = _
        rw [hw' t ψ a x hx, real_inner_smul_left]
    refine ⟨fun ψ ψ' => by rw [hip, integral_volumeRatio_mul 𝒟 t (hinner ψ ψ')]; rfl, ?_⟩
    obtain ⟨c, hc, hcle⟩ := exists_pos_le_volumeRatio 𝒟 t
    refine ⟨c, hc, fun ψ => ?_⟩
    rw [hip, hL2, ← hM.integral_const_mul]
    exact hM.integral_mono (isContinuous_mul (isContinuous_const c) (hinner ψ ψ)) (isContinuous_mul (isContinuous_volumeRatio 𝒟 t) (hinner ψ ψ))
      fun a x hx => mul_le_mul_of_nonneg_right (hcle a x hx) real_inner_self_nonneg

end VolumeRatio

theorem volumeDensityRatioWeight [Fact LocalOperatorsExist] [Fact ContDiffFamilyDifferentialOperator] [Fact CoordinateScaleDifferentialBounds] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] : VolumeDensityRatioWeight := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P _ B 𝒟 W _ _ _ κ hκ
  exact VolumeRatio.exists_volumeRatio_smul_isSmoothZerothOrderPath 𝒟 κ hκ

instance instFactVolumeRatio
    [Fact LocalOperatorsExist] [Fact ContDiffFamilyDifferentialOperator] [Fact CoordinateScaleDifferentialBounds] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] : Fact VolumeDensityRatioWeight := ⟨volumeDensityRatioWeight⟩

end MonopoleEquations
