import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricPathSetting
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningSmoothConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}
  {p : ThickeningChoice 𝒜 r s V} {b ε δ δ' : ℝ} {𝒮 : B.ScaledSystem} {Θ : B.SectionThickening p.numWords} {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections}
  {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace p.extension.numConstraints}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem chartTargetOff_compl_empty (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver (↑(∅ : Finset X))ᶜ a = 𝒜.chartTarget a := by simp [FiniteAtlas.chartTargetOver]
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

section
variable [Fact ScaleConvergenceIffSmoothConvergence] [Fact BundleCocyclesOrthogonal] {ι : Type} {l : Filter ι} {t : ι → ℝ} {t₀ : ℝ}

theorem GeometricPathSetting.tendstoInAllNorms_config_iff (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (u : ι → B.configCocycle.smoothSections) (u₀ : B.configCocycle.smoothSections) :
    𝒮.configScale.TendstoInAllNorms l u u₀ ↔ ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (u n).1 a) (u₀.1 a) :=
  ((Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P C.representation_valid B 𝒟 _ B.configCocycle ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P C.representation_valid B).1
    𝒮.configScale C.isGeometric.configScale_isEquivalentToCoordinateNorm).1 ι l u u₀
theorem GeometricPathSetting.tendstoInAllNorms_equation_iff (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (u : ι → B.equationCocycle.smoothSections) (u₀ : B.equationCocycle.smoothSections) :
    𝒮.equationScale.TendstoInAllNorms l u u₀ ↔ ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (u n).1 a) (u₀.1 a) :=
  ((Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P C.representation_valid B 𝒟 _ B.equationCocycle ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P C.representation_valid B).2.1
    𝒮.equationScale C.isGeometric.equationScale_isEquivalentToCoordinateNorm).1 ι l u u₀
theorem GeometricPathSetting.tendstoInAllNorms_negative_iff [Fact HasAssociatedBundleCocycles] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (u : ι → B.negativeActionCocycle.smoothSections) (u₀ : B.negativeActionCocycle.smoothSections) :
    Θ.sectionScale.TendstoInAllNorms l u u₀ ↔ ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (u n).1 a) (u₀.1 a) :=
  ((Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P C.representation_valid B 𝒟 _ B.negativeActionCocycle (Fact.out (p := HasAssociatedBundleCocycles) B.negativeActionCocycle C.representation_valid).negativeActionCocycle_isOrthogonalCocycle
    Θ.sectionScale C.isGeometricThickening.isEquivalentToCoordinateNorm_sectionScale).1 ι l u u₀
theorem GeometricPathSetting.tendstoSmoothLocally_referencePotential (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (ht : Tendsto t l (𝓝 t₀)) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => 𝒟.referencePotential (t n) a) (𝒟.referencePotential t₀ a) :=
  ((Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P C.representation_valid B 𝒟 _ B.configCocycle ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P C.representation_valid B).1
    𝒮.configScale C.isGeometric.configScale_isEquivalentToCoordinateNorm).2.1 ι l t t₀ ht a

theorem GeometricPathSetting.tendstoInAllNorms_config_iff_potential_matterField (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (ht : Tendsto t l (𝓝 t₀)) (u : ι → B.configCocycle.smoothSections)
    (u₀ : B.configCocycle.smoothSections) : 𝒮.configScale.TendstoInAllNorms l u u₀ ↔ ∀ a,
      TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (𝒟.configuration (t n) (u n).1).potential a) ((𝒟.configuration t₀ u₀.1).potential a) ∧
      TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (𝒟.configuration (t n) (u n).1).matterField a) ((𝒟.configuration t₀ u₀.1).matterField a) := by
  rw [C.tendstoInAllNorms_config_iff]
  refine forall_congr' fun a => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact tendstoSmoothLocally_add (C.tendstoSmoothLocally_referencePotential ht a) (tendstoSmoothLocally_clm_comp (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) h)
  · exact tendstoSmoothLocally_clm_comp (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) h
  · have e : ∀ (w : ConfigurationFibre r s V) (A : CotangentTensor (InfinitesimalGaugeAlgebra r s)), w =
        orthogonalSumProd (ContinuousLinearMap.id ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V) (A + w.fst - A) +
        orthogonalSumProd (0 : V →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ContinuousLinearMap.id ℝ V) w.snd := fun w A => by
      rw [add_sub_cancel_left]
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).injective
      ext1 <;> simp [orthogonalSumProd]
    exact tendstoSmoothLocally_congr (tendstoSmoothLocally_add
      (tendstoSmoothLocally_clm_comp (orthogonalSumProd (ContinuousLinearMap.id ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V)) (tendstoSmoothLocally_sub h.1 (C.tendstoSmoothLocally_referencePotential ht a)))
      (tendstoSmoothLocally_clm_comp (orthogonalSumProd (0 : V →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ContinuousLinearMap.id ℝ V)) h.2))
      (.of_forall fun n x _ => e _ _) fun x _ => e _ _

omit [Fact ScaleConvergenceIffSmoothConvergence] [Fact BundleCocyclesOrthogonal] in
theorem continuous_momentMap_diag (P : QuaternionicRepresentation r s V) : Continuous fun z : (GaugeFactor r s → ℝ) × V => P.scaledMomentMap z.1 z.2 z.2 := by
  unfold QuaternionicRepresentation.scaledMomentMap
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  refine (PiLp.continuous_toLp 2 _).comp
    (f := fun (z : (GaugeFactor r s → ℝ) × V) (α : GaugeAlgebraBasisIndex r s) => z.1 α.factor * P.polarizedMomentMap a z.2 z.2 α) (continuous_pi fun α => ?_)
  fun_prop

theorem GeometricPathSetting.tendsto_firstOrderOperator_and_selfDualCurvature [Fact ContinuousExtensionProperties] [Fact ExistsLevelCompletion] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence]
    [Fact TendstoSmoothLocallyProperties] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (ht : Tendsto t l (𝓝 t₀)) {u : ι → B.configCocycle.smoothSections}
    {u₀ : B.configCocycle.smoothSections} (hu : 𝒮.configScale.TendstoInAllNorms l u u₀) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => P.chiralOperator ((𝒟.metric (t n)).frame a) ((𝒟.configuration (t n) (u n).1).potential a) ((𝒟.configuration (t n) (u n).1).matterField a))
      (P.chiralOperator ((𝒟.metric t₀).frame a) ((𝒟.configuration t₀ u₀.1).potential a) ((𝒟.configuration t₀ u₀.1).matterField a)) ∧
    ∀ x ∈ 𝒜.chartTarget a, Tendsto (fun n => selfDualFieldStrength ((𝒟.metric (t n)).frame a) ((𝒟.configuration (t n) (u n).1).potential a) x) l
      (𝓝 (selfDualFieldStrength ((𝒟.metric t₀).frame a) ((𝒟.configuration t₀ u₀.1).potential a) x)) := by
  have hV := (Fact.out : ScaledSystemValid) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric
  have hF := (C.tendstoInAllNorms_equation_iff _ _).1 (tendstoInAllNorms_apply_of_tendsto hV ht hu) a
  have hD := fun t u x hx => (((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric t).2.2.2.2.2.2 u a x hx).1
  refine ⟨tendstoSmoothLocally_congr (tendstoSmoothLocally_clm_comp (orthogonalSumSnd (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) V) hF) (.of_forall fun n x hx => ?_) fun x hx => ?_,
    fun x hx => ?_⟩
  · simp only [hD _ _ x hx]; rfl
  · simp only [hD _ _ x hx]; rfl
  have h1 := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_clm_comp (orthogonalSumFst (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) V) hF) x hx
  have h2 := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_comp_tendsto (isOpen_chartTarget a) (F := fun t => 𝒟.perturbation t a) (𝒟.contDiffOn_perturbation a) ht) x hx
  have h3 := ((continuous_momentMap_diag P).tendsto (𝒟.coupling t₀, (𝒟.configuration t₀ u₀.1).matterField a x)).comp
    (((𝒟.contDiff_coupling.continuous.tendsto t₀).comp ht).prodMk_nhds (tendsto_apply_of_tendstoSmoothLocally ((C.tendstoInAllNorms_config_iff_potential_matterField ht u u₀).1 hu a).2 x hx))
  have e : ∀ t (u : B.configCocycle.smoothSections), selfDualFieldStrength ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) x =
      orthogonalSumFst (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) V ((𝒮.equation t u).1 a x) + 𝒟.perturbation t a x +
        P.scaledMomentMap (𝒟.coupling t) ((𝒟.configuration t u.1).matterField a x) ((𝒟.configuration t u.1).matterField a x) := fun t u => by
    rw [hD _ _ x hx]
    change _ = (P.curvatureResidual _ _ _ _ _ - _) + _ + _
    simp [QuaternionicRepresentation.curvatureResidual]
  simp only [e]
  exact (h1.add h2).add h3
end

theorem GeometricPathSetting.tendsto_lift_configuration_and_frame [Fact ScaleConvergenceIffSmoothConvergence] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles] [Fact GeometricSystemCorrespondence]
    {k : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection k Y} {u : K.chartIndexType → Y → B.configCocycle.smoothSections}
    {ξ : K.chartIndexType → Y → B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords} {χ : K.chartIndexType → Y → Fin k → B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords}
    (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (hB : GaugeEquivalentOffFinite B B)
    (L : Θ.IsRegionLift 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε K u ξ χ) (i : K.chartIndexType) (y : Y)
    (hy : y ∈ (K.chart i).source) :
    TendstoModGaugeOffFinite (𝓝[(K.chart i).source] y) 𝒟.metric (fun _ => ⟨B, hB⟩) K.time (fun y' => (𝒟.thickenedState (K.time y') (u i y') (ξ i y')).configuration)
      ⟨B, hB⟩ (K.time y) (𝒟.thickenedState (K.time y) (u i y) (ξ i y)).configuration ∅ (fun _ _ _ => 1) ∧
    ∀ a, TendstoSectionsModGauge (𝓝[(K.chart i).source] y) ∅ (fun _ _ _ => (1 : GaugeAmbientAlgebra r s)) (fun _ w => w)
        (fun y' => (toExtendedFamily (χ i y' a)).1) (toExtendedFamily (χ i y a)).1 ∧
      ContinuousWithinAt (fun y' => (toExtendedFamily (χ i y' a)).2) (K.chart i).source y := by
  obtain ⟨h1, -, h3⟩ := L.continuousWithinAt_chart i y hy
  have ht : Tendsto K.time (𝓝[(K.chart i).source] y) (𝓝 (K.time y)) :=
    ((continuous_fst.comp_continuousOn (K.chart i).continuousOn).congr fun z hz => (K.chart_fst_eq_time i z hz).symm) y hy
  have hc := (C.tendstoInAllNorms_config_iff_potential_matterField ht _ _).1 h1
  refine ⟨⟨ht, ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric _).1 _, fun a x _ =>
    ⟨1, one_pos, .of_forall fun _ => ⟨contDiffOn_const, fun _ _ => one_mem _⟩⟩, fun a => ?_, fun a => ?_,
    fun a a' => ?_⟩, fun a => ⟨fun a' => ?_, (h3 a).2⟩⟩
  · simp only [chartTargetOff_compl_empty, gaugeTransform_one]; exact (hc a).1
  · simp only [chartTargetOff_compl_empty, C.representation_valid.groupAction_one]; exact (hc a).2
  · have ho : IsOpen (𝒜.overlap a a') := (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart a').open_source
    simp only [chartTargetOff_compl_empty, star_one, one_mul, mul_one]
    refine tendstoSmoothLocally_const (ho.inter (isOpen_chartTarget a)) ?_
    exact ((B.contDiffOn_liftedTransition a a').snd.snd).mono inter_subset_left
  · rw [chartTargetOff_compl_empty]; exact (C.tendstoInAllNorms_negative_iff _ _).1 (h3 a).1 a'

end ThickeningSmoothConvergence
end MonopoleEquations
