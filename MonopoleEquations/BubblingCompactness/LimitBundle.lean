import MonopoleEquations.BubblingCompactness.LiftedTransitionCocycle
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitBundleConstruction

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {ι : Type} {l : Ultrafilter ι} {M : ι → CompatibleMetric B} {M' : CompatibleMetric B}
  {c : ι → Configuration 𝒜 r s V} {S : Set X} {𝒜' : FiniteAtlas X} {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}
  {g : Fin 𝒜'.numCharts → ι → RealFourSpace → GaugeAmbientAlgebra r s} {c' : Configuration 𝒜' r s V}

def limitBundle [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c')
    (T : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s) (hT : ∀ a b, IsLimitTransition H a b (T a b)) :
    LiftedPrincipalBundle P 𝒜' where
  liftedTransition a b := liftedTransitionWithGaugeLimit B τ a b (T a b)
  contDiffOn_liftedTransition a b := by
    have hK := (B.contDiffOn_liftedTransition (τ a) (τ b)).mono (refines_overlap_subset H.refines a b)
    exact (contDiff_fst.comp_contDiffOn hK).prodMk
      ((contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hK)).prodMk (hT a b).2.1.contDiffOn)
  liftedTransition_mem_unitary a b x hx := mem_unitary_spinGaugeMonoid_iff.2 ⟨(mem_unitary_spinGaugeMonoid_iff.1 (B.liftedTransition_mem_unitary _ _ x (refines_overlap_subset H.refines a b hx))).1,
    (mem_unitary_spinGaugeMonoid_iff.1 (B.liftedTransition_mem_unitary _ _ x (refines_overlap_subset H.refines a b hx))).2.1, (hT a b).2.1.mem_unitary x hx⟩
  exists_isIneffectiveCentral_mul_eq := eventually_liftedTransitionWithGaugeLimit_cocycle H hT

theorem isLocalIsometry_refined [Fact AtlasPropertiesHold] (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c') {j m : Fin 𝒜'.numCharts}
    {e e' : Frame} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (i : e.IsLocalIsometry (𝒜.overlap (τ j) (τ m)) e' (𝒜.chartTarget (τ m)) (𝒜.transition (τ j) (τ m)) O) :
    e.IsLocalIsometry (𝒜'.overlap j m) e' (𝒜'.chartTarget m) (𝒜'.transition j m) O := by
  have hA' : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
  have hmap : MapsTo (𝒜'.transition j m) (𝒜'.overlap j m) (𝒜'.chartTarget m) := fun x hx =>
    hA'.overlap_subset m j (hA'.transition_mem_overlap j m x hx)
  rw [refines_transition_eq H.refines j m] at hmap ⊢
  exact ⟨frame_isSmoothOn_mono i.source_smoothOn (hA'.isOpen_overlap j m) (refines_overlap_subset H.refines j m),
    frame_isSmoothOn_mono i.target_smoothOn (hA'.isOpen_chartTarget m) (refines_chartTarget_subset H.refines m), i.contDiffOn.mono (refines_overlap_subset H.refines j m),
    hmap, fun x hx => i.norm_frameChange_apply x (refines_overlap_subset H.refines j m hx), fun x hx => i.fderiv_comp_frame_eq x (refines_overlap_subset H.refines j m hx)⟩

theorem isLimitBundle_limitBundle [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c')
    (T : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s) (hT : ∀ a b, IsLimitTransition H a b (T a b)) :
    IsLimitBundle M' τ (limitBundle H T hT) c' := by
  have hA' : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun K hK => exists_mem_mul_eq_of_hasCocycleDefectIn H hT hK, fun M₀ => ?_, fun M₁ hM₁ => ?_⟩
  · exact ⟨⟨fun j => M₀.frame (τ j),
      fun j => frame_isSmoothOn_mono (M₀.frame_isSmoothOn (τ j)) (hA'.isOpen_chartTarget j) (refines_chartTarget_subset H.refines j),
      fun j m => ⟨isLocalIsometry_refined H (M₀.isTransition (τ j) (τ m)).isLocalIsometry, (limitBundle H T hT).contDiffOn_liftedTransition j m,
        (limitBundle H T hT).liftedTransition_mem_unitary j m⟩⟩, fun _ => rfl⟩
  · exact ⟨⟨H.isSmooth_potential, fun j m x hx => by rw [hM₁ j]; exact (hT j m).2.2.2.1 x hx⟩,
      ⟨H.isSmooth_matterField, fun j m x hx => (hT j m).2.2.2.2 x hx⟩⟩

end LimitBundleConstruction

theorem limitBundleExists_holds [Fact GaugeLimitsDifferByTransform] [Fact GaugeInvariantsConverge] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact TransitionGroupoidLaws] : LimitBundleExists := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M M' c hP S 𝒜' τ g c' H
  choose T hT using LimitBundleConstruction.exists_isLimitTransition hP H
  exact ⟨LimitBundleConstruction.limitBundle H T hT, LimitBundleConstruction.isLimitBundle_limitBundle H T hT, fun j m => (hT j m).2.2.1⟩

instance instFactLimitBundleExists
    [Fact GaugeLimitsDifferByTransform] [Fact GaugeInvariantsConverge] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact TransitionGroupoidLaws] : Fact LimitBundleExists :=
  ⟨limitBundleExists_holds⟩

end MonopoleEquations
