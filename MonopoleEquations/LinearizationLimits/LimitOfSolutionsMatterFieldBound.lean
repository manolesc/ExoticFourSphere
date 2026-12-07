import MonopoleEquations.LinearizationLimits.LimitOfSolutionsLocalConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitOfSolutions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem exists_nonneg_ge_boundedFamily_of_family [Fact WordValuesUniformlyBounded] {𝒟 : DeformationPath B} (hS : StandingHypotheses 𝒟) {p : ThickeningChoice 𝒜 r s V} {b : ℝ}
    (hp : p.IsAdmissible B) (hb : IsLargeShift 𝒟.metric b p.shift) {ι : Type} {l : Filter ι} {Bn : ι → B.EquivalentOffFinite}
    {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} (h : IsBoundedSolutionFamilyOnWideInterval l 𝒟 p b Bn z) :
    ∃ κ, b ≤ κ ∧ 0 ≤ κ ∧ BoundedSolutionFamily l 𝒟 p κ Bn z := by
  have hV : WordValuesUniformlyBounded := Fact.out
  choose C hC using fun i => hV r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric b p.shift hb (p.word i) (hp.2.1 i)
  refine ⟨max b (∑ i, |C i|), le_max_left _ _,
    (Finset.sum_nonneg fun i _ => abs_nonneg (C i)).trans (le_max_right _ _), ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hs, ht, hΦ, hγ, hγF, hlev, hF⟩ := hn
  refine ⟨hs, ht, isNormBoundedBy_mono hΦ (le_max_left _ _), hγ, hγF, hlev, isNormBoundedBy_mono hF (le_max_left _ _),
    fun i w hw => isNormBoundedBy_mono ((hC i (z n).time ht (Bn n) (z n).configuration ⟨hs.isSmoothConfiguration, hs.matterField_mem_smoothSections⟩ hΦ hF w hw).1) ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (C j))
    (Finset.mem_univ i)).trans (le_max_right _ _))

theorem positiveAction_comm_of_isEquivariantProjection {π : V →L[ℝ] V} (hb : P.IsEquivariantProjection π) (k : SpinGaugeMonoid r s) : π * P.positiveAction k = P.positiveAction k * π := by
  simp only [QuaternionicRepresentation.positiveAction]
  rw [← mul_assoc, hb.2.2.1, mul_assoc, hb.2.2.2, mul_assoc]

theorem positiveActionCocycle_hom_of_isEquivariantProjection {π : V →L[ℝ] V} (hb : P.IsEquivariantProjection π) (B0 : LiftedPrincipalBundle P 𝒜) : B0.positiveActionCocycle.IsConstantBundleMap B0.positiveActionCocycle π := by
  intro a b x _
  ext v
  have := congrArg (fun L : V →L[ℝ] V => L v) (positiveAction_comm_of_isEquivariantProjection hb (B0.liftedTransition a b x))
  simp only [ContinuousLinearMap.mul_apply] at this
  simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.positiveActionCocycle]
  exact this.symm

theorem isSmoothSection_comp_of_isEquivariantProjection [Fact HasSmoothSectionCalculus] {π : V →L[ℝ] V} (hb : P.IsEquivariantProjection π) {B0 : LiftedPrincipalBundle P 𝒜} (G : OrthonormalFrameMetric 𝒜)
    {u : 𝒜.LocalFamily V} (hu : B0.positiveActionCocycle.IsSmoothSection u) : B0.positiveActionCocycle.IsSmoothSection fun a x => π (u a x) :=
  (hasSmoothSectionCalculus G B0.positiveActionCocycle B0.positiveActionCocycle).isSmoothSection_map (positiveActionCocycle_hom_of_isEquivariantProjection hb B0) hu

theorem norm_blockProjection_le [Fact BlockWeightedExtensionIdentities] (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) (v : V) :
    ‖E.blockProjection β v‖ ≤ ‖v‖ := by
  have hEA : BlockWeightedExtensionIdentities := Fact.out
  have h := (hEA r s V P 1 hP E hE).2.1 v
  have h2 : ‖E.blockProjection β v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]; exact Finset.single_le_sum (f := fun β => ‖E.blockProjection β v‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ β)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

section
variable [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
  (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} {l : Ultrafilter ι}
  {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V}
  {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  (hc : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
  (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
include hP hM hc hev

theorem actionCocycle_positiveAction_eq (B0 : LiftedPrincipalBundle P 𝒜) (M0 : CompatibleMetric B0) : B0.associatedCocycle P.positiveAction = B0.positiveActionCocycle :=
  ((Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B0 M0 hP).2.1.2.2.2.1

theorem tendsto_blockSqNorms [Fact BlockWeightedExtensionIdentities] {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) {b : ℝ}
    (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b) :
    Tendsto (fun n => E.blockSqNorms ((Bn n).metric M (tn n)) (cn n)) l (𝓝 (E.blockSqNorms (B'.metric M t') c')) := by
  have hSP : ConvergentSectionsCalculus := Fact.out
  have hT0 := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M 0) hP
  have hrep : IsQuotientOrthogonalRep P P.positiveAction := hT0.1.2.2.2.1
  have hgA : gaugeAction P.positiveAction = fun g v => P.groupAction g v := hT0.2.2.1.2.2.1
  refine tendsto_pi_nhds.2 fun β => ?_
  have hbk := hE.blocks.isEquivariantProjection β
  let u : ι → 𝒜.LocalFamily V := fun n a x => E.blockProjection β ((cn n).matterField a x)
  let u' : 𝒜.LocalFamily V := fun a x => E.blockProjection β (c'.matterField a x)
  have hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.positiveAction).IsSmoothSection (u n) := hev.mono fun n hn => by
    rw [actionCocycle_positiveAction_eq hP hM hc hev _ ((Bn n).metric M 0)]; exact isSmoothSection_comp_of_isEquivariantProjection hbk (M 0).frameGeometry hn.2.isSmoothSection
  have hu' : (B'.1.associatedCocycle P.positiveAction).IsSmoothSection u' := by
    rw [actionCocycle_positiveAction_eq hP hM hc hev _ (B'.metric M t')]; exact isSmoothSection_comp_of_isEquivariantProjection hbk (M 0).frameGeometry hc.limit_isConfiguration.isSmoothSection
  have hcu : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) u u' := by
    rw [hgA]; intro a
    refine (TendstoSmoothLocally.continuousLinearMap (E.blockProjection β) (hc.tendsto_matterField a)).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
    have := congrArg (fun L : V →L[ℝ] V => L ((cn n).matterField a x)) (hbk.2.2.2 (g n a x))
    simpa only [ContinuousLinearMap.mul_apply] using this
  have hbd : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) b ∧ 𝒜.IsNormBoundedBy (u n) b := hb.mono fun n hn =>
    ⟨fun a x hx => (norm_blockProjection_le hP hE β _).trans (hn a x hx), fun a x hx => (norm_blockProjection_le hP hE β _).trans (hn a x hx)⟩
  have key := (((hSP r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev V P.positiveAction hrep u u' hu hu'
    hcu).2.2.2 u u' hu hu' hcu).2.2 b hbd).1
  simpa only [CompatibleMetric.l2Inner, real_inner_self_eq_norm_sq, BlockWeightedExtension.blockSqNorms, integral_frameGeometry_metric_eq] using key

theorem isNormBoundedBy_matterField_of_tendsto {b : ℝ} (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (cn n).matterField b) : 𝒜.IsNormBoundedBy c'.matterField b := by
  have hSP : ConvergentSectionsCalculus := Fact.out
  have hT0 := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M 0) hP
  have hrep : IsQuotientOrthogonalRep P P.positiveAction := hT0.1.2.2.2.1
  have hgA : gaugeAction P.positiveAction = fun g v => P.groupAction g v := hT0.2.2.1.2.2.1
  have hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.positiveAction).IsSmoothSection (cn n).matterField := hev.mono fun n hn => by
    rw [actionCocycle_positiveAction_eq hP hM hc hev _ ((Bn n).metric M 0)]; exact hn.2.isSmoothSection
  have hu' : (B'.1.associatedCocycle P.positiveAction).IsSmoothSection c'.matterField := by
    rw [actionCocycle_positiveAction_eq hP hM hc hev _ (B'.metric M t')]; exact hc.limit_isConfiguration.isSmoothSection
  have hcu : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n => (cn n).matterField) c'.matterField := by
    rw [hgA]; exact hc.tendsto_matterField
  exact (hSP r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev V P.positiveAction hrep _ _ hu hu' hcu).1 b hb

end

end LimitOfSolutions
end MonopoleEquations
