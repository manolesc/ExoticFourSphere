import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConvergingConfigurationSequence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.GaugeInvariantOpenDomain
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def configDomain (E : BlockWeightedExtension V) (M : ℝ → CompatibleMetric B) : Set (ℝ × Configuration 𝒜 r s V) := {z | (z.1, E.blockSqNorms (M z.1) z.2) ∈ E.domain}

def boundedConfigRegion (E : BlockWeightedExtension V) (M : ℝ → CompatibleMetric B) (b δ : ℝ) : Set (ℝ × Configuration 𝒜 r s V) :=
  {z | z ∈ configDomain E M ∧ z.1 ∈ Ioo (-δ) (1 + δ) ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a,
    ‖z.2.matterField a x‖ < b + 1 ∧ ‖selfDualFieldStrength ((M z.1).frame a) (z.2.potential a) x‖ < b + 1}

theorem exists_nhds_subset_of_forall_seq (M : ℝ → CompatibleMetric B) (O : Set (ℝ × Configuration 𝒜 r s V)) (K : CompactShrinking 𝒜) (z : ℝ × Configuration 𝒜 r s V)
    (H : ∀ tn cn, ConvergingConfigurationSequence M K z.1 z.2 tn cn → ∃ n, (tn n, cn n) ∈ O) (hz : (M z.1).IsSmoothConfiguration z.2) :
    ∃ (K : CompactShrinking 𝒜) (ε : ℝ), 0 < ε ∧ ∀ z' : ℝ × Configuration 𝒜 r s V, (M z'.1).IsSmoothConfiguration z'.2 →
      |z'.1 - z.1| < ε → (∀ a, ∀ x ∈ K.compactPiece a, jetNormSq 1 (z'.2.potential a - z.2.potential a) x < ε ∧
        jetNormSq 1 (z'.2.matterField a - z.2.matterField a) x < ε) → z' ∈ O := by
  by_contra hne
  push_neg at hne
  have h := fun n : ℕ => hne K ((1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
  choose zn hcfg ht hj hno using h
  have ht' : ∀ n : ℕ, |(zn n).1 - z.1| < 1 / ((n : ℝ) + 1) := fun n => by
    have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact (ht n).trans_le (pow_le_of_le_one h0 h1 two_ne_zero)
  obtain ⟨n, hn⟩ := H (fun n => (zn n).1) (fun n => (zn n).2) ⟨hz, hcfg, ht', hj⟩
  exact hno n hn

theorem blockNorms_eq_of_isGaugeEquivalent [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (M : CompatibleMetric B) {c c' : Configuration 𝒜 r s V}
    (hg : M.IsGaugeEquivalent c c') : E.blockSqNorms M c' = E.blockSqNorms M c := by
  obtain ⟨g, hg, -, hΦ⟩ := hg
  funext β
  show M.frameGeometry.integral (fun a x => ‖E.blockProjection β (c'.matterField a x)‖ ^ 2) = M.frameGeometry.integral (fun a x => ‖E.blockProjection β (c.matterField a x)‖ ^ 2)
  refine ((@Fact.out IntegralPropertiesHold _) M.frameGeometry).integral_congr fun a x hx => ?_
  show ‖E.blockProjection β (c'.matterField a x)‖ ^ 2 = ‖E.blockProjection β (c.matterField a x)‖ ^ 2
  rw [hΦ a hx]
  show ‖E.blockProjection β (P.groupAction (g a x) (c.matterField a x))‖ ^ 2 = _
  rw [map_act_of_isBlock (hE.blocks.isEquivariantProjection β), norm_act_of_mem_unitary hP (hg.mem_unitary a x hx)]

theorem norm_curvature_eq_of_isGaugeEquivalent [Fact CurvatureGaugeCovariant] (M : CompatibleMetric B) {c c' : Configuration 𝒜 r s V} (hc : M.IsSmoothConfiguration c) (hg : M.IsGaugeEquivalent c c')
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : ‖selfDualFieldStrength (M.frame a) (c'.potential a) x‖ = ‖selfDualFieldStrength (M.frame a) (c.potential a) x‖ := by
  obtain ⟨g, hg, hA, -⟩ := hg
  have eA : c'.potential a =ᶠ[𝓝 x] gaugeTransform (M.frame a) (g a) (c.potential a) :=
    (hA a).eventuallyEq_of_mem (DegreeHomotopyInvariance.chartTarget_mem_nhds hx)
  have hcov := (@Fact.out CurvatureGaugeCovariant _) r s (M.frame a) (𝒜.chartTarget a) (c.potential a) (g a) (M.frame_isSmoothOn a) (hc.isConnection.smooth a)
    ⟨hg.smooth a, hg.mem_unitary a⟩
  unfold selfDualFieldStrength
  rw [DegreeHomotopyInvariance.fieldStrength_congr eA]
  exact norm_selfDualPart_map_eq_of_isometry (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (hcov.2.2.2.2.2.1 x hx) _ _ (fun i j => hcov.2.1 x hx i j)

theorem isGaugeInvariantC1Open_regularDomain [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact IntegralTendstoOfBoundedConvergence] [Fact IntegralPropertiesHold] [Fact CurvatureGaugeCovariant] [Fact AtlasShrinkingExists]
    (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (b δ : ℝ) : IsGaugeInvariantC1Open 𝒟.metric (boundedConfigRegion E 𝒟.metric b δ) where
  mem_of_isGaugeEquivalent t c c' hz hc hg := by
    obtain ⟨hD, hI, hB⟩ := hz
    refine ⟨?_, hI, fun a x hx => ?_⟩
    · show (t, E.blockSqNorms (𝒟.metric t) c') ∈ E.domain
      rw [blockNorms_eq_of_isGaugeEquivalent hP hE (𝒟.metric t) hg]; exact hD
    · refine ⟨?_, ?_⟩
      · obtain ⟨g, hg', -, hΦ⟩ := hg
        rw [hΦ a hx]
        show ‖P.groupAction (g a x) (c.matterField a x)‖ < b + 1
        rw [norm_act_of_mem_unitary hP (hg'.mem_unitary a x hx)]; exact (hB a x hx).1
      · show ‖selfDualFieldStrength ((𝒟.metric t).frame a) (c'.potential a) x‖ < b + 1
        rw [norm_curvature_eq_of_isGaugeEquivalent (𝒟.metric t) hc hg hx]; exact (hB a x hx).2
  exists_nhds_subset z hz hcz := by
    obtain ⟨K⟩ := ((@Fact.out AtlasShrinkingExists _) X 𝒜).2.1
    refine exists_nhds_subset_of_forall_seq 𝒟.metric _ K z (fun tn cn h => ?_) hcz
    have hBP : B.positiveActionCocycle.IsOrthogonalCocycle := ((@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP).positiveActionCocycle_isOrthogonalCocycle
    let l := Ultrafilter.of (atTop : Filter ℕ)
    have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    obtain ⟨hD, hI, hB⟩ := hz
    have et := tendsto_of_abs_sub_lt_inv_succ hl h.abs_sub_param_lt
    have e1 : ∀ᶠ n in (l : Filter ℕ), (tn n, E.blockSqNorms (𝒟.metric (tn n)) (cn n)) ∈ E.domain :=
      (et.prodMk_nhds (tendsto_blockNorms hP 𝒟.isSmoothFamily_metric hBP hE h l hl)).eventually (hE.isOpen_domain.mem_nhds hD)
    have e2 : ∀ᶠ n in (l : Filter ℕ), tn n ∈ Ioo (-δ) (1 + δ) := et.eventually (isOpen_Ioo.mem_nhds hI)
    have e3 := eventually_norm_matterField_lt hBP h l hl (b + 1) fun a x hx => (hB a x hx).1
    have e4 := eventually_norm_selfDualFieldStrength_lt hP 𝒟.isSmoothFamily_metric h l hl (b + 1) fun a x hx => (hB a x hx).2
    obtain ⟨n, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
    exact ⟨n, h1, h2, fun a x hx => ⟨h3 a x hx, h4 a x hx⟩⟩

theorem isGaugeInvariantC1Open_extensionDomain [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact IntegralTendstoOfBoundedConvergence] [Fact IntegralPropertiesHold] [Fact AtlasShrinkingExists]
    (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) : IsGaugeInvariantC1Open 𝒟.metric (configDomain E 𝒟.metric) where
  mem_of_isGaugeEquivalent t c c' hz _ hg := by
    show (t, E.blockSqNorms (𝒟.metric t) c') ∈ E.domain
    rw [blockNorms_eq_of_isGaugeEquivalent hP hE (𝒟.metric t) hg]; exact hz
  exists_nhds_subset z hz hcz := by
    obtain ⟨K⟩ := ((@Fact.out AtlasShrinkingExists _) X 𝒜).2.1
    refine exists_nhds_subset_of_forall_seq 𝒟.metric _ K z (fun tn cn h => ?_) hcz
    have hBP : B.positiveActionCocycle.IsOrthogonalCocycle := ((@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP).positiveActionCocycle_isOrthogonalCocycle
    let l := Ultrafilter.of (atTop : Filter ℕ)
    have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have e1 : ∀ᶠ n in (l : Filter ℕ), (tn n, E.blockSqNorms (𝒟.metric (tn n)) (cn n)) ∈ E.domain :=
      ((tendsto_of_abs_sub_lt_inv_succ hl h.abs_sub_param_lt).prodMk_nhds (tendsto_blockNorms hP 𝒟.isSmoothFamily_metric hBP hE h l hl)).eventually (hE.isOpen_domain.mem_nhds hz)
    exact e1.exists

theorem configuration_isSmoothConfiguration [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B) (t : ℝ) (u : B.configCocycle.smoothSections) :
    (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1) := by
  have hCoc := (@Fact.out HasSmoothSectionCalculus _)
  have hu : ((B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle).IsSmoothSection u.1 := u.2.1
  have hf := (hCoc (𝒟.metric t).frameGeometry ((B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle) (B.cotangentTensorCocycle B.adjointCocycle)).isSmoothSection_map
    (hCoc (𝒟.metric t).frameGeometry (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle).hom_orthogonalSumFst hu
  have hs := (hCoc (𝒟.metric t).frameGeometry ((B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle) B.positiveActionCocycle).isSmoothSection_map
    (hCoc (𝒟.metric t).frameGeometry (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle).hom_orthogonalSumSnd hu
  exact ⟨((@Fact.out HasSmoothOperations _) (𝒟.metric t) (𝒟.coupling t) hP).isConnection_add_of_isSmoothSection (𝒟.isConnection_referencePotential t) hf, hs⟩

end MonopoleEquations.GaugeInvariantOpenDomain

namespace MonopoleEquations
open GaugeInvariantOpenDomain in
theorem regularDomains_isGaugeInvariantC1Open [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegralTendstoOfBoundedConvergence] [Fact IntegralPropertiesHold]
    [Fact CurvatureGaugeCovariant] [Fact AtlasShrinkingExists] : ExtensionDomainsAdmissible := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 E hE
  exact ⟨DegreeHomotopyInvariance.isAdmissibleDomain_sectionPreimage 𝒟 (configuration_isSmoothConfiguration hP 𝒟) (isGaugeInvariantC1Open_extensionDomain hP 𝒟 hE),
    fun b δ => DegreeHomotopyInvariance.isAdmissibleDomain_sectionPreimage 𝒟 (configuration_isSmoothConfiguration hP 𝒟) (isGaugeInvariantC1Open_regularDomain hP 𝒟 hE b δ)⟩

instance instFactExtensionDomainsAdmissible
    [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegralTendstoOfBoundedConvergence] [Fact IntegralPropertiesHold] [Fact CurvatureGaugeCovariant]
    [Fact AtlasShrinkingExists] : Fact ExtensionDomainsAdmissible := ⟨regularDomains_isGaugeInvariantC1Open⟩
end MonopoleEquations
