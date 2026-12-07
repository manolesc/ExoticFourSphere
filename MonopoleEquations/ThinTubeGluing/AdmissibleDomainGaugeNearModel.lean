import MonopoleEquations.ThinTubeGluing.AdmissibleDomainNearSeedOrbit
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
theorem norm_groupAction_of_mem_unitary [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have : ⟪bifundamentalDoubletFirstRep.groupAction g v, bifundamentalDoubletFirstRep.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
      hP.groupAction_one]; rfl
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, this]

theorem norm_fieldGaugeTransform_sub [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (c c' : RealFourSpace → FieldSpace) (x : RealFourSpace)
    (hg : g x ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖fieldGaugeTransform e g c x - fieldGaugeTransform e g c' x‖ = ‖c x - c' x‖ := by
  have h1 : ‖(fieldGaugeTransform e g c x - fieldGaugeTransform e g c' x).fst‖ = ‖(c x - c' x).fst‖ := by
    rw [WithLp.sub_fst, WithLp.sub_fst]
    show ‖gaugeTransform e g (potentialPart c) x - gaugeTransform e g (potentialPart c') x‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply]
    show ‖(InfinitesimalGaugeAlgebra.adjointAction (g x) ((c x).fst i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x))) -
      (InfinitesimalGaugeAlgebra.adjointAction (g x) ((c' x).fst i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)))‖ ^ 2 = _
    rw [show InfinitesimalGaugeAlgebra.adjointAction (g x) ((c x).fst i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) -
      (InfinitesimalGaugeAlgebra.adjointAction (g x) ((c' x).fst i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x))) =
      InfinitesimalGaugeAlgebra.adjointAction (g x) ((c x).fst i - (c' x).fst i) by rw [map_sub]; abel, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg]
  have h2 : ‖(fieldGaugeTransform e g c x - fieldGaugeTransform e g c' x).snd‖ = ‖(c x - c' x).snd‖ := by
    rw [WithLp.sub_snd, WithLp.sub_snd]
    show ‖bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd - bifundamentalDoubletFirstRep.groupAction (g x) (c' x).snd‖ = _
    rw [← map_sub, norm_groupAction_of_mem_unitary hg]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, h1, h2]

theorem fieldGaugeTransform_congr (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {c c' : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : c x = c' x) :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g c' x := by
  simp only [fieldGaugeTransform, gaugeTransform, potentialPart, h]

theorem isSmoothUnitaryOn_mul_star {U : Set RealFourSpace} {g₁ G : RealFourSpace → GaugeAmbientAlgebra 2 2} (h₁ : IsSmoothUnitaryOn g₁ U) (hG : IsSmoothUnitaryOn G U) :
    IsSmoothUnitaryOn (fun y => g₁ y * star (G y)) U where
  contDiffOn := h₁.contDiffOn.mul ((QuaternionStarNorm.starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hG.contDiffOn)
  mem_unitary y hy := mul_mem (h₁.mem_unitary y hy) (Unitary.star_mem (hG.mem_unitary y hy))

theorem fieldGaugeTransform_mul_star_fieldGaugeTransform [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact CoverCoordinateDeckProperties] {U : Set RealFourSpace} (hU : IsOpen U)
    {g₁ G : RealFourSpace → GaugeAmbientAlgebra 2 2} (h₁ : IsSmoothUnitaryOn g₁ U) (hG : IsSmoothUnitaryOn G U) {c : RealFourSpace → FieldSpace} (hc : ContDiffOn ℝ ∞ c U)
    {x : RealFourSpace} (hx : x ∈ U) :
    fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun y => g₁ y * star (G y)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame g₁ c x := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hE : branchedCoverMetric.orthonormalFrame.IsSmoothOn U := ⟨hU, (Fact.out : CoverCoordinateDeckProperties).1.contDiffOn.mono (subset_univ _),
    fun y _ => (Fact.out : CoverCoordinateDeckProperties).1.isInvertible y trivial⟩
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := by
    have : potentialPart c = fun y => (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace) (c y) := rfl
    rw [this]; exact (orthogonalSumFst _ _).contDiff.comp_contDiffOn hc
  have hev : (fun y => g₁ y * star (G y) * G y) =ᶠ[𝓝 x] g₁ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [mul_assoc, Unitary.star_mul_self_of_mem (hG.mem_unitary y hy), mul_one]
  have hgc := ((Fact.out : CurvatureGaugeCovariant) 2 2 branchedCoverMetric.orthonormalFrame U (potentialPart c) G hE hA hG).2.2.2.1 _ (isSmoothUnitaryOn_mul_star h₁ hG) hx
  have hfA : potentialPart (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c) = gaugeTransform branchedCoverMetric.orthonormalFrame G (potentialPart c) := rfl
  have hGx := hev.eq_of_nhds
  show WithLp.toLp 2 (gaugeTransform branchedCoverMetric.orthonormalFrame _ (potentialPart (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c)) x, bifundamentalDoubletFirstRep.groupAction _ (bifundamentalDoubletFirstRep.groupAction (G x) (c x).snd)) =
    WithLp.toLp 2 (gaugeTransform branchedCoverMetric.orthonormalFrame g₁ (potentialPart c) x, bifundamentalDoubletFirstRep.groupAction (g₁ x) (c x).snd)
  rw [hfA, hgc, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul]
  simp only [gaugeTransform, Frame.directionalDeriv, hev.fderiv_eq, hGx]

end

section
variable {J r : ℝ} {c c' : RealFourSpace → FieldSpace} {z : ℂ → FieldSpace}

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (J : ℝ) : IsOpen (tube J) :=
  isOpen_lt (Fact.out : CoverCoordinateDeckProperties).2.2.2.1 continuous_const

theorem box_subset_tube {J : ℝ} : box 1 (J - 1) ⊆ tube J := fun x hx => by
  show threeHalvesRadius x < J; linarith [hx.2.2]

theorem isGaugeNearModel_mono {r' : ℝ} (h : r ≤ r') (hc : IsGaugeNearModel J r c z) : IsGaugeNearModel J r' c z := by
  obtain ⟨g, hg, r₀, hr₀, hb⟩ := hc
  exact ⟨g, hg, r₀, hr₀.trans_le h, hb⟩

theorem exists_lt_isGaugeNearModel (hc : IsGaugeNearModel J r c z) : ∃ r₀ < r, IsGaugeNearModel J r₀ c z := by
  obtain ⟨g, hg, r₁, hr₁, hb⟩ := hc
  exact ⟨(r₁ + r) / 2, by linarith, g, hg, r₁, by linarith, hb⟩

theorem isGaugeNearModel_add_of_norm_sub_le [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {η : ℝ} (hc : IsGaugeNearModel J r c z) (h : ∀ x ∈ tube J, ‖c' x - c x‖ ≤ η) :
    IsGaugeNearModel J (r + η) c' z := by
  obtain ⟨g, hg, r₁, hr₁, hb⟩ := hc
  refine ⟨g, hg, r₁ + η, by linarith, fun x hx => ?_⟩
  have hxJ := box_subset_tube hx
  have e1 := norm_fieldGaugeTransform_sub branchedCoverMetric.orthonormalFrame g c' c x (hg.mem_unitary x hxJ)
  calc ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c' x - pullback z x‖ ≤ ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c' x - fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c x‖ + ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c x - pullback z x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η + r₁ := add_le_add (e1 ▸ h x hxJ) (hb x hx)
    _ = r₁ + η := add_comm _ _

theorem isGaugeNearModel_of_eq_fieldGaugeTransform [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact CoverCoordinateDeckProperties] {G : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hc : IsGaugeNearModel J r c z) (hG : IsSmoothUnitaryOn G (tube J)) (hsm : ContDiffOn ℝ ∞ c (tube J))
    (h : ∀ x ∈ tube J, c' x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c x) : IsGaugeNearModel J r c' z := by
  obtain ⟨g, hg, r₁, hr₁, hb⟩ := hc
  refine ⟨fun y => g y * star (G y), isSmoothUnitaryOn_mul_star hg hG, r₁, hr₁, fun x hx => ?_⟩
  have hxJ := box_subset_tube hx
  rw [fieldGaugeTransform_congr branchedCoverMetric.orthonormalFrame _ (h x hxJ), fieldGaugeTransform_mul_star_fieldGaugeTransform (isOpen_tube J) hg hG hsm hxJ]
  exact hb x hx
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem isSmoothConfigurationOver_univ [Fact LocalNotionsUnivIffAndRestrict] {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) : M.IsSmoothConfigurationOn univ c :=
  ((@Fact.out LocalNotionsUnivIffAndRestrict _) M (fun _ => 0) c c).1.2 hc

theorem norm_sub_pullbackConfig_eq_norm_toFields_sub [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] (hd : B.HasDiagonalTransitions) {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c)
    (hc' : M.IsSmoothConfiguration c') {x : RealFourSpace} (hx : x ∈ tube ρ) :
    ‖T.pullbackConfig c' x - T.pullbackConfig c x‖ = ‖(c'.toFields - c.toFields) (𝒜.chartIndex (T.coveringMap x)) (𝒜.chart (𝒜.chartIndex (T.coveringMap x)) (T.coveringMap x))‖ := by
  have hY := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hd).2.2.2.2.1 univ isOpen_univ
  have hxU : x ∈ tube ρ ∩ T.coveringMap ⁻¹' univ := ⟨hx, trivial⟩
  obtain ⟨hsm, heq, -⟩ := (hY.2.2.2 c (isSmoothConfigurationOver_univ hc)).2.2.2.1 c' (isSmoothConfigurationOver_univ hc')
  have h1 := heq hxU
  simp only [Pi.sub_apply] at h1
  rw [← h1, ((hY.2.1 _ hsm).2 x hxU).2.2.1]
  simp [FiniteAtlas.globalize]

include T in
theorem norm_toFields_sub_eq_norm_comp_transition [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (hd : B.HasDiagonalTransitions)
    {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) (hc' : M.IsSmoothConfiguration c') (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    ‖(c'.toFields - c.toFields) a x‖ = ‖(c'.toFields - c.toFields) b (𝒜.transition a b x)‖ := by
  have hY := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hd).2.2.2.2.1 univ isOpen_univ
  obtain ⟨hsm, -⟩ := (hY.2.2.2 c (isSmoothConfigurationOver_univ hc)).2.2.2.1 c' (isSmoothConfigurationOver_univ hc')
  have hK : B.configCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) B).1
  rw [hsm.2 a b x ⟨hx, hx.1, trivial⟩, hK.norm_apply_eq a b x hx]

include T in
theorem sq_norm_toFields_sub_lt_of_jetNormSq_lt [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (hd : B.HasDiagonalTransitions)
    {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) (hc' : M.IsSmoothConfiguration c') (K : CompactShrinking 𝒜) {ε : ℝ}
    (hj : ∀ a, ∀ y ∈ K.compactPiece a, jetNormSq 1 (c'.potential a - c.potential a) y < ε ∧ jetNormSq 1 (c'.matterField a - c.matterField a) y < ε)
    (p : X) (a : Fin 𝒜.numCharts) (hp : p ∈ (𝒜.chart a).source) : ‖(c'.toFields - c.toFields) a (𝒜.chart a p)‖ ^ 2 < 2 * ε := by
  obtain ⟨b, hpb, hyK⟩ := K.exists_mem_interior p
  have hx : 𝒜.chart a p ∈ 𝒜.overlap a b := ⟨(𝒜.chart a).map_source hp, by
    show (𝒜.chart a).symm (𝒜.chart a p) ∈ (𝒜.chart b).source; rw [(𝒜.chart a).left_inv hp]; exact hpb⟩
  have hψ : 𝒜.transition a b (𝒜.chart a p) = 𝒜.chart b p := by simp [FiniteAtlas.transition, (𝒜.chart a).left_inv hp]
  rw [norm_toFields_sub_eq_norm_comp_transition T hd hc hc' a b _ hx, hψ, WithLp.prod_norm_sq_eq_of_L2]
  have hy := interior_subset hyK
  have h1 := (norm_sq_le_jetNormSq (c'.potential b - c.potential b) (𝒜.chart b p)).trans_lt (hj b _ hy).1
  have h2 := (norm_sq_le_jetNormSq (c'.matterField b - c.matterField b) (𝒜.chart b p)).trans_lt (hj b _ hy).2
  rw [Pi.sub_apply, Pi.sub_apply, WithLp.sub_fst, WithLp.sub_snd]
  simp only [Pi.sub_apply] at h1 h2
  exact (add_lt_add h1 h2).trans_eq (by ring)

theorem sq_norm_sub_pullbackConfig_lt_of_jetNormSq_lt [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact AtlasPropertiesHold] (hd : B.HasDiagonalTransitions)
    {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) (hc' : M.IsSmoothConfiguration c') (K : CompactShrinking 𝒜) {ε : ℝ}
    (hj : ∀ a, ∀ y ∈ K.compactPiece a, jetNormSq 1 (c'.potential a - c.potential a) y < ε ∧ jetNormSq 1 (c'.matterField a - c.matterField a) y < ε)
    {x : RealFourSpace} (hx : x ∈ tube ρ) : ‖T.pullbackConfig c' x - T.pullbackConfig c x‖ ^ 2 < 2 * ε := by
  rw [norm_sub_pullbackConfig_eq_norm_toFields_sub T hd hc hc' hx]
  exact sq_norm_toFields_sub_lt_of_jetNormSq_lt T hd hc hc' K hj _ _ ((PinnedPerturbation.finiteAtlas_properties 𝒜).mem_chart_chartIndex_source _)

theorem tube_subset_tube_of_lt {J : ℝ} (hJ : J < ρ) : tube J ⊆ tube ρ := fun x hx => by
  show threeHalvesRadius x < ρ; exact lt_trans hx hJ

theorem isSmoothUnitaryOn_mono {U U' : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (h : IsSmoothUnitaryOn g U) (hs : U' ⊆ U) : IsSmoothUnitaryOn g U' :=
  ⟨h.contDiffOn.mono hs, fun x hx => h.mem_unitary x (hs hx)⟩

theorem contDiffOn_pullbackConfig [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] (hd : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) :
    ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube ρ) := by
  have hY := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hd).2.2.2.2.1 univ isOpen_univ
  have := (hY.2.2.2 c (isSmoothConfigurationOver_univ hc)).1
  simpa using this

theorem isSmoothUnitaryOn_pullbackGauge [Fact TubeChartPullbackOperatorProperties] (hd : B.HasDiagonalTransitions) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)} (hg : B.IsGaugeTransformation g) :
    IsSmoothUnitaryOn (T.pullbackGauge g) (tube ρ) :=
  (((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hd).2.2.2.1 g hg).1

theorem pullbackConfig_gaugeTransform [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] (hd : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c)
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)} (hg : B.IsGaugeTransformation g) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    T.pullbackConfig (M.applyGauge g c) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (T.pullbackGauge g) (T.pullbackConfig c) x := by
  have hY := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hd).2.2.2.2.1 univ isOpen_univ
  exact (hY.2.2.2 c (isSmoothConfigurationOver_univ hc)).2.2.1 g hg ⟨hx, trivial⟩

theorem pullbackConfig_congr [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold] (hd : B.HasDiagonalTransitions) {c c' : Configuration 𝒜 2 2 RepresentationSpace}
    (hc : M.IsSmoothConfiguration c) (hc' : M.IsSmoothConfiguration c') (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField)
    {x : RealFourSpace} (hx : x ∈ tube ρ) : T.pullbackConfig c' x = T.pullbackConfig c x := by
  have h := norm_sub_pullbackConfig_eq_norm_toFields_sub T hd hc hc' hx
  set p := T.coveringMap x
  have hm : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart _).map_source ((PinnedPerturbation.finiteAtlas_properties 𝒜).mem_chart_chartIndex_source p)
  have h0 : (c'.toFields - c.toFields) (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) = 0 := by
    simp only [Pi.sub_apply, Configuration.toFields, hA _ hm, hΦ _ hm, sub_self]
  rw [h0, norm_zero, norm_eq_zero, sub_eq_zero] at h
  exact h

theorem exists_pullbackConfig_eq_of_gaugeEquivalent [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    (hd : B.HasDiagonalTransitions) {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) (h : M.IsGaugeEquivalent c c') :
    M.IsSmoothConfiguration c' ∧ ∃ g, B.IsGaugeTransformation g ∧ ∀ x ∈ tube ρ, T.pullbackConfig c' x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (T.pullbackGauge g) (T.pullbackConfig c) x := by
  have hc' := PinnedPerturbation.isSmoothConfiguration_of_isGaugeEquivalent M hc h
  obtain ⟨g, hg, hA, hΦ⟩ := h
  refine ⟨hc', g, hg, fun x hx => ?_⟩
  rw [pullbackConfig_congr T hd ((gaugeActionLaws_zero M).isSmoothConfiguration_gaugeTransform hg hc) hc' hA hΦ hx, pullbackConfig_gaugeTransform T hd hc hg hx]

theorem isAdmissibleDomain_isGaugeNearModel [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact AtlasPropertiesHold] [Fact HasSmoothOperations]
    [Fact HasGaugeActionLaws] [Fact CurvatureGaugeCovariant] [Fact CoverCoordinateDeckProperties] (hd : B.HasDiagonalTransitions) {J : ℝ} (hJ : J < ρ) (r : ℝ)
    (z : ℂ → FieldSpace) : M.IsAdmissibleDomain {c | M.IsSmoothConfiguration c ∧ IsGaugeNearModel J r (T.pullbackConfig c) z} where
  mem_of_isGaugeEquivalent t c c' hz hc hg := by
    obtain ⟨hc', g, hg, hpc⟩ := exists_pullbackConfig_eq_of_gaugeEquivalent T hd hc hg
    exact ⟨trivial, hc', isGaugeNearModel_of_eq_fieldGaugeTransform hz.2.2 (isSmoothUnitaryOn_mono (isSmoothUnitaryOn_pullbackGauge T hd hg) (tube_subset_tube_of_lt hJ))
      ((contDiffOn_pullbackConfig T hd hc).mono (tube_subset_tube_of_lt hJ)) fun x hx => hpc x (tube_subset_tube_of_lt hJ hx)⟩
  exists_nhds_subset z0 hz hcfg := by
    obtain ⟨r₀, hr₀, hc0⟩ := exists_lt_isGaugeNearModel hz.2.2
    obtain ⟨K⟩ := PinnedPerturbation.nonempty_shrinking 𝒜
    set η := (r - r₀) / 2
    have hη : 0 < η := by simp only [η]; linarith
    refine ⟨K, η ^ 2 / 2, by positivity, fun z' hcfg' _ hj => ⟨trivial, hcfg', ?_⟩⟩
    have hcl : ∀ x ∈ tube J, ‖T.pullbackConfig z'.2 x - T.pullbackConfig z0.2 x‖ ≤ η := fun x hx => by
      have := sq_norm_sub_pullbackConfig_lt_of_jetNormSq_lt T hd hcfg hcfg' K hj (tube_subset_tube_of_lt hJ hx)
      exact (abs_lt_of_sq_lt_sq' (by linarith) hη.le).2.le
    exact isGaugeNearModel_mono (by simp only [η]; linarith) (isGaugeNearModel_add_of_norm_sub_le hc0 hcl)

theorem jetNormSq_sub_comm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : RealFourSpace → W) (y : RealFourSpace) :
    jetNormSq 1 (f - g) y = jetNormSq 1 (g - f) y := by
  rw [show f - g = -(g - f) by abel]
  unfold jetNormSq
  simp only [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]

theorem isGaugeNearModel_of_gauge_limit_of_lt [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact AtlasPropertiesHold] [Fact HasSmoothOperations]
    [Fact HasGaugeActionLaws] [Fact CurvatureGaugeCovariant] [Fact CoverCoordinateDeckProperties] (hd : B.HasDiagonalTransitions) (c : ℕ → Configuration 𝒜 2 2 RepresentationSpace)
    (g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)) (c₀ : Configuration 𝒜 2 2 RepresentationSpace) (hc : ∀ k, M.IsSmoothConfiguration (c k) ∧ B.IsGaugeTransformation (g k))
    (hc₀ : M.IsSmoothConfiguration c₀)
    (hconv : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => (M.applyGauge (g k) (c k)).potential a) (c₀.potential a) ∧
      TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => (M.applyGauge (g k) (c k)).matterField a) (c₀.matterField a))
    {J r r' : ℝ} (z : ℂ → FieldSpace) (hJ : J < ρ) (hr : r' < r) (hk : ∀ k, IsGaugeNearModel J r' (T.pullbackConfig (c k)) z) :
    IsGaugeNearModel J r (T.pullbackConfig c₀) z := by
  obtain ⟨K⟩ := PinnedPerturbation.nonempty_shrinking 𝒜
  set η := (r - r') / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hε : (0 : ℝ) < η ^ 2 / 2 := by positivity
  have hev : ∀ᶠ k in atTop, ∀ a, ∀ y ∈ K.compactPiece a,
      jetNormSq 1 ((M.applyGauge (g k) (c k)).potential a - c₀.potential a) y < η ^ 2 / 2 ∧
        jetNormSq 1 ((M.applyGauge (g k) (c k)).matterField a - c₀.matterField a) y < η ^ 2 / 2 := by
    refine Filter.eventually_all.2 fun a => ?_
    filter_upwards [eventually_jetNormSq_sub_lt_of_tendstoSmoothLocally (hconv a).1 (K.isCompact a) (K.subset_chartTarget a) hε,
      eventually_jetNormSq_sub_lt_of_tendstoSmoothLocally (hconv a).2 (K.isCompact a) (K.subset_chartTarget a) hε] with k h1 h2 y hy
    exact ⟨h1 y hy, h2 y hy⟩
  obtain ⟨k, hkj⟩ := hev.exists
  have hcg : M.IsSmoothConfiguration (M.applyGauge (g k) (c k)) := (gaugeActionLaws_zero M).isSmoothConfiguration_gaugeTransform (hc k).2 (hc k).1
  have h1 : IsGaugeNearModel J r' (T.pullbackConfig (M.applyGauge (g k) (c k))) z :=
    isGaugeNearModel_of_eq_fieldGaugeTransform (hk k) (isSmoothUnitaryOn_mono (isSmoothUnitaryOn_pullbackGauge T hd (hc k).2) (tube_subset_tube_of_lt hJ))
      ((contDiffOn_pullbackConfig T hd (hc k).1).mono (tube_subset_tube_of_lt hJ)) fun x hx => pullbackConfig_gaugeTransform T hd (hc k).1 (hc k).2 (tube_subset_tube_of_lt hJ hx)
  have hcl : ∀ x ∈ tube J, ‖T.pullbackConfig c₀ x - T.pullbackConfig (M.applyGauge (g k) (c k)) x‖ ≤ η := fun x hx => by
    have := sq_norm_sub_pullbackConfig_lt_of_jetNormSq_lt T hd hcg hc₀ K (fun a y hy => by
      rw [jetNormSq_sub_comm, jetNormSq_sub_comm (c₀.matterField a)]; exact hkj a y hy) (tube_subset_tube_of_lt hJ hx)
    exact (abs_lt_of_sq_lt_sq' (by linarith) hη.le).2.le
  exact isGaugeNearModel_mono (by simp only [η]; linarith) (isGaugeNearModel_add_of_norm_sub_le h1 hcl)
end
end MonopoleEquations.CollarDomainCover
