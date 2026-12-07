import MonopoleEquations.APrioriEstimates.PinnedPerturbationEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.PinnedPerturbation
open MonopoleEquations

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isSmoothConfiguration_congr [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (M : CompatibleMetric B) {c c' : Configuration 𝒜 2 2 RepresentationSpace}
    (hc : M.IsSmoothConfiguration c) (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) : M.IsSmoothConfiguration c' where
  isConnection := ((@Fact.out HasSmoothOperations _) M (fun _ => 0) (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)).isConnection_congr hc.isConnection hA
  isSmoothSection := ⟨fun a => (hc.isSmoothSection.1 a).congr (fun x hx => hΦ a hx), fun a b x hx => by
    rw [hΦ a ((finiteAtlas_properties 𝒜).overlap_subset a b hx), hΦ b ((finiteAtlas_properties 𝒜).overlap_subset b a ((finiteAtlas_properties 𝒜).transition_mem_overlap a b x hx))]
    exact hc.isSmoothSection.2 a b x hx⟩

theorem isSmoothConfiguration_of_isGaugeEquivalent [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (M : CompatibleMetric B)
    {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) (h : M.IsGaugeEquivalent c c') : M.IsSmoothConfiguration c' := by
  obtain ⟨g, hg, hA, hΦ⟩ := h
  exact isSmoothConfiguration_congr M (((@Fact.out HasGaugeActionLaws _) M (fun _ => 0) (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)).isSmoothConfiguration_gaugeTransform hg hc) hA hΦ

theorem nonempty_shrinking [Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : Nonempty (CompactShrinking 𝒜) := by
  obtain ⟨K, hK, hc⟩ := (finiteAtlas_properties 𝒜).exists_compact_shrinking
  exact ⟨⟨K, fun a => (hK a).1, fun a => (hK a).2, hc⟩⟩

theorem isGaugeInvariantC1Open_setOf_isSmoothConfiguration [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (M : ℝ → CompatibleMetric B) :
    IsGaugeInvariantC1Open M {z | (M z.1).IsSmoothConfiguration z.2} where
  mem_of_isGaugeEquivalent t c c' _ hc hg := isSmoothConfiguration_of_isGaugeEquivalent (M t) hc hg
  exists_nhds_subset z _ _ := ⟨(nonempty_shrinking 𝒜).some, 1, one_pos, fun z' hz' _ _ => hz'⟩

theorem exists_pos_forall_abs_sub_lt_of_continuous {F : ℝ × X → ℝ} (hF : Continuous F) (s : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε > 0, ∀ s', |s' - s| < ε → ∀ p, |F (s', p) - F (s, p)| < μ := by
  let G : C(ℝ, C(X, ℝ)) := ContinuousMap.curry ⟨F, hF⟩
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 G.continuous.continuousAt μ hμ
  refine ⟨ε, hε, fun s' hs' p => ?_⟩
  have h1 := h (x := s') (by rwa [Real.dist_eq])
  have h2 := ContinuousMap.dist_apply_le_dist (f := G s') (g := G s) p
  rw [Real.dist_eq] at h2
  exact lt_of_le_of_lt h2 h1

theorem distSeedOrbit_positiveActionCocycle {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldEquationTransitionCovariance] {Ω : Set X}
    (hd : B.HasDiagonalTransitions) (hN : B.NormalizesImagIOn Ω) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a)
    (w : RepresentationSpace) : distSeedOrbit (B.positiveActionCocycle a b x w) = distSeedOrbit w := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨-, -, -, hp, -, hg, -, -⟩ := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx.1)
  show distSeedOrbit (bifundamentalDoubletFirstRep.quaternionMul (B.liftedTransition a b x).1 (bifundamentalDoubletFirstRep.groupAction (B.liftedTransition a b x).2.2 w)) = _
  rw [(hT.distSeedOrbit_invariant _).2.2 _ hp (hN a b x hx), (hT.distSeedOrbit_invariant w).1 _ hg]

theorem sq_norm_le_jet {f : RealFourSpace → RepresentationSpace} (y : RealFourSpace) : ‖f y‖ ^ 2 ≤ jetNormSq 1 f y := by
  unfold jetNormSq
  rw [Finset.sum_range_succ, Finset.sum_range_one, norm_iteratedFDeriv_zero]
  nlinarith [sq_nonneg ‖iteratedFDeriv ℝ 1 f y‖]

theorem exists_pos_le_of_forall_pos {ι : Type} [Fintype ι] (μf : ι → ℝ) (h : ∀ i, 0 < μf i) :
    ∃ μ > 0, ∀ i, μ ≤ μf i := by
  refine ⟨(1 + ∑ i, (μf i)⁻¹)⁻¹, ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ i, (μf i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (h i)).le
    positivity
  · have h1 : (μf i)⁻¹ ≤ 1 + ∑ j, (μf j)⁻¹ := by
      have := Finset.single_le_sum (f := fun j => (μf j)⁻¹) (fun j _ => (inv_pos.2 (h j)).le)
        (Finset.mem_univ i)
      linarith
    have := inv_anti₀ (inv_pos.2 (h i)) h1
    rwa [inv_inv] at this

theorem isGaugeInvariantC1Open_nearSeedDomain [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldEquationTransitionCovariance]
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {S : ℝ → ConformalStructureData B} {Ω : Set X} (hSP : IsSmoothStructureFamily S)
    (hok : ∀ s, (S s).Admissible Ω) (δ : ℝ) : IsGaugeInvariantC1Open (fun s => (S s).metric) {z | z.2 ∈ (S z.1).nearSeedDomain δ} where
  mem_of_isGaugeEquivalent t c c' hz hc hg := by
    refine ⟨isSmoothConfiguration_of_isGaugeEquivalent _ hc hg, fun a x hx => ?_⟩
    obtain ⟨g, hg, -, hΦ⟩ := hg
    rw [hΦ a hx.1]
    show distSeedOrbit (bifundamentalDoubletFirstRep.groupAction (g a x) (c.matterField a x)) < δ
    rw [(hT.distSeedOrbit_invariant _).1 _ (hg.mem_unitary a x hx.1)]
    exact hz.2 a x hx
  exists_nhds_subset z hz hcfg := by
    obtain ⟨K⟩ := nonempty_shrinking 𝒜
    set s := z.1
    set c := z.2
    let F : Fin 𝒜.numCharts → RealFourSpace → ℝ := fun a x => max (δ - distSeedOrbit (c.matterField a x)) (-𝒜.localize (S s).depth a x)
    have hcont : ∀ a, ContinuousOn (F a) (K.compactPiece a) := by
      intro a
      have h1 : ContinuousOn (fun x => distSeedOrbit (c.matterField a x)) (𝒜.chartTarget a) :=
        (Metric.continuous_infDist_pt seedOrbit).comp_continuousOn (hcfg.isSmoothSection.1 a).continuousOn
      have h2 : ContinuousOn (𝒜.localize (S s).depth a) (𝒜.chartTarget a) :=
        ((finiteAtlas_properties 𝒜).isSmooth_localize (hok s).contMDiff_depth a).continuousOn
      exact (continuous_max.comp_continuousOn (((continuousOn_const (c := δ)).sub h1).prodMk h2.neg)).mono
        (K.subset_chartTarget a)
    have hpos : ∀ a, ∀ x ∈ K.compactPiece a, 0 < F a x := by
      intro a x hx
      by_cases hτ : 0 ≤ 𝒜.localize (S s).depth a x
      · have := hz.2 a x ⟨K.subset_chartTarget a hx, hτ⟩
        exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (by linarith)
    have hμa : ∀ a, ∃ μ > 0, ∀ x ∈ K.compactPiece a, μ ≤ F a x := by
      intro a
      rcases (K.compactPiece a).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨x0, hx0, hmin⟩ := (K.isCompact a).exists_isMinOn h (hcont a)
        exact ⟨F a x0, hpos a x0 hx0, fun x hx => hmin hx⟩
    choose μf hμpos hμle using hμa
    obtain ⟨μ, hμ, hμμ⟩ := exists_pos_le_of_forall_pos μf hμpos
    have hτc : Continuous fun w : ℝ × X => (S w.1).depth w.2 := hSP.2.2.2.continuous
    obtain ⟨ε₁, hε₁, hunif⟩ := exists_pos_forall_abs_sub_lt_of_continuous hτc s hμ
    refine ⟨K, min ε₁ (μ ^ 2), lt_min hε₁ (by positivity), fun z' hcfg' hs hj => ?_⟩
    refine ⟨hcfg', fun a x hx => ?_⟩
    set p := (𝒜.chart a).symm x
    obtain ⟨b, hpb, hyK⟩ := K.exists_mem_interior p
    have hxab : x ∈ 𝒜.overlap a b := ⟨hx.1, hpb⟩
    have hτ' : 0 ≤ (S z'.1).depth p := hx.2
    have hpΩ : p ∈ Ω := mem_of_cutoff_ne_zero (hok z'.1) (by rw [(hok z'.1).cutoff_eq_one_of_neg_one_le_depth p (by linarith)]; norm_num)
    have hxΩ : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a := ⟨hxab, hx.1, hpΩ⟩
    have hy : 𝒜.transition a b x = 𝒜.chart b p := rfl
    rw [hcfg'.isSmoothSection.2 a b x hxab, distSeedOrbit_positiveActionCocycle hT (hok s).hasDiagonalTransitions (hok s).normalizesImagIOn hxΩ, hy]
    set y := 𝒜.chart b p
    have hyK' : y ∈ K.compactPiece b := interior_subset hyK
    have hsy : (𝒜.chart b).symm y = p := (𝒜.chart b).left_inv hpb
    have hF := hμμ b |>.trans (hμle b y hyK')
    have hτs : -𝒜.localize (S s).depth b y < μ := by
      have h1 := hunif z'.1 (lt_of_lt_of_le hs (min_le_left _ _)) p
      show -(S s).depth ((𝒜.chart b).symm y) < μ
      rw [hsy]
      rw [abs_lt] at h1
      linarith [h1.1]
    have hdU : distSeedOrbit (c.matterField b y) ≤ δ - μ := by
      by_contra hcon
      have : F b y < μ := max_lt (by linarith) hτs
      linarith
    have hj' := (hj b y hyK').2
    have hn : ‖z'.2.matterField b y - c.matterField b y‖ < μ := by
      have h1 := (sq_norm_le_jet (f := z'.2.matterField b - c.matterField b) y).trans_lt
        (lt_of_lt_of_le hj' (min_le_right _ _))
      simp only [Pi.sub_apply] at h1
      exact abs_lt_of_sq_lt_sq' h1 hμ.le |>.2
    have := Metric.infDist_le_infDist_add_dist (x := z'.2.matterField b y) (y := c.matterField b y) (s := seedOrbit)
    rw [dist_eq_norm] at this
    show distSeedOrbit (z'.2.matterField b y) < δ
    unfold distSeedOrbit
    linarith [show distSeedOrbit (c.matterField b y) = infDist (c.matterField b y) seedOrbit from rfl]

end MonopoleEquations.PinnedPerturbation
