import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.APrioriEstimates.SmoothConfigurationGaugeInvariantOpen
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_sq_le_jetNormSq (f : RealFourSpace → W) (y : RealFourSpace) : ‖f y‖ ^ 2 ≤ jetNormSq 1 f y := by
  unfold jetNormSq
  rw [Finset.sum_range_succ, Finset.sum_range_one, norm_iteratedFDeriv_zero]
  nlinarith [sq_nonneg ‖iteratedFDeriv ℝ 1 f y‖]

theorem norm_lt_of_jetNormSq_lt_sq {f : RealFourSpace → W} {y : RealFourSpace} {μ : ℝ} (hμ : 0 < μ) (h : jetNormSq 1 f y < μ ^ 2) : ‖f y‖ < μ :=
  abs_lt_of_sq_lt_sq' ((norm_sq_le_jetNormSq f y).trans_lt h) hμ.le |>.2

theorem jetNormSq_one_sub {f g : RealFourSpace → W} {y : RealFourSpace} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    jetNormSq 1 (f - g) y = ‖f y - g y‖ ^ 2 + ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 g y‖ ^ 2 := by
  have h1 : iteratedFDeriv ℝ 1 (f - g) y = iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 g y := by
    ext m
    simp only [iteratedFDeriv_one_apply, ContinuousMultilinearMap.sub_apply]
    rw [fderiv_sub hf hg]
    rfl
  unfold jetNormSq
  rw [Finset.sum_range_succ, Finset.sum_range_one, norm_iteratedFDeriv_zero, h1]
  rfl

theorem eventually_jetNormSq_sub_lt_of_tendstoSmoothLocally {U K : Set RealFourSpace} {f : ℕ → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally atTop U f g)
    (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ K, jetNormSq 1 (f n - g) y < ε := by
  have hc : ∀ x : K, ∃ ρ > 0, ∀ ε > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (ball (x : RealFourSpace) ρ) ∧
      ∀ j ≤ 1, ∀ y ∈ ball (x : RealFourSpace) ρ, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε :=
    fun x => h.tendsto_iteratedFDeriv x (hKU x.2) 1
  choose ρ hρ hconv using hc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : RealFourSpace) (ρ x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hρ _)⟩)
  set ε' := min 1 (ε / 4) with hε'
  have hε'0 : 0 < ε' := lt_min one_pos (by linarith)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'2 : ε' ≤ ε / 4 := min_le_right _ _
  have hev : ∀ᶠ n in atTop, ∀ i ∈ t, ContDiffOn ℝ ∞ (f n) (ball (i : RealFourSpace) (ρ i)) ∧
      ∀ j ≤ 1, ∀ y ∈ ball (i : RealFourSpace) (ρ i), ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε' :=
    (t.eventually_all).2 fun i _ => hconv i ε' hε'0
  filter_upwards [hev] with n hn y hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
  obtain ⟨hsm, hb⟩ := hn i hi
  have hdf : DifferentiableAt ℝ (f n) y :=
    (hsm.differentiableOn (by simp) y hyi).differentiableAt (isOpen_ball.mem_nhds hyi)
  have hdg : DifferentiableAt ℝ g y :=
    (h.contDiffOn.differentiableOn (by simp) y (hKU hy)).differentiableAt (h.isOpen.mem_nhds (hKU hy))
  rw [jetNormSq_one_sub hdf hdg]
  have h0 := hb 0 (by norm_num) y hyi
  have h1 := hb 1 le_rfl y hyi
  have e0 : ∀ u : RealFourSpace → W, iteratedFDeriv ℝ 0 u y = (continuousMultilinearCurryFin0 ℝ RealFourSpace W).symm (u y) :=
    fun u => by rw [iteratedFDeriv_zero_eq_comp]; rfl
  rw [e0, e0, ← map_sub, LinearIsometryEquiv.norm_map] at h0
  · have a0 : ‖f n y - g y‖ ^ 2 ≤ ε' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have a1 : ‖iteratedFDeriv ℝ 1 (f n) y - iteratedFDeriv ℝ 1 g y‖ ^ 2 ≤ ε' ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem gaugeActionLaws_zero [Fact HasGaugeActionLaws] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (M : CompatibleMetric B) : M.GaugeActionLaws (fun _ => 0) :=
  (@Fact.out HasGaugeActionLaws _) M (fun _ => 0) (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

def unionShrinking (K K' : CompactShrinking 𝒜) : CompactShrinking 𝒜 where
  compactPiece a := K.compactPiece a ∪ K'.compactPiece a
  isCompact a := (K.isCompact a).union (K'.isCompact a)
  subset_chartTarget a := union_subset (K.subset_chartTarget a) (K'.subset_chartTarget a)
  exists_mem_interior p := by
    obtain ⟨a, hp, hx⟩ := K.exists_mem_interior p
    exact ⟨a, hp, interior_mono subset_union_left hx⟩

theorem isAdmissibleDomain_inter {M : CompatibleMetric B} {O O' : Set (Configuration 𝒜 2 2 RepresentationSpace)} (h : M.IsAdmissibleDomain O) (h' : M.IsAdmissibleDomain O') :
    M.IsAdmissibleDomain (O ∩ O') where
  mem_of_isGaugeEquivalent t c c' hz hc hg :=
    ⟨trivial, (h.mem_of_isGaugeEquivalent t c c' ⟨trivial, hz.2.1⟩ hc hg).2, (h'.mem_of_isGaugeEquivalent t c c' ⟨trivial, hz.2.2⟩ hc hg).2⟩
  exists_nhds_subset z hz hc := by
    obtain ⟨K, ε, hε, hK⟩ := h.exists_nhds_subset z ⟨trivial, hz.2.1⟩ hc
    obtain ⟨K', ε', hε', hK'⟩ := h'.exists_nhds_subset z ⟨trivial, hz.2.2⟩ hc
    refine ⟨unionShrinking K K', min ε ε', lt_min hε hε', fun z' hc' ht hj => ⟨trivial, ?_, ?_⟩⟩
    · refine (hK z' hc' (ht.trans_le (min_le_left _ _)) fun a x hx => ?_).2
      have := hj a x (Or.inl hx)
      exact ⟨this.1.trans_le (min_le_left _ _), this.2.trans_le (min_le_left _ _)⟩
    · refine (hK' z' hc' (ht.trans_le (min_le_right _ _)) fun a x hx => ?_).2
      have := hj a x (Or.inr hx)
      exact ⟨this.1.trans_le (min_le_right _ _), this.2.trans_le (min_le_right _ _)⟩

theorem isAdmissibleDomain_isNearSeedOrbit [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldEquationTransitionCovariance]
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω : Set X} (hd : B.HasDiagonalTransitions)
    (hN : B.NormalizesImagIOn Ω) {G : Set X} (hG : IsClosed G) (hGΩ : G ⊆ Ω) (δ : ℝ) :
    S.metric.IsAdmissibleDomain {c | S.metric.IsSmoothConfiguration c ∧ S.IsNearSeedOrbit c G δ} where
  mem_of_isGaugeEquivalent t c c' hz hc hg := by
    refine ⟨trivial, PinnedPerturbation.isSmoothConfiguration_of_isGaugeEquivalent _ hc hg, fun a x hx => ?_⟩
    obtain ⟨g, hg, -, hΦ⟩ := hg
    rw [hΦ a hx.1]
    show distSeedOrbit (bifundamentalDoubletFirstRep.groupAction (g a x) (c.matterField a x)) < δ
    rw [(hT.distSeedOrbit_invariant _).1 _ (hg.mem_unitary a x hx.1)]
    exact hz.2.2 a x hx
  exists_nhds_subset z hz hcfg := by
    obtain ⟨K⟩ := PinnedPerturbation.nonempty_shrinking 𝒜
    set c := z.2
    have hnear : S.IsNearSeedOrbit c G δ := hz.2.2
    let F : Fin 𝒜.numCharts → RealFourSpace → ℝ := fun a x => δ - distSeedOrbit (c.matterField a x)
    have hcont : ∀ a, ContinuousOn (F a) (K.compactPiece a) := fun a =>
      ((continuousOn_const (c := δ)).sub ((Metric.continuous_infDist_pt seedOrbit).comp_continuousOn
        (hcfg.isSmoothSection.1 a).continuousOn)).mono (K.subset_chartTarget a)
    have hcpt : ∀ a, IsCompact (K.compactPiece a ∩ (𝒜.chart a).symm ⁻¹' G) := fun a =>
      (K.isCompact a).of_isClosed_subset (((𝒜.chart a).continuousOn_symm.mono (K.subset_chartTarget a)).preimage_isClosed_of_isClosed
        (K.isCompact a).isClosed hG) inter_subset_left
    have hμa : ∀ a, ∃ μ > 0, ∀ x ∈ K.compactPiece a ∩ (𝒜.chart a).symm ⁻¹' G, μ ≤ F a x := by
      intro a
      rcases (K.compactPiece a ∩ (𝒜.chart a).symm ⁻¹' G).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨x0, hx0, hmin⟩ := (hcpt a).exists_isMinOn h ((hcont a).mono inter_subset_left)
        have : 0 < F a x0 := by
          have := hnear a x0 ⟨K.subset_chartTarget a hx0.1, hx0.2⟩
          show 0 < δ - distSeedOrbit (c.matterField a x0); linarith
        exact ⟨F a x0, this, fun x hx => hmin hx⟩
    choose μf hμpos hμle using hμa
    obtain ⟨μ, hμ, hμμ⟩ := PinnedPerturbation.exists_pos_le_of_forall_pos μf hμpos
    refine ⟨K, μ ^ 2, by positivity, fun z' hcfg' _ hj => ⟨trivial, hcfg', fun a x hx => ?_⟩⟩
    set p := (𝒜.chart a).symm x
    obtain ⟨b, hpb, hyK⟩ := K.exists_mem_interior p
    have hxab : x ∈ 𝒜.overlap a b := ⟨hx.1, hpb⟩
    have hxΩ : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a := ⟨hxab, hx.1, hGΩ hx.2⟩
    have hy : 𝒜.transition a b x = 𝒜.chart b p := rfl
    rw [hcfg'.isSmoothSection.2 a b x hxab, PinnedPerturbation.distSeedOrbit_positiveActionCocycle hT hd hN hxΩ, hy]
    set y := 𝒜.chart b p
    have hyK' : y ∈ K.compactPiece b := interior_subset hyK
    have hsy : (𝒜.chart b).symm y = p := (𝒜.chart b).left_inv hpb
    have hyG : y ∈ K.compactPiece b ∩ (𝒜.chart b).symm ⁻¹' G := ⟨hyK', by simp only [mem_preimage, hsy]; exact hx.2⟩
    have hdU : distSeedOrbit (c.matterField b y) ≤ δ - μ := by
      have := (hμμ b).trans (hμle b y hyG); simp only [F] at this; linarith
    have hn : ‖z'.2.matterField b y - c.matterField b y‖ < μ := norm_lt_of_jetNormSq_lt_sq (f := z'.2.matterField b - c.matterField b) hμ (hj b y hyK').2
    have := Metric.infDist_le_infDist_add_dist (x := z'.2.matterField b y) (y := c.matterField b y) (s := seedOrbit)
    rw [dist_eq_norm] at this
    show distSeedOrbit (z'.2.matterField b y) < δ
    unfold distSeedOrbit
    linarith [show distSeedOrbit (c.matterField b y) = infDist (c.matterField b y) seedOrbit from rfl]

theorem eventually_mem_of_isAdmissibleDomain_of_tendstoSmoothLocally [Fact HasGaugeActionLaws] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (M : CompatibleMetric B) {O : Set (Configuration 𝒜 2 2 RepresentationSpace)} (hO : M.IsAdmissibleDomain O)
    (c : ℕ → Configuration 𝒜 2 2 RepresentationSpace) (g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)) (c₀ : Configuration 𝒜 2 2 RepresentationSpace)
    (hc : ∀ k, M.IsSmoothConfiguration (c k) ∧ B.IsGaugeTransformation (g k)) (hc₀ : M.IsSmoothConfiguration c₀)
    (hconv : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => (M.applyGauge (g k) (c k)).potential a) (c₀.potential a) ∧
      TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => (M.applyGauge (g k) (c k)).matterField a) (c₀.matterField a)) (h0 : c₀ ∈ O) :
    ∀ᶠ k in atTop, c k ∈ O := by
  obtain ⟨K, ε, hε, hK⟩ := hO.exists_nhds_subset (0, c₀) ⟨trivial, h0⟩ hc₀
  have hev : ∀ᶠ k in atTop, ∀ a, ∀ y ∈ K.compactPiece a,
      jetNormSq 1 ((M.applyGauge (g k) (c k)).potential a - c₀.potential a) y < ε ∧ jetNormSq 1 ((M.applyGauge (g k) (c k)).matterField a - c₀.matterField a) y < ε := by
    refine Filter.eventually_all.2 fun a => ?_
    filter_upwards [eventually_jetNormSq_sub_lt_of_tendstoSmoothLocally (hconv a).1 (K.isCompact a) (K.subset_chartTarget a) hε,
      eventually_jetNormSq_sub_lt_of_tendstoSmoothLocally (hconv a).2 (K.isCompact a) (K.subset_chartTarget a) hε] with k h1 h2 y hy
    exact ⟨h1 y hy, h2 y hy⟩
  filter_upwards [hev] with k hk
  have hcg : M.IsSmoothConfiguration (M.applyGauge (g k) (c k)) := (gaugeActionLaws_zero M).isSmoothConfiguration_gaugeTransform (hc k).2 (hc k).1
  have hm := hK (0, M.applyGauge (g k) (c k)) hcg (by simpa using hε) hk
  have heq : M.IsGaugeEquivalent (M.applyGauge (g k) (c k)) (c k) :=
    (gaugeActionLaws_zero M).isGaugeEquivalent_equivalence.symm ⟨g k, (hc k).2, fun a x _ => rfl, fun a x _ => rfl⟩
  exact (hO.mem_of_isGaugeEquivalent 0 _ (c k) hm hcg heq).2

theorem isNearSeedOrbit_of_tendstoSmoothLocally {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) (c : ℕ → Configuration 𝒜 2 2 RepresentationSpace)
    (g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)) (c₀ : Configuration 𝒜 2 2 RepresentationSpace) (hg : ∀ k, B.IsGaugeTransformation (g k))
    (hconv : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => (S.metric.applyGauge (g k) (c k)).matterField a) (c₀.matterField a))
    {G : Set X} {δ δ' : ℝ} (hδ : δ' < δ) (h : ∀ k, S.IsNearSeedOrbit (c k) G δ') : S.IsNearSeedOrbit c₀ G δ := by
  intro a x hx
  refine lt_of_le_of_lt (le_of_forall_pos_lt_add fun η hη => ?_) hδ
  obtain ⟨k, hk⟩ := (eventually_jetNormSq_sub_lt_of_tendstoSmoothLocally (hconv a) isCompact_singleton (singleton_subset_iff.2 hx.1)
    (pow_pos hη 2)).exists
  have hn : ‖(S.metric.applyGauge (g k) (c k)).matterField a x - c₀.matterField a x‖ < η :=
    norm_lt_of_jetNormSq_lt_sq (f := (S.metric.applyGauge (g k) (c k)).matterField a - c₀.matterField a) hη (hk x rfl)
  have hd : distSeedOrbit ((S.metric.applyGauge (g k) (c k)).matterField a x) < δ' := by
    show distSeedOrbit (bifundamentalDoubletFirstRep.groupAction (g k a x) ((c k).matterField a x)) < δ'
    rw [(hT.distSeedOrbit_invariant _).1 _ ((hg k).mem_unitary a x hx.1)]
    exact h k a x hx
  have := Metric.infDist_le_infDist_add_dist (x := c₀.matterField a x) (y := (S.metric.applyGauge (g k) (c k)).matterField a x) (s := seedOrbit)
  rw [dist_eq_norm, norm_sub_rev] at this
  unfold distSeedOrbit at hd ⊢
  linarith
end
end MonopoleEquations.CollarDomainCover
