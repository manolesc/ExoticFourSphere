import MonopoleEquations.ThinTubeGluing.TensorConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.SeedOrbitConjugation
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def conjConfiguration (c : Configuration 𝒜 2 2 RepresentationSpace) : Configuration 𝒜 2 2 RepresentationSpace := ⟨fun a x => tensorConj (c.potential a x), fun a x => seedOrbitConj (c.matterField a x)⟩

theorem exists_ball_gaugeTransform_eq_seedPotential {S : ConformalStructureData B} {O : Set X} {c : Configuration 𝒜 2 2 RepresentationSpace} (hF : S.IsLocallySeedEquivalent O c) (a : Fin 𝒜.numCharts)
    {y : RealFourSpace} (hy : y ∈ 𝒜.chartTargetOver O a) : ∃ r > 0, ∃ g : RealFourSpace → GaugeAmbientAlgebra 2 2, ball y r ⊆ 𝒜.chartTargetOver O a ∧ IsSmoothUnitaryOn g (ball y r) ∧
      ∀ z ∈ ball y r, gaugeTransform (S.metric.frame a) g (c.potential a) z = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z ∧
        bifundamentalDoubletFirstRep.groupAction (g z) (c.matterField a z) = firstRepBasePointAtOne :=
  hF.locallyGaugeEquivalent_seed a y hy

theorem eq_groupAction_star_basePoint {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) {v : RepresentationSpace} (h : bifundamentalDoubletFirstRep.groupAction g v = firstRepBasePointAtOne) :
    v = bifundamentalDoubletFirstRep.groupAction (star g) firstRepBasePointAtOne := by
  rw [← h, groupAction_groupAction, Unitary.star_mul_self_of_mem hg, groupAction_one]

theorem exists_unitary_matterField_eq_groupAction_basePoint {S : ConformalStructureData B} {O : Set X} {c : Configuration 𝒜 2 2 RepresentationSpace} (hF : S.IsLocallySeedEquivalent O c) (a : Fin 𝒜.numCharts)
    {y : RealFourSpace} (hy : y ∈ 𝒜.chartTargetOver O a) : ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), c.matterField a y = bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne := by
  obtain ⟨r, hr, g, -, hg, hz⟩ := exists_ball_gaugeTransform_eq_seedPotential hF a hy
  have hu := hg.mem_unitary y (mem_ball_self hr)
  exact ⟨star (g y), Unitary.star_mem hu, eq_groupAction_star_basePoint hu (hz y (mem_ball_self hr)).2⟩

theorem contDiffOn_prodStarSnd {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => prodStarSnd (g z)) U := prodStarSndEquiv.contDiff.comp_contDiffOn hg

theorem isSmoothUnitaryOn_involution {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) : IsSmoothUnitaryOn (fun z => prodStarSnd (g z)) U :=
  ⟨contDiffOn_prodStarSnd hg.contDiffOn, fun z hz => involution_mem_unitary (hg.mem_unitary z hz)⟩

theorem contDiffOn_groupAction_basePoint {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => bifundamentalDoubletFirstRep.groupAction (g z) firstRepBasePointAtOne) U :=
  (MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn hg).clm_apply contDiffOn_const

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem contDiffOn_star {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => star (g z)) U := by
  have h1 := hg.fst
  have h2 := hg.snd
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun i => ?_) (contDiffOn_pi.2 fun i => ?_)
  · exact (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp_contDiffOn (contDiffOn_pi.1 h1 i)
  · exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn (contDiffOn_pi.1 h2 i)

theorem norm_eq_one_of_mem_unitary {p : ℍ} (hp : p ∈ unitary ℍ) : ‖p‖ = 1 := by
  have h : Quaternion.normSq p = 1 := by
    have := congrArg (fun q : ℍ => q.re) (Unitary.star_mul_self_of_mem hp)
    rw [Quaternion.star_mul_self] at this
    simpa using this
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg p]

theorem fst_mem_unitary_and_gaugePart_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : k.1 ∈ unitary ℍ ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff] at hk
  exact ⟨Unitary.mem_iff.2 ⟨congrArg Prod.fst hk.1, congrArg Prod.fst hk.2⟩,
    Unitary.mem_iff.2 ⟨congrArg (fun k : SpinGaugeMonoid 2 2 => k.2.2) hk.1, congrArg (fun k : SpinGaugeMonoid 2 2 => k.2.2) hk.2⟩⟩

theorem isOpen_overlap (𝒜 : FiniteAtlas X) (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

theorem isSmoothConfigurationOn_conjConfiguration {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {S : ConformalStructureData B} {O : Set X} {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hF : S.IsLocallySeedEquivalent O c) (hD : B.HasDiagonalTransitions) (hN : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, NormalizesImagI (B.liftedTransition a b x).1) :
    S.metric.IsSmoothConfigurationOn O (conjConfiguration c) where
  contDiffOn_potential a := tensorConj.contDiff.comp_contDiffOn (hF.isConfigurationOver.contDiffOn_potential a)
  contDiffOn_matterField a := by
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨r, hr, g, hsub, hg, hz⟩ := exists_ball_gaugeTransform_eq_seedPotential hF a hy
    refine ⟨ball y r, isOpen_ball, mem_ball_self hr, ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun z => bifundamentalDoubletFirstRep.groupAction (prodStarSnd (star (g z))) firstRepBasePointAtOne) (ball y r) :=
      contDiffOn_groupAction_basePoint (contDiffOn_prodStarSnd (contDiffOn_star hg.contDiffOn))
    refine (h1.mono inter_subset_right).congr fun z hzm => ?_
    have hu := hg.mem_unitary z hzm.2
    show seedOrbitConj (c.matterField a z) = _
    rw [eq_groupAction_star_basePoint hu (hz z hzm.2).2, seedOrbitConj_groupAction_basePoint hT (Unitary.star_mem hu)]
  eq_transition_on_overlap a b x hx := by
    obtain ⟨hA, hΦ⟩ := hF.isConfigurationOver.eq_transition_on_overlap a b x hx
    have hdiag : ∀ z ∈ 𝒜.overlap a b, prodStarSnd (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z) = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) z := fun z hz => by
      rw [SpinGaugeMonoid.gaugePart, hD a b z hz]; exact prodStarSnd_diagonal_one _
    refine ⟨?_, ?_⟩
    · show tensorConj (c.potential a x) = transitionPotential (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b) (fun y => tensorConj (c.potential b y)) x
      rw [hA]
      exact tensorConj_transitionPotential _ _ _ _ _ (Filter.eventually_of_mem ((isOpen_overlap 𝒜 a b).mem_nhds hx.1) hdiag)
    · show seedOrbitConj (c.matterField a x) = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) (seedOrbitConj (c.matterField b (𝒜.transition a b x)))
      have hsrc : (𝒜.chart a).symm x ∈ (𝒜.chart b).source := hx.1.2
      have hyb : 𝒜.transition a b x ∈ 𝒜.chartTargetOver O b := by
        refine ⟨(𝒜.chart b).map_source hsrc, ?_⟩
        show (𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)) ∈ O
        rw [(𝒜.chart b).left_inv hsrc]; exact hx.2.2
      obtain ⟨ga, hga, hea⟩ := exists_unitary_matterField_eq_groupAction_basePoint hF a hx.2
      obtain ⟨gb, hgb, heb⟩ := exists_unitary_matterField_eq_groupAction_basePoint hF b hyb
      have hku := fst_mem_unitary_and_gaugePart_mem_unitary (B.liftedTransition_mem_unitary a b x hx.1)
      have hp := norm_eq_one_of_mem_unitary hku.1
      have hk2 : prodStarSnd (B.liftedTransition a b x).2.2 = (B.liftedTransition a b x).2.2 := hdiag x hx.1
      have e1 : bifundamentalDoubletFirstRep.quaternionMul (B.liftedTransition a b x).1 (bifundamentalDoubletFirstRep.groupAction ((B.liftedTransition a b x).2.2 * gb) firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction ga firstRepBasePointAtOne := by
        rw [← groupAction_groupAction, ← heb, ← hea, hΦ]; rfl
      have e2 := quaternionMul_involution_of_eq_groupAction hT hp (hN a b x hx) (mul_mem hku.2 hgb) hga e1
      rw [involution_mul, hk2] at e2
      rw [hea, heb, seedOrbitConj_groupAction_basePoint hT hga, seedOrbitConj_groupAction_basePoint hT hgb, ← e2, ← groupAction_groupAction]; rfl

theorem isLocallySeedEquivalent_conjConfiguration {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {S : ConformalStructureData B} {O : Set X} {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hF : S.IsLocallySeedEquivalent O c) (hD : B.HasDiagonalTransitions) (hN : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, NormalizesImagI (B.liftedTransition a b x).1) :
    S.IsLocallySeedEquivalent O (conjConfiguration c) where
  isConfigurationOver := isSmoothConfigurationOn_conjConfiguration hT hF hD hN
  locallyGaugeEquivalent_seed a y hy := by
    obtain ⟨r, hr, g, hsub, hg, hz⟩ := exists_ball_gaugeTransform_eq_seedPotential hF a hy
    refine ⟨r, hr, fun z => prodStarSnd (g z), hsub, isSmoothUnitaryOn_involution hg, fun z hz' => ⟨?_, ?_⟩⟩
    · show gaugeTransform (S.metric.frame a) (fun z => prodStarSnd (g z)) (fun x => tensorConj (c.potential a x)) z = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z
      rw [← tensorConj_gaugeTransform, (hz z hz').1, tensorConj_seedPotential]
    · show bifundamentalDoubletFirstRep.groupAction (prodStarSnd (g z)) (seedOrbitConj (c.matterField a z)) = firstRepBasePointAtOne
      have hu := hg.mem_unitary z hz'
      rw [eq_groupAction_star_basePoint hu (hz z hz').2, seedOrbitConj_groupAction_basePoint hT (Unitary.star_mem hu), groupAction_groupAction, ← involution_mul,
        Unitary.mul_star_self_of_mem hu, involution_one, groupAction_one]

theorem isLocallySeedEquivalent_seedConfiguration {S : ConformalStructureData B} {Ω O : Set X} (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (hc : S.metric.IsSmoothConfigurationOn Ω ⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩) :
    S.IsLocallySeedEquivalent O ⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩ where
  isConfigurationOver := ⟨fun a => (hc.contDiffOn_potential a).mono fun x hx => ⟨hx.1, hOΩ hx.2⟩,
    fun a => (hc.contDiffOn_matterField a).mono fun x hx => ⟨hx.1, hOΩ hx.2⟩,
    fun a b x hx => hc.eq_transition_on_overlap a b x ⟨hx.1, hx.2.1, hOΩ hx.2.2⟩⟩
  locallyGaugeEquivalent_seed a y hy := by
    have hUO : IsOpen (𝒜.chartTargetOver O a) := (𝒜.chart a).isOpen_inter_preimage_symm hO
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hUO y hy
    refine ⟨r, hr, fun _ => 1, hsub, ⟨contDiffOn_const, fun _ _ => one_mem _⟩, fun z _ => ⟨?_, ?_⟩⟩
    · exact gaugeTransform_one _ _ z
    · exact groupAction_one firstRepBasePointAtOne
end

end MonopoleEquations.SeedOrbitConjugation
