import MonopoleEquations.APrioriEstimates.ResidualPointwiseBounds
import MonopoleEquations.APrioriEstimates.GaugeInvariantNorms
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

structure IntegralEstimateHypotheses (S : ConformalStructureData B) (Ω Y : Set X) (ζ lam : X → ℝ) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace))
    (C j R K₁ W ε v δ₁ δ δ₀ : ℝ) (n : RepresentationSpace → RankTwoGaugeAlgebra) (c : Configuration 𝒜 2 2 RepresentationSpace) : Prop where
  aPrioriHypotheses : S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v δ₁
  radius_le_pinnedRadius : δ ≤ δ₁
  radius_le_tubeRadius : δ ≤ δ₀
  mem_domain : c ∈ S.nearSeedDomain δ
  isSolution : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c
  tube : OrbitTubularNeighborhood δ₀ n
  two_le_order : 2 ≤ j
  pinnedRadius_le_one : δ₁ ≤ 1
  pinnedRadius_pos : 0 < δ₁

theorem finiteAtlas_properties [h : Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := h.out 𝒜

namespace IntegralEstimateHypotheses
variable {S : ConformalStructureData B} {Ω Y : Set X} {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)}
  {C j R K₁ W ε v δ₁ δ δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {c : Configuration 𝒜 2 2 RepresentationSpace}
  (H : IntegralEstimateHypotheses S Ω Y ζ lam Xp C j R K₁ W ε v δ₁ δ δ₀ n c)
include H

theorem admissible : S.Admissible Ω := H.aPrioriHypotheses.quantitativeControl.qualitative
theorem eps_nonneg : 0 ≤ ε := H.aPrioriHypotheses.nonneg_and_add_le_mul.1
theorem volumeBound_nonneg : 0 ≤ v := le_trans ENNReal.toReal_nonneg H.aPrioriHypotheses.quantitativeControl.volume_cutoff_ne_one_le
theorem eps_le_pinchingRadius : ε ≤ δ₁ := by
  have h := H.aPrioriHypotheses.nonneg_and_add_le_mul.2
  have hW := H.aPrioriHypotheses.pos_and_le_one
  have := H.volumeBound_nonneg
  have := H.pinnedRadius_pos
  nlinarith
theorem eps_le_one : ε ≤ 1 := H.eps_le_pinchingRadius.trans H.pinnedRadius_le_one
theorem continuous_depth : Continuous S.depth := H.admissible.contMDiff_depth.continuous
theorem mem_domain_of_neg_one_le_depth {p : X} (hp : -1 ≤ S.depth p) : p ∈ Ω :=
  H.admissible.tsupport_cutoff_subset (subset_tsupport _ (by simp [H.admissible.cutoff_eq_one_of_neg_one_le_depth p hp]))
theorem tsupport_weight_subset_domain : tsupport ζ ⊆ Ω := fun p hp => by
  have h1 : S.cutoff p = 1 := (H.aPrioriHypotheses.quantitativeControl.seedCutoff_eventuallyEq_one p hp).self_of_nhds
  exact H.admissible.tsupport_cutoff_subset (subset_tsupport _ (by simp [h1]))
theorem mem_domain_of_lam_ne_one (p : X) (hp : lam p ≠ 1) : p ∈ Ω := by
  by_contra h
  have : ¬ (-1 ≤ S.depth p) := fun h' => h (H.mem_domain_of_neg_one_le_depth h')
  have := H.two_le_order
  exact hp (H.aPrioriHypotheses.isCouplingBoost.eq_one_of_depth_le p (by linarith))
theorem mem_boundedDepthSet_of_depth_le {p : X} (hp : S.depth p ≤ R) : p ∈ Y := H.aPrioriHypotheses.quantitativeControl.sublevel_subset p hp
theorem level_add_ten_le_maxDepth : j + 10 ≤ R := H.aPrioriHypotheses.add_ten_le
theorem isSmoothConfiguration : S.metric.IsSmoothConfiguration c := H.mem_domain.1

theorem isOpen_setOf_depth_pos : IsOpen {p | 0 < S.depth p} := isOpen_lt continuous_const H.continuous_depth
theorem setOf_depth_pos_subset_domain : {p | 0 < S.depth p} ⊆ Ω := fun p hp => H.mem_domain_of_neg_one_le_depth (by simp only [mem_ofPred_eq] at hp; linarith)
theorem isNearSeedOrbit_setOf_depth_pos : S.IsNearSeedOrbit c {p | 0 < S.depth p} δ := fun a x hx =>
  H.mem_domain.2 a x ⟨hx.1, le_of_lt (show 0 < S.depth ((𝒜.chart a).symm x) from hx.2)⟩

theorem isPinnedSolutionOn_setOf_depth_pos [Fact AtlasPropertiesHold] [Fact PinnedPerturbationAdmissible] : S.IsPinnedSolutionOn n 1 lam {p | 0 < S.depth p} c := by
  have hpath : IsSmoothStructureFamily fun _ : ℝ => S :=
    ⟨fun a => (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2),
      H.admissible.contMDiff_conformalFactor.comp contMDiff_snd, H.admissible.contMDiff_cutoff.comp contMDiff_snd, H.admissible.contMDiff_depth.comp contMDiff_snd⟩
  obtain ⟨-, -, -, -, hl⟩ := (Fact.out : PinnedPerturbationAdmissible) δ₀ n H.tube X 𝒜 B (fun _ => S) Ω (fun _ => (1 : ℝ))
    (fun _ => lam) hpath (fun _ => H.admissible) contDiff_const (H.aPrioriHypotheses.isCouplingBoost.contMDiff.comp contMDiff_snd)
    (fun _ p hp => H.mem_domain_of_lam_ne_one p hp)
  refine hl 0 Xp c _ H.isOpen_setOf_depth_pos (fun a x hx => ?_) H.isSolution
  filter_upwards [((finiteAtlas_properties 𝒜).isOpen_chartImage _ H.isOpen_setOf_depth_pos a).mem_nhds hx] with y hy
  exact H.aPrioriHypotheses.isInteriorPerturbation.eq_zero_of_far a y hy.1 _
    (Or.inr (by have : 0 < S.depth ((𝒜.chart a).symm y) := hy.2; show -3 ≤ S.depth ((𝒜.chart a).symm y); linarith))

theorem exists_unitaryGauge_and_interpolated_configuration [Fact AtlasPropertiesHold] [Fact PinnedPerturbationAdmissible] [Fact GlobalUnitaryGaugePatching] : ∃ (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace),
    S.IsUnitaryGaugeOver c {p | 0 < S.depth p} δ₀ α φ ∧
    (∀ a, IsUnitaryGaugeSolution (S.metric.frame a) (𝒜.chartTargetOver {p | 0 < S.depth p} a) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) (α a) (φ a)) ∧
    (∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a, ‖φ a x‖ < δ) ∧
    ∃ c' : Configuration 𝒜 2 2 RepresentationSpace, S.metric.IsSmoothConfiguration c' ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x = 1 →
        c'.potential a x = c.potential a x ∧ c'.matterField a x = c.matterField a x) ∧
      ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • α a y)
        fun y => firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • φ a y := by
  have hN : S.IsNearSeedOrbit c {p | 0 < S.depth p} δ₀ := fun a x hx => (H.isNearSeedOrbit_setOf_depth_pos a x hx).trans_le H.radius_le_tubeRadius
  obtain ⟨α, φ, hugf, hsol, hpatch⟩ := (Fact.out : GlobalUnitaryGaugePatching) δ₀ n H.tube X 𝒜 B S Ω H.admissible c _ H.isSmoothConfiguration
    H.isOpen_setOf_depth_pos H.setOf_depth_pos_subset_domain hN
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => stepCutoff (j + 1) (S.depth p)) :=
    Real.smoothTransition.contDiff.comp_contMDiff (contMDiff_const.sub H.admissible.contMDiff_depth)
  have hts : tsupport (fun p => 1 - stepCutoff (j + 1) (S.depth p)) ⊆ {p | 0 < S.depth p} := by
    refine (tsupport_subset_of_isClosed (isClosed_le continuous_const H.continuous_depth) (F := {p | j + 1 ≤ S.depth p})
      fun p hp => ?_).trans fun p hp => ?_
    · by_contra h
      simp only [mem_ofPred_eq, not_le] at h
      exact hp (by rw [stepCutoff_eq_one_of_le h.le]; ring)
    · simp only [mem_ofPred_eq] at hp ⊢; linarith [H.two_le_order]
  obtain ⟨c', h1, h2, h3⟩ := hpatch _ hsm hts
  refine ⟨α, φ, hugf, hsol lam (fun p hp => ⟨H.admissible.cutoff_eq_one_of_neg_one_le_depth p (by simp only [mem_ofPred_eq] at hp; linarith),
    H.aPrioriHypotheses.isCouplingBoost.one_le p⟩) H.isPinnedSolutionOn_setOf_depth_pos, fun a x hx => ?_, c', h1, h2, h3⟩
  rw [(hugf.norm_lt_and_norm_eq_distSeedOrbit a x hx).2]; exact H.isNearSeedOrbit_setOf_depth_pos a x hx

end IntegralEstimateHypotheses
end

end LocalIntegralEstimate
end MonopoleEquations
