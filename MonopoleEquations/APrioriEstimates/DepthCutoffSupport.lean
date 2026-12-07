import MonopoleEquations.APrioriEstimates.APrioriCutoffVolumeBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace APrioriDepthEstimates

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem setIntegral_ball_mul_volumeDensity_le [Fact AtlasPropertiesHold] {G : OrthonormalFrameMetric 𝒜} {Ω : Set X} {p : X} (Q : IsometricBallChart G Ω p) {W K : ℝ}
    (hW : 0 < W) (hmult : Q.MultiplicityBounded W) (hb : FrameBoundedOn Q.frame (ball 0 1) 0 K) {F : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F)
    (hF0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ F a x) {g : RealFourSpace → ℝ}
    (hg : ∀ x ∈ ball (0 : RealFourSpace) 1, g x = 𝒜.globalize F (Q.map x)) :
    ∀ ρ < 1, (∫ x in ball (0 : RealFourSpace) ρ, g x * Q.frame.volumeDensity x) ≤ G.integral F / W := by
  intro ρ hρ
  have hadm : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hu : Continuous (𝒜.globalize F) := hadm.continuous_globalize hF
  have hu0 : ∀ y, 0 ≤ 𝒜.globalize F y := fun y => hF0 _ _ ((𝒜.chart _).map_source (hadm.mem_chart_chartIndex_source y))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hwt := hmult (𝒜.globalize F) hu hu0
  have hvol := volumeDensity_nonneg_and_le_of_frameBoundedOn Q.frame_isSmoothOn hb
  have : IsFiniteMeasure (volume.restrict (ball (0 : RealFourSpace) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hcont : ContinuousOn (fun x => 𝒜.globalize F (Q.map x) * Q.frame.volumeDensity x) (ball 0 1) :=
    (hu.comp_continuousOn Q.continuousOn_map).mul (continuousOn_volumeDensity Q.frame_isSmoothOn)
  have hint : IntegrableOn (fun x => 𝒜.globalize F (Q.map x) * Q.frame.volumeDensity x) (ball 0 1) := by
    refine Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_ball) (M * (24 * K ^ 4))
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx => ?_))
    rw [norm_mul, Real.norm_of_nonneg (hvol x hx).1]
    exact mul_le_mul (hM (Q.map x) (mem_univ _)) (hvol x hx).2 (hvol x hx).1
      ((norm_nonneg _).trans (hM (Q.map x) (mem_univ _)))
  have h1 : (∫ x in ball (0 : RealFourSpace) ρ, g x * Q.frame.volumeDensity x) =
      ∫ x in ball (0 : RealFourSpace) ρ, 𝒜.globalize F (Q.map x) * Q.frame.volumeDensity x :=
    setIntegral_congr_fun measurableSet_ball fun x hx => by
      rw [hg x (ball_subset_ball hρ.le hx)]
  have h2 : (∫ x in ball (0 : RealFourSpace) ρ, 𝒜.globalize F (Q.map x) * Q.frame.volumeDensity x) ≤
      ∫ x in ball (0 : RealFourSpace) 1, 𝒜.globalize F (Q.map x) * Q.frame.volumeDensity x :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_ball).2
      (ae_of_all _ fun x hx => mul_nonneg (hu0 _) (hvol x hx).1))
      (ball_subset_ball hρ.le).eventuallyLE
  rw [h1, le_div_iff₀ hW]
  have : G.integral F = ∫ y, 𝒜.globalize F y ∂G.frameVolumeMeasure := rfl
  rw [this]; nlinarith

theorem le_and_le_of_abs_min_sub_min_le {a b R : ℝ} (h : |min a R - min b R| ≤ 1 / 2) :
    min b R - 1 / 2 ≤ a ∧ (b + 1 / 2 < R → a ≤ b + 1 / 2) := by
  rw [abs_le] at h
  refine ⟨by linarith [min_le_left a R], fun hb => ?_⟩
  have : min b R ≤ b := min_le_left _ _
  by_contra hc
  push Not at hc
  rcases le_total a R with h1 | h1
  · rw [min_eq_left h1] at h; linarith
  · rw [min_eq_right h1] at h; linarith

namespace DepthCutoffSupport
variable (S : ConformalStructureData B)

theorem mem_of_cutoff_eq_one {Ω : Set X} (hok : S.Admissible Ω) {p : X} (h : S.cutoff p = 1) : p ∈ Ω :=
  hok.tsupport_cutoff_subset (subset_tsupport _ (by rw [Function.mem_support, h]; norm_num))

theorem cutoff_eq_one_and_mem_of_neg_two_le_depth {Ω Y : Set X} {ζ : X → ℝ} {C R W ε v : ℝ} (hA : S.QuantitativeControl Ω Y ζ C R W ε v) {p : X}
    (h : -2 ≤ S.depth p) : S.cutoff p = 1 ∧ p ∈ Ω ∧ p ∈ tsupport ζ ∧ ζ p = 1 := by
  have hz := hA.cutoff_eq_one_of_depth_ge p h
  have ht : p ∈ tsupport ζ := subset_tsupport _ (by rw [Function.mem_support, hz]; norm_num)
  have hr : S.cutoff p = 1 := (hA.seedCutoff_eventuallyEq_one p ht).eq_of_nhds
  exact ⟨hr, mem_of_cutoff_eq_one S hA.qualitative hr, ht, hz⟩

theorem tsupport_subset_of_quantitativeControl {Ω Y : Set X} {ζ : X → ℝ} {C R W ε v : ℝ} (hA : S.QuantitativeControl Ω Y ζ C R W ε v) :
    tsupport ζ ⊆ Ω := fun p hp => mem_of_cutoff_eq_one S hA.qualitative (hA.seedCutoff_eventuallyEq_one p hp).eq_of_nhds

theorem tsupport_subset_of_le_depth {Ω : Set X} (hok : S.Admissible Ω) {u : X → ℝ} {a : ℝ} (ha : -1 ≤ a)
    (hu : ∀ p, u p ≠ 0 → a ≤ S.depth p) : tsupport u ⊆ Ω := by
  have hcl : IsClosed {p | a ≤ S.depth p} := isClosed_le continuous_const hok.contMDiff_depth.continuous
  have : tsupport u ⊆ {p | a ≤ S.depth p} := closure_minimal (fun p hp => hu p hp) hcl
  exact fun p hp => mem_of_cutoff_eq_one S hok (hok.cutoff_eq_one_of_neg_one_le_depth p (le_trans ha (this hp)))

theorem mem_of_apply_ne_one {Ω : Set X} (hok : S.Admissible Ω) {lam : X → ℝ} {j R K₁ : ℝ} (hj : 2 ≤ j)
    (hl : S.IsCouplingBoost lam j R K₁) : ∀ p, lam p ≠ 1 → p ∈ Ω := by
  intro p hp
  by_contra hc
  apply hp
  refine hl.eq_one_of_depth_le p ?_
  by_contra h2
  push Not at h2
  exact hc (mem_of_cutoff_eq_one S hok (hok.cutoff_eq_one_of_neg_one_le_depth p (by linarith)))

theorem isPinnedSolutionOn_of_isPerturbedSolution [Fact PinnedPerturbationAdmissible] [Fact AtlasPropertiesHold] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (ht : OrbitTubularNeighborhood δ₀ n) {Ω : Set X}
    {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} {C ε : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace} {O : Set X}
    (hok : S.Admissible Ω) (hlam : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam) (hlΩ : ∀ p, lam p ≠ 1 → p ∈ Ω)
    (hX : S.IsInteriorPerturbation ζ Xp C ε) (hsol : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c) (hO : IsOpen O)
    (hO3 : ∀ p ∈ O, -3 ≤ S.depth p) : S.IsPinnedSolutionOn n 1 lam O c := by
  have hadm : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hpath : IsSmoothStructureFamily (fun _ : ℝ => S) :=
    ⟨fun a => (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2),
      hok.contMDiff_conformalFactor.comp contMDiff_snd, hok.contMDiff_cutoff.comp contMDiff_snd, hok.contMDiff_depth.comp contMDiff_snd⟩
  have hP := (Fact.out : PinnedPerturbationAdmissible) δ₀ n ht X 𝒜 B (fun _ => S) Ω (fun _ => 1) (fun _ => lam) hpath
    (fun _ => hok) contDiff_const (hlam.comp contMDiff_snd) (fun _ => hlΩ)
  refine hP.2.2.2.2 0 Xp c O hO (fun a x hx => ?_) hsol
  filter_upwards [(hadm.isOpen_chartImage O hO a).mem_nhds hx] with y hy
  exact hX.eq_zero_of_far a y hy.1 _ (Or.inr (hO3 _ hy.2))

end DepthCutoffSupport

theorem aPrioriHypotheses_mono {S : ConformalStructureData B} {Ω Y : Set X} {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)}
    {C j R K₁ K₁' W ε v η η' : ℝ} (h : S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v η) (hη : η ≤ η')
    (hK : K₁' ≤ K₁) : S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁' W ε v η' where
  quantitativeControl := h.quantitativeControl
  add_ten_le := h.add_ten_le
  pos_and_le_one := h.pos_and_le_one
  nonneg_and_add_le_mul := ⟨h.nonneg_and_add_le_mul.1, h.nonneg_and_add_le_mul.2.trans (mul_le_mul_of_nonneg_right hη h.pos_and_le_one.1.le)⟩
  isCouplingBoost := ⟨h.isCouplingBoost.contMDiff, h.isCouplingBoost.one_le, h.isCouplingBoost.eq_one_of_depth_le, fun a x hx => le_trans
    (mul_le_mul_of_nonneg_right hK (by positivity)) (h.isCouplingBoost.bound_le_sq a x hx)⟩
  isInteriorPerturbation := h.isInteriorPerturbation

end APrioriDepthEstimates
end MonopoleEquations
