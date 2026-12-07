import MonopoleEquations.ThinTubeGluing.ConjugateGaugeTransform
import MonopoleEquations.ConnectionsAndCurvature.LocalNotionsOnSubsets
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace TubeZeroLocalization

theorem isSmoothUnitaryOn_of_subset {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {U V : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) (h : V ⊆ U) : IsSmoothUnitaryOn g V :=
  ⟨hg.contDiffOn.mono h, fun x hx => hg.mem_unitary x (h hx)⟩

theorem nonempty_index_of_isModelList {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} {δN δ Rc : ℝ} {I : Type} {y : I → Fin 4 → ℝ}
    {z c' : I → ℂ → FieldSpace} (h : ModelSolutionEnumeration R₁ R₂ e δN δ Rc I y z c') : Nonempty I := by
  by_contra hI
  rw [not_nonempty_iff] at hI
  have := h.odd_card (fun _ => True) trivial (fun _ _ _ => trivial)
  rw [Nat.card_of_isEmpty] at this
  exact Nat.not_odd_zero this

end TubeZeroLocalization

open TubeZeroLocalization in
theorem zerosAreLocalized [Fact ZeroNearModelSolution] [Fact RealizesTypeOfCloseToModel] [Fact RealizationsGaugeEquivalent] [Fact TubeChartPullbackOperatorProperties] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] :
    ZerosNearRealizableModels := by
  intro δ₀ n htube
  have hC : CoverCoordinateDeckProperties := Fact.out
  obtain ⟨δ₁, hδ₁, hLim⟩ := (Fact.out : ZeroNearModelSolution)
  obtain ⟨δ₅, hδ₅, hRea⟩ := (Fact.out : RealizesTypeOfCloseToModel) δ₀ n htube
  refine ⟨min δ₁ δ₅, lt_min hδ₁ hδ₅, ?_⟩
  intro R₁ R₂ e δ₂ δ Rc I y z c' hδ₂ hδ hML hfin K J θ' hJ hθ'
  have hMS : ∀ i, IsNormalizedModelSolution R₁ R₂ e (y i) δ Rc (z i) := fun i => (hML.isNormalizedModelSolution i).1
  obtain ⟨i₀⟩ := nonempty_index_of_isModelList hML
  have hR₁ : 2 ≤ R₁ := (hMS i₀).radius_bounds.1
  choose θR hθR hReaI using fun i => hRea R₁ R₂ e (y i) δ Rc (z i) (hδ.trans (min_le_right _ _)) (hMS i) 9
    (J + 1) θ' (by linarith) hθ'
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_of_finite θR hθR
  have hθ'' : 0 < min (θ' / 2) m := lt_min (by linarith) hm
  obtain ⟨θL, hθL, ρL, k', hL⟩ := hLim R₁ R₂ δ₂ e I (fun i => typeIsotropy (y i)) z hR₁ hδ₂ (hMS i₀).perturbation_admissible
    (fun i => (hMS i).isEquivariantFiniteDefectSolution) hML.exists_equiv_of_solution K 5 (J + 1) (min (θ' / 2) m) 10 hθ''
  refine ⟨min θL 1, lt_min hθL one_pos, max ρL (J + 1), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hStd hSC hmesh hρ c N' δc hδc hcfg hN' hZer hNear
  have hρL : ρL ≤ ρ := by linarith [le_max_left ρL (J + 1)]
  have hJρ : J + 1 < ρ := by linarith [le_max_right ρL (J + 1)]
  have hclose : IsCloseToModel k' θL ρL (rhsFromZetaFrame (fibreCutoffPolynomial e)) L branchedCoverMetric.orthonormalFrame N' :=
    isCloseToModel_of_eqOn hθL.le (hmesh.trans (min_le_left _ _)) (isOpen_tube hC _)
      (by linarith [le_max_left ρL (J + 1)]) hN'
  obtain ⟨i, G, hG, hjet⟩ := hL L ρ N' screwMotionLift (T.pullbackConfig c) hρL hclose (isBoundedTubeZero_of_le hZer (hδc.trans (min_le_left _ _)))
  have hjet' : JetNormLeOn (box 4 (J + 1 - 1)) (9 + 1) (θR i) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G (T.pullbackConfig c) - pullback (z i)) :=
    jetNormLeOn_mono hjet le_rfl ((min_le_right _ _).trans (hmle i))
  obtain ⟨H', c₀', hR', hU', hJ'⟩ := hReaI i X 𝒜 B S Ω L ρ T hStd hJρ (hmesh.trans (min_le_right _ _)) c G δc
    (hδc.trans (min_le_right _ _)) hcfg hNear hG hjet'
  have hJ1 : J + 1 - 1 = J := by ring
  rw [hJ1] at hjet hJ'
  refine ⟨i, ?_, ⟨H', c₀', hR'⟩, ?_⟩
  · refine ⟨G, isSmoothUnitaryOn_of_subset hG.isSmoothUnitaryOn fun x hx => lt_trans (show threeHalvesRadius x < J from hx) (by linarith),
      min (θ' / 2) m, lt_of_le_of_lt (min_le_left _ _) (by linarith), fun x hx => ?_⟩
    have hx' : x ∈ box 4 J := ⟨hx.1.trans (by norm_num), hx.2.1.trans (by norm_num), hx.2.2.trans (by linarith)⟩
    have := hjet x hx' 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at this
  · intro H c₀ hR
    have hRc := (hMS i).radius_bounds
    obtain ⟨g, hg, hgc, γ, hγ, hpG⟩ := (Fact.out : RealizationsGaugeEquivalent) δ₀ n htube X 𝒜 B S Ω L ρ T hSC hStd (Rc - 1)
      (by linarith) (by linarith) (y i) (hMS i).type_mem_typical H' c₀' H c₀ hR' hR
    have hops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hStd.admissible.hasDiagonalTransitions
    have hgpU : IsSmoothUnitaryOn (T.pullbackGauge g) (tube ρ) := (hops.2.2.2.1 g hg).1
    have hcfgU : S.metric.IsSmoothConfigurationOn univ c := (localNotionsUnivIffAndRestrict_holds S.metric (fun _ => 0) c c).1.2 hcfg
    have hpc0 := ((hops.2.2.2.2.1 univ isOpen_univ).2.2.2 c hcfgU).2.2.1 g hg
    have hpc : EqOn (T.pullbackConfig (S.metric.applyGauge g c)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (T.pullbackGauge g) (T.pullbackConfig c)) (tube ρ) :=
      fun x hx => hpc0 ⟨hx, trivial⟩
    have hident := fieldGaugeTransform_star_eqOn_of_factor (Fact.out : DeformationOperatorCalculus) hC hZer.isTubeBackground hZer.solvesOn.1 hγ hgpU hR.isDeckGaugeIntertwiner.isSmoothUnitaryOn hR'.isDeckGaugeIntertwiner.isSmoothUnitaryOn hpG hpc
    refine ⟨g, hg, isUnitaryGaugeOver_gaugeTransform S.metric hg (fun a x hx => (hgc a x hx).2) hU', ?_⟩
    refine jetNormLeOn_congr_of_eqOn hJ' (isOpen_tube hC ρ) (box_subset_tube (by linarith)) fun x hx => ?_
    show fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H' x)) (T.pullbackConfig c) x - pullback (z i) x =
      fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig (S.metric.applyGauge g c)) x - pullback (z i) x
    rw [hident hx]

instance instFactZeroLocalization [Fact ZeroNearModelSolution] [Fact RealizesTypeOfCloseToModel]
    [Fact RealizationsGaugeEquivalent] [Fact TubeChartPullbackOperatorProperties] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] :
    Fact ZerosNearRealizableModels := ⟨zerosAreLocalized⟩

end MonopoleEquations
