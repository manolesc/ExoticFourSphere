import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.ThinTubeGluing.PerturbedSolutionUniqueness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalSolutionFamilies

variable {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {θ₀ δ₂ δc K R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} {θe Rc : ℝ} {I : Type}
  {y : I → Fin 4 → ℝ} {z c' : I → ℂ → FieldSpace} {J r θ' ρ₀ ρ₁ θ₁ : ℝ} {Z : I → ℂ → FieldSpace} {w : I → ℂ → MatterSpace → EquationSpace}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}
  {T : TubeCoveringChart S.metric Ω L ρ} {lam : X → ℝ} {δ θ : ℝ}

theorem contDiffOn_pullbackConfig [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] (hE : T.HasAprioriEstimates n lam δ K 4 θ₀ θ) {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hcfg : S.metric.IsSmoothConfiguration c) : ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube ρ) := by
  have hD : B.HasDiagonalTransitions := hE.isAdapted.admissible.hasDiagonalTransitions
  have hov := ((@Fact.out LocalNotionsUnivIffAndRestrict _) S.metric firstRepCouplings c c).1.mpr hcfg
  have := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hD).2.2.2.2.1 univ isOpen_univ
  exact (this.2.2.2 c hov).1.mono fun x hx => ⟨hx, mem_univ _⟩

theorem exists_localSolutionFamilies_of_hasAprioriEstimates [Fact TubeChartPushforwardExists] [Fact ExistsPushforwardPerturbation] [Fact GluedSolutionExists] [Fact RightHandSideProperties] [Fact RotatingSeedProperties] [Fact RotatingSeedClassPositive] [Fact TubeChartPullbackOperatorProperties]
    [Fact LocalNotionsUnivIffAndRestrict] [Fact HasGaugeActionLaws] [Fact GaugeInvarianceProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact PinnedPerturbationAdmissible] [Fact RealizationExistsAndSymmetric]
    (hM : ModelGluingData δ₀ n θ₀ δ₂ δc K R₁ R₂ e θe Rc I y z c' J r θ' ρ₀ ρ₁ θ₁ Z w)
    (hE : T.HasAprioriEstimates n lam δ K 4 θ₀ θ) (hδ0 : 0 < δ) (hδ : δ ≤ δc) (hθ : θ ≤ θ₁) :
    ∃ (Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (Xw : I → 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (Re : I → Prop),
      T.SolutionCountHypotheses (S.pinnedPerturbation n 1 lam) Xe δ δ₂ J r I z Xw Re := by
  obtain ⟨hθ0, hmesh, hρ1, hρ⟩ := hasAprioriEstimates_bounds hM hE hθ
  obtain ⟨hR1, hR12, hR2c⟩ := hM.radii_ordered
  obtain ⟨hJρ, hρ0, hcρ, hR1ρ⟩ := hM.tube_length_bounds
  obtain ⟨Xe, Xw, hXe1, hXe2, hXw⟩ := exists_pushforward_perturbations hM hE hθ
  obtain ⟨i₀⟩ := hM.nonempty_index
  have hpath : IsSmoothStructureFamily (fun _ : ℝ => S) :=
    ⟨fun a => (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn fun z hz => hz.2,
      hE.isAdapted.admissible.contMDiff_conformalFactor.comp contMDiff_snd, hE.isAdapted.admissible.contMDiff_cutoff.comp contMDiff_snd, hE.isAdapted.admissible.contMDiff_depth.comp contMDiff_snd⟩
  have hPtN := (Fact.out : PinnedPerturbationAdmissible) δ₀ n hM.orbit_tube X 𝒜 B (fun _ => S) Ω (fun _ => 1) (fun _ => lam) hpath
    (fun _ => hE.isAdapted.admissible) contDiff_const (hE.contMDiff_weight_and_support_subset.1.comp contMDiff_snd) (fun _ p h => hE.contMDiff_weight_and_support_subset.2 p h)
  have hN : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam) := hPtN.1
  have ptE := hXe1 _ hN
  have ptNe : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam + Xe) := by
    have := isEquivariantPointwisePerturbation_const ptE 1
    simpa only [one_smul] using this
  have ptW : ∀ i, IsEquivariantPointwisePerturbation B fun t => S.pinnedPerturbation n 1 lam + Xe + t • Xw i := fun i => (hXw i).1 _ ptNe
  obtain ⟨hdom, hcls, hCptC⟩ := hM.isCompactModuliFamily_of_hasAprioriEstimates X 𝒜 B S Ω L ρ T lam δ K 4 θ₀ θ hδ hE
  have hone : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.IsPushforward R₁ (ρ₁ + 1) (fibreCutoffPolynomial e + t • w i) (Xe + t • Xw i) ∧
      JetBoundedBy 12 (fun _ => 2) (fibreCutoffPolynomial e + t • w i) ∧ T.IsAdmissiblePerturbation 4 θ (Xe + t • Xw i) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (Rc - 1)) a, ∀ v, ‖fderiv ℝ ((Xe + t • Xw i) a x) v‖ ≤ θe := by
    intro i t ht
    have h := (hXw i).2 1 ⟨zero_le_one, le_rfl⟩ t ht
    simp only [one_smul] at h
    exact h
  have hNz : ∀ i (t : ℝ), ∀ x, threeHalvesRadius x ≤ ρ₁ → rhsFromZetaFrame (fibreCutoffPolynomial e + t • w i) x = rhsFromZetaFrame (fibreCutoffPolynomial e) x := fun i t x hx => by
    have := rhsFromZetaFrame_add_smul_eq_of_le (e := e) (hM.model_cutoff i).perturbation_admissible t x hx
    simpa only [one_smul] using this
  refine ⟨Xe, Xw, fun i => ∃ H c₀, T.IsRealization (y i) (Rc - 1) H c₀, ?_⟩
  refine
    { isAdapted := hE.isAdapted
      nonempty := ⟨T.coveringMap 0⟩
      index_eq_zero := hE.deformationPair_index_eq_zero
      conjPreservesOrientation := hE.metric_conjPositive
      radius_lt_and_pos := ⟨by linarith, hM.closeness_radii_pos.1⟩
      contDiff_model := fun i => (hM.model_solution_enumeration.isNormalizedModelSolution i).1.isEquivariantFiniteDefectSolution.contDiff
      perturbation_isEquivariant := ptE
      isEquivariantPointwisePerturbation_indexedPath := ptW
      perturbation_map_bifundamentalSumConj := fun a x v => hPtN.2.1 0 a x v
      isAdmissibleDomain_nearSeed_positiveClass := hdom
      chargeConj_swaps_positiveClassDomain := hcls
      isCompactModuliFamily_modelPath := ?_
      isCompactModuliFamily_indexedPath := ?_
      index_eq_of_isGaugeNearModel := ?_
      isGaugeNearModel_of_isPerturbedSolution := ?_
      exists_irreducible_solution_near_model := ?_
      odd_card_realizable := ?_ }
  · have hpt : IsEquivariantPointwisePerturbation B fun s : ℝ => s • Xe := by
      have := hXe1 0 isEquivariantPointwisePerturbation_zero
      simpa only [zero_add] using this
    refine hCptC (fun s => s • Xe) hpt fun s hs => ?_
    have := ((hXw i₀).2 s hs 0 ⟨le_rfl, zero_le_one⟩).2.2.1
    simpa only [zero_smul, add_zero] using this
  · intro i
    have h := hCptC (fun t => Xe + t • Xw i) ((hXw i).1 Xe hXe2) fun t ht => (hone i t ht).2.2.1
    have he : (fun t : ℝ => S.pinnedPerturbation n 1 lam + Xe + t • Xw i) = fun s => S.pinnedPerturbation n 1 lam + (Xe + s • Xw i) := by
      funext t
      rw [add_assoc]
    rw [he]
    exact h
  · intro c i j hc hi hj
    exact hM.index_eq_of_isGaugeNearModel (T.pullbackConfig c) i j ((contDiffOn_pullbackConfig hE hc).mono fun x hx => show threeHalvesRadius x < ρ by
      have : threeHalvesRadius x < J := hx
      linarith) hi hj
  · intro i t ht c hc hs
    obtain ⟨h1, h2, h3, -⟩ := hone i t ht
    rw [add_assoc] at hs
    obtain ⟨i', hcn, hre, -⟩ := exists_isGaugeNearModel_of_isPerturbedSolution hM hE hδ hθ h1 (hNz i t) h2 h3 hc hs
    exact ⟨i', hre, isGaugeNearModel_mono hcn hM.closeness_radii_pos.2.2⟩
  · intro i ⟨H, c₀, hRe⟩
    obtain ⟨h1, h2, h3, h4⟩ := hone i 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_smul] at h1 h2 h3 h4
    have hPt : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam + (Xe + Xw i)) := by
      have := isEquivariantPointwisePerturbation_const (ptW i) 1
      simpa only [one_smul, add_assoc] using this
    rw [show S.pinnedPerturbation n 1 lam + Xe + Xw i = S.pinnedPerturbation n 1 lam + (Xe + Xw i) from add_assoc _ _ _]
    exact exists_perturbedSolution_near_model_unique_mod_gauge hM hE hδ0 hδ hθ i h1 h2 h3 h4 hPt hRe
  · have hRB := (Fact.out : RealizationExistsAndSymmetric) δ₀ n hM.orbit_tube X 𝒜 B S Ω L ρ T hE.isAdapted (Rc - 1) (by linarith)
    exact hM.model_solution_enumeration.odd_card (fun y' => ∃ H c₀, T.IsRealization y' (Rc - 1) H c₀) hRB.1 fun y' hy' ⟨H, c₀, h⟩ => hRB.2 y' hy' H c₀ h

end LocalSolutionFamilies
end MonopoleEquations
