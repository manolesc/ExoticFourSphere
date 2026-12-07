import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.ThinTubeGluing.PerturbedSolutionGaugeTransform
import MonopoleEquations.ThinTubeGluing.PushforwardPerturbations
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalSolutionFamilies

theorem star_smul_quaternion (c : ℝ) (x : ℍ) : star (c • x) = c • star x := by
  ext <;> simp

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨star_smul_quaternion⟩

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) :=
  (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff

theorem isSmoothUnitaryOn_star {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨contDiff_star.comp_contDiffOn hg.contDiffOn, fun x hx => Unitary.star_mem (hg.mem_unitary x hx)⟩

theorem isSmoothUnitaryOn_mono {U V : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) (h : V ⊆ U) : IsSmoothUnitaryOn g V :=
  ⟨hg.contDiffOn.mono h, fun x hx => hg.mem_unitary x (h hx)⟩

theorem sub_one_rpow_two_thirds_rpow_three_halves {ρ : ℝ} (h : 0 ≤ ρ - 1) : ((ρ - 1) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ρ - 1 := by
  rw [← Real.rpow_mul h]; norm_num

theorem exteriorDeriv_selfDualForm_eq_zero {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) : distSeedOrbit firstRepBasePointAtOne = 0 := by
  have h0 : (0 : RepresentationSpace) ∈ normalSlice := fun ξ => inner_zero_right _
  have := (hT.apply_seed_add_of_mem_normalSlice 0 h0 (by simpa using hT.radius_pos_and_le.1)).2
  simpa using this

variable {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {θ₀ δ₂ δc K R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} {θe Rc : ℝ} {I : Type}
  {y : I → Fin 4 → ℝ} {z c' : I → ℂ → FieldSpace} {J r θ' ρ₀ ρ₁ θ₁ : ℝ} {Z : I → ℂ → FieldSpace} {w : I → ℂ → MatterSpace → EquationSpace}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}
  {T : TubeCoveringChart S.metric Ω L ρ} {lam : X → ℝ} {δ θ : ℝ}

theorem exists_perturbedSolution_near_model_unique_mod_gauge [Fact GluedSolutionExists] [Fact RightHandSideProperties] [Fact RotatingSeedProperties] [Fact RotatingSeedClassPositive] [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact HasGaugeActionLaws]
    [Fact GaugeInvarianceProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    (hM : ModelGluingData δ₀ n θ₀ δ₂ δc K R₁ R₂ e θe Rc I y z c' J r θ' ρ₀ ρ₁ θ₁ Z w)
    (hE : T.HasAprioriEstimates n lam δ K 4 θ₀ θ) (hδ0 : 0 < δ) (hδ : δ ≤ δc) (hθ : θ ≤ θ₁) (i : I) {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)}
    (hPush : T.IsPushforward R₁ (ρ₁ + 1) (fibreCutoffPolynomial e + w i) Xp) (hZB : JetBoundedBy 12 (fun _ => 2) (fibreCutoffPolynomial e + w i))
    (hX : T.IsAdmissiblePerturbation 4 θ Xp) (hder : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (Rc - 1)) a, ∀ v, ‖fderiv ℝ (Xp a x) v‖ ≤ θe)
    (hPt : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam + Xp)) {H : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₀ : Configuration 𝒜 2 2 RepresentationSpace}
    (hRe : T.IsRealization (y i) (Rc - 1) H c₀) :
    ∃ z₁ ∈ T.positiveClassDomain δ δ₂, IsGaugeNearModel J r (T.pullbackConfig z₁) (z i) ∧ S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) z₁ ∧ S.metric.HasTrivialStabilizer z₁ ∧
      S.metric.IsRegular firstRepCouplings (S.pinnedPerturbation n 1 lam + Xp) z₁ ∧ ∀ c ∈ T.positiveClassDomain δ δ₂, IsGaugeNearModel J r (T.pullbackConfig c) (z i) →
        S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c → S.metric.IsGaugeEquivalent z₁ c := by
  obtain ⟨hθ0, hmesh, hρ1, hρ⟩ := hasAprioriEstimates_bounds hM hE hθ
  obtain ⟨hR1, hR12, hR2c⟩ := hM.radii_ordered
  obtain ⟨hJρ, hρ0, hcρ, hR1ρ⟩ := hM.tube_length_bounds
  have hMS := (hM.model_solution_enumeration.isNormalizedModelSolution i).1
  have hcut := hM.model_cutoff i
  have hFar : S.PairingHypotheses Ω (T.farZone (Rc - 1)) lam Xp θ₀ :=
    hE.pairingHypotheses_of_norm_fderiv_le (Rc - 1) (by linarith) Xp hPush.isEquivariantPointwise fun a x hx v => (hder a x hx v).trans hM.perturbation_size_bounds.2.1
  have hZP : AnnularEquivariantPerturbation R₁ (ρ₁ + 1) (fibreCutoffPolynomial e) := (Fact.out : RightHandSideProperties).2.1 R₁ R₂ R₁ (ρ₁ + 1) (fibreCutoffPolynomial e) le_rfl
    (by linarith) hM.cutoff_admissible
  obtain ⟨z₁, hG, hpc, hdU⟩ := (Fact.out : GluedSolutionExists) δ₀ n hM.orbit_tube X 𝒜 B S Ω L ρ T lam Xp θ₀ R₁ e (y i) δc Rc θe ρ₁
    (z i) (Z i) (w i) H c₀ J θ' hMS.type_mem_typical hE.isAdapted hM.near_radius_pos_le_tolerance.2 hM.closeness_radii_pos.2.1.le (hmesh.trans (hθ.trans hM.mesh_bound_pos.2.1))
    (by linarith) hJρ (by linarith) hE.weight_comp_coveringMap_eq_one hFar hZP hcut hPush hRe
  have hconn : ConnectedSpace X := by haveI := hE.simplyConnected; infer_instance
  obtain ⟨hIrr, hReg⟩ := hM.irreducible_regular_of_isGluedSolution i X 𝒜 B S Ω L ρ T hconn hE.deformationPair_index_eq_zero lam Xp H c₀ z₁ hG
  refine ⟨z₁, ⟨⟨hG.isPerturbedSolution.1, fun a x hx => ?_⟩, ?_⟩, ?_, hG.isPerturbedSolution, hIrr, hReg, ?_⟩
  · have h1 : 1 / θ < T.radius ((𝒜.chart a).symm x) := (hE.depth_nonneg_of_near_end_and_radius_gt _).2 hx.2
    rw [hdU a x ⟨hx.1, show ρ₁ + 1 < T.radius ((𝒜.chart a).symm x) by linarith⟩]
    exact hδ0
  · have hρ1' : 0 ≤ ρ - 1 := by linarith
    have hRr : 0 < (ρ - 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hSY := (Fact.out : RotatingSeedProperties) (y i) hMS.type_mem_typical
    have hseed : ∀ u : ℂ, (toBranchedFrame (y i) hyperbolicProductSeed u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange (y i) u) basePointSpinor := by
      intro u
      have := hSY.2.2.1 (complexEmbedding u)
      simpa [pullback, rotatingSeedOfType, complexCoord_complexEmbedding] using this
    have hcont : ContinuousOn (fun u => bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange (y i) u) basePointSpinor)
        {u : ℂ | (ρ - 1) ^ (2 / 3 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ (ρ - 1) ^ (2 / 3 : ℝ)} := by
      have h1 : ContinuousOn (toBranchedFrame (y i) hyperbolicProductSeed)
          {u : ℂ | (ρ - 1) ^ (2 / 3 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ (ρ - 1) ^ (2 / 3 : ℝ)} :=
        hSY.1.continuousOn.mono fun u hu => by
          show u ≠ 0
          intro h0
          have h1 := hu.1
          rw [h0, norm_zero] at h1
          linarith
      have h2 := (orthogonalSumSnd _ _).continuous.comp_continuousOn h1
      refine h2.congr fun u _ => ?_
      simp [orthogonalSumSnd, hseed]
    have hd0 : ∀ u : ℂ, ‖u‖ = (ρ - 1) ^ (2 / 3 : ℝ) → framedDistSeedOrbit (complexEmbedding u) (bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange (y i) u) basePointSpinor) = 0 := by
      intro u _
      have := (Fact.out : RightHandSideProperties).2.2.2.2.2.2.2.2.2.2 (y i) (complexEmbedding u) basePointSpinor
      rw [complexCoord_complexEmbedding] at this
      rw [this]
      exact exteriorDeriv_selfDualForm_eq_zero hM.orbit_tube
    have hY := (Fact.out : RotatingSeedClassPositive) (y i) hMS.type_mem_typical _ δ₂ hRr hM.closeness_width_pos
    have hpow : ((ρ - 1) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ρ - 1 := sub_one_rpow_two_thirds_rpow_three_halves hρ1'
    have hcls := hM.closeness_invariant_of_unitary_gauge _ _ hRr hcont hd0 ρ H (by rw [hpow]; linarith) hRe.isDeckGaugeIntertwiner.isSmoothUnitaryOn hY
    show HasWindingClass 1 ((ρ - 1) ^ (2 / 3 : ℝ)) δ₂ fun u => (T.pullbackConfig z₁ (complexEmbedding u)).snd
    refine hasWindingClass_congr hcls hRr.le fun u hu => ?_
    have hz : ‖threeHalvesPow u‖ = ρ - 1 := by rw [norm_zOf, hu, hpow]
    have hmem : complexEmbedding u ∈ tube ρ := by
      show ‖threeHalvesPow (planeComplexCoord (complexEmbedding u))‖ < ρ
      rw [complexCoord_complexEmbedding, hz]
      linarith
    rw [hpc hmem]
    have hZ : Z i u = toBranchedFrame (y i) hyperbolicProductSeed u := hcut.eq_seed_of_far u (by rw [hz]; linarith)
    simp [fieldGaugeTransform, pullback, complexCoord_complexEmbedding, hZ, hseed]
  · refine ⟨fun x => star (H x), isSmoothUnitaryOn_star (isSmoothUnitaryOn_mono hRe.isDeckGaugeIntertwiner.isSmoothUnitaryOn fun x hx => ?_), 0, hM.closeness_radii_pos.1,
      fun x hx => ?_⟩
    · have : threeHalvesRadius x < J := hx
      show threeHalvesRadius x < ρ
      linarith
    · have hx' : x ∈ tube (J + 1) := by
        have := hx.2.2
        show threeHalvesRadius x < J + 1
        linarith
      rw [hG.fieldGaugeTransform_eq_pullback x hx', sub_self, norm_zero]
  · intro c hc hcn hs
    have hNz : ∀ x, threeHalvesRadius x ≤ ρ₁ → rhsFromZetaFrame (fibreCutoffPolynomial e + w i) x = rhsFromZetaFrame (fibreCutoffPolynomial e) x := fun x hx => by
      have := rhsFromZetaFrame_add_smul_eq_of_le (e := e) hcut.perturbation_admissible 1 x hx
      simpa only [one_smul] using this
    obtain ⟨i', hcn', -, hall⟩ := exists_isGaugeNearModel_of_isPerturbedSolution hM hE hδ hθ hPush hNz hZB hX hc hs
    have hD : B.HasDiagonalTransitions := hE.isAdapted.admissible.hasDiagonalTransitions
    have hcfg : S.metric.IsSmoothConfiguration c := hc.1.1
    have hsm : ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube J) := by
      have hov := ((@Fact.out LocalNotionsUnivIffAndRestrict _) S.metric firstRepCouplings c c).1.mpr hcfg
      have := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hD).2.2.2.2.1 univ isOpen_univ
      exact (this.2.2.2 c hov).1.mono fun x hx =>
        ⟨show threeHalvesRadius x < ρ by have : threeHalvesRadius x < J := hx; linarith, mem_univ _⟩
    have hii : i' = i := hM.index_eq_of_isGaugeNearModel (T.pullbackConfig c) i' i hsm (isGaugeNearModel_mono hcn' (by linarith [hM.closeness_radii_pos.2.2, hM.closeness_radii_pos.1])) hcn
    subst hii
    obtain ⟨g, hg, hU, hJet⟩ := hall H c₀ hRe
    have h1 := hM.isGaugeEquivalent_of_isGluedSolution _ X 𝒜 B S Ω L ρ T hconn lam Xp H c₀ z₁ hG (S.metric.applyGauge g c) (isPerturbedSolution_gaugeTransform hPt hs hg) hU hJet
    have hGA := (@Fact.out HasGaugeActionLaws _) S.metric firstRepCouplings (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
    exact hGA.isGaugeEquivalent_equivalence.trans h1 (hGA.isGaugeEquivalent_equivalence.symm ⟨g, hg, fun a x _ => rfl, fun a x _ => rfl⟩)

end LocalSolutionFamilies
end MonopoleEquations
