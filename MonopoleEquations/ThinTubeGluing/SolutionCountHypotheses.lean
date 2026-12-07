import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.ThinTubeGluing.LocalSolutionFamiliesExistence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalSolutionFamilies

theorem jetBoundedBy_mono {k : ℕ} {om om' : ℂ → ℝ} {N : ℂ → MatterSpace → EquationSpace} (h : JetBoundedBy k om N) (hle : ∀ z, om z ≤ om' z) :
    JetBoundedBy k om' N :=
  fun z v j hj => (h z v j hj).trans (hle z)

theorem exists_framedDistSeedOrbit_le [Fact RightHandSideProperties] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap}
    {y : Fin 4 → ℝ} {δ Rc δS : ℝ} {zU : ℂ → FieldSpace} (hMS : IsNormalizedModelSolution R₁ R₂ e y δ Rc zU) (hδ0 : δ ≤ δ₀) (hδS : δ ≤ δS) :
    ∃ u, framedDistSeedOrbit (complexEmbedding u) (zU u).snd ≤ δS := by
  have hm : (0 : ℝ) < max Rc 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = (max Rc 1) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [htd]; exact Real.rpow_nonneg hm.le _
  refine ⟨(t : ℂ), ?_⟩
  have hz : ‖threeHalvesPow (t : ℂ)‖ = max Rc 1 := by
    rw [norm_zOf, Complex.norm_of_nonneg ht0, htd, ← Real.rpow_mul hm.le]
    norm_num
  have hx : Rc - 2 ≤ threeHalvesRadius (complexEmbedding (t : ℂ)) := by
    show Rc - 2 ≤ ‖threeHalvesPow (planeComplexCoord (complexEmbedding (t : ℂ)))‖
    rw [complexCoord_complexEmbedding, hz]
    linarith [le_max_left Rc 1]
  obtain ⟨⟨φ, hφ, hφn, hv⟩, -⟩ := hMS.isUnitaryGauge_far _ hx
  have hv' : (zU (t : ℂ)).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (t : ℂ)) (firstRepBasePointAtOne + φ) := by simpa [pullback, complexCoord_complexEmbedding] using hv
  rw [hv']
  have h1 := (Fact.out : RightHandSideProperties).2.2.2.2.2.2.2.2.2.2 y (complexEmbedding (t : ℂ)) (firstRepBasePointAtOne + φ)
  rw [complexCoord_complexEmbedding] at h1
  rw [h1, (hT.apply_seed_add_of_mem_normalSlice φ hφ (hφn.trans_le hδ0)).2]
  exact (hφn.trans_le hδS).le

end LocalSolutionFamilies
open LocalSolutionFamilies

theorem exists_solutionCountHypotheses [Fact ExistsModelSolutionList] [Fact ModelSolutionCutoffExists] [Fact ExistsPushforwardPerturbation] [Fact TubeChartPushforwardExists] [Fact SolutionsAreBoundedTubeZeros] [Fact ZerosNearRealizableModels]
    [Fact PositiveClassCompactness] [Fact GluedSolutionExists] [Fact GluedSolutionRegular] [Fact GluedSolutionUnique] [Fact ModelSolutionsSeparated] [Fact RealizationExistsAndSymmetric] [Fact RotatingSeedClassPositive] [Fact WindingClassProperties]
    [Fact PinnedPerturbationAdmissible] [Fact RightHandSideProperties] [Fact TubeChartPullbackOperatorProperties] [Fact RotatingSeedProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact HasGaugeActionLaws] [Fact GaugeInvarianceProperties]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ExistsCountingData := by
  intro δ₀ n hT
  obtain ⟨δN, hδN, R₀M, hR₀M, hMD⟩ := (Fact.out : ExistsModelSolutionList)
  obtain ⟨δ₃Z, hδ₃Z, KcZ, hKcZ, hZO⟩ := (Fact.out : SolutionsAreBoundedTubeZeros) δ₀ n hT
  obtain ⟨δ₇, hδ₇, hZL⟩ := (Fact.out : ZerosNearRealizableModels) δ₀ n hT
  obtain ⟨δ₃C, hδ₃C, KcC, hKcC, hCO⟩ := (Fact.out : PositiveClassCompactness) δ₀ n hT
  obtain ⟨θ₀L, hθ₀L, hLX⟩ := (Fact.out : GluedSolutionRegular) δ₀ n hT
  obtain ⟨θ₀U, hθ₀U, hUX⟩ := (Fact.out : GluedSolutionUnique) δ₀ n hT
  obtain ⟨δS, hδS, hSC⟩ := (Fact.out : ModelSolutionsSeparated)
  obtain ⟨δ₆, hδ₆, hZC⟩ := (Fact.out : ModelSolutionCutoffExists)
  obtain ⟨δ₃R, hδ₃R, KR, hKR, hCR⟩ := (Fact.out : WindingClassProperties)
  have hδ₀ := hT.radius_pos_and_le.1
  obtain ⟨θ₀, hθ₀d⟩ : ∃ t : ℝ, t = min (min θ₀L θ₀U) (1 / 2) := ⟨_, rfl⟩
  have hθ₀ : 0 < θ₀ := by rw [hθ₀d]; exact lt_min (lt_min hθ₀L hθ₀U) (by norm_num)
  have hθ₀L' : θ₀ ≤ θ₀L := by rw [hθ₀d]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hθ₀U' : θ₀ ≤ θ₀U := by rw [hθ₀d]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hθ₀h : θ₀ ≤ 1 / 2 := by rw [hθ₀d]; exact min_le_right _ _
  obtain ⟨δ₂, hδ₂d⟩ : ∃ t : ℝ, t = min (min δ₃Z δ₃C) (min δ₃R (δN / 2)) := ⟨_, rfl⟩
  have hδ₂ : 0 < δ₂ := by rw [hδ₂d]; exact lt_min (lt_min hδ₃Z hδ₃C) (lt_min hδ₃R (by linarith))
  have hδ₂Z : δ₂ ≤ δ₃Z := by rw [hδ₂d]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂C : δ₂ ≤ δ₃C := by rw [hδ₂d]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ₂R : δ₂ ≤ δ₃R := by rw [hδ₂d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂N : δ₂ ≤ δN / 2 := by rw [hδ₂d]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δc, hδcd⟩ : ∃ t : ℝ,
      t = min (min (δ₂ / KcZ) (δ₂ / KcC)) (min (min δ₇ θ₀) (min (min δS δ₆) δ₀)) := ⟨_, rfl⟩
  have hδc : 0 < δc := by
    rw [hδcd]
    exact lt_min (lt_min (div_pos hδ₂ (by linarith)) (div_pos hδ₂ (by linarith)))
      (lt_min (lt_min hδ₇ hθ₀) (lt_min (lt_min hδS hδ₆) hδ₀))
  have hδcZ : δc ≤ δ₂ / KcZ := by rw [hδcd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδcC : δc ≤ δ₂ / KcC := by rw [hδcd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδc7 : δc ≤ δ₇ := by
    rw [hδcd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδcθ : δc ≤ θ₀ := by
    rw [hδcd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδcS : δc ≤ δS := by
    rw [hδcd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδc6 : δc ≤ δ₆ := by
    rw [hδcd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδc0 : δc ≤ δ₀ := by
    rw [hδcd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨θ₀, hθ₀, δc, hδc, fun K => ?_⟩
  obtain ⟨R₀Z, hR₀Z, θ₁Z, hθ₁Z, hZO'⟩ := hZO K δ₂ δc hδ₂Z hδc hδcZ
  obtain ⟨R₁, hR₁d⟩ : ∃ t : ℝ, t = max R₀M R₀Z := ⟨_, rfl⟩
  have hR₁M : R₁ ≥ R₀M := by rw [hR₁d]; exact le_max_left _ _
  have hR₁Z : R₁ ≥ R₀Z := by rw [hR₁d]; exact le_max_right _ _
  obtain ⟨R₂, hR₂, NN, e₀, hPert, hMD'⟩ := hMD R₁ hR₁M
  obtain ⟨C, hC⟩ := (Fact.out : RightHandSideProperties).2.2.2.1 R₁ R₂ NN e₀ 12 hPert
  obtain ⟨V, hVd⟩ : ∃ t : ℝ, t = ∫ u in {u : ℂ | ‖threeHalvesPow u‖ ≤ R₂}, branchedCoverMetric.volumeDensity u := ⟨_, rfl⟩
  have hVpos : 0 < 4 * (|V| + 1) := by positivity
  obtain ⟨θe, hθed⟩ : ∃ t : ℝ, t = min θ₀ (min (1 / 4) (1 / (4 * (|V| + 1)))) := ⟨_, rfl⟩
  have hθe : 0 < θe := by rw [hθed]; exact lt_min hθ₀ (lt_min (by norm_num) (by positivity))
  have hθe0 : θe ≤ θ₀ := by rw [hθed]; exact min_le_left _ _
  have hθe4 : θe ≤ 1 / 4 := by rw [hθed]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hθeV : θe * (4 * (|V| + 1)) ≤ 1 := by
    rw [← le_div_iff₀ hVpos, hθed]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hθeV' : θe ^ 2 * (∫ u in {u : ℂ | ‖threeHalvesPow u‖ ≤ R₂}, branchedCoverMetric.volumeDensity u) ≤ 1 / 4 := by
    rw [← hVd]
    have h1 : θe ^ 2 * V ≤ θe ^ 2 * |V| := mul_le_mul_of_nonneg_left (le_abs_self V) (sq_nonneg _)
    have h2 : θe ^ 2 * |V| ≤ θe * |V| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg V)
      rw [sq]
      exact mul_le_of_le_one_left hθe.le (by linarith)
    have h3 : θe * |V| ≤ 1 / 4 := by linarith
    linarith
  obtain ⟨l, hl, hMD''⟩ := hMD' (θe / (|C| + 1)) (by positivity)
  obtain ⟨Rc, I, hI, y, z, c', hML⟩ := hMD'' δc hδc
  have hbde : JetBoundedBy 12 (fun _ => θe) (fibreCutoffPolynomial (linearCombination l e₀)) := by
    refine jetBoundedBy_mono (hC l).1 fun _ => ?_
    have h1 : ‖l‖ * (|C| + 1) < θe := (lt_div_iff₀ (by positivity)).mp hl
    have h2 : C * ‖l‖ ≤ |C| * ‖l‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg l)
    linarith [norm_nonneg l]
  generalize linearCombination l e₀ = e at hML hbde
  have hML2 : ModelSolutionEnumeration R₁ R₂ e (2 * δ₂) δc Rc I y z c' := modelSolutionList_anti hML (by linarith)
  have hne : Nonempty I := by
    by_contra h
    have hE : IsEmpty I := not_nonempty_iff.mp h
    have := hML.odd_card (fun _ => True) trivial (fun _ _ _ => trivial)
    simp at this
  obtain ⟨i₀⟩ := hne
  have hMS : ∀ i, IsNormalizedModelSolution R₁ R₂ e (y i) δc Rc (z i) := fun i => (hML.isNormalizedModelSolution i).1
  obtain ⟨hR1, hR12, hR2c⟩ := (hMS i₀).radius_bounds
  have hL := fun i => hLX R₁ R₂ e (y i) δc Rc (z i) (hδcθ.trans hθ₀L') (hMS i)
  choose JL θL hθL hLi using hL
  have hU := fun i => hUX R₁ R₂ e (y i) δc Rc (z i) (hδcθ.trans hθ₀U') (hMS i)
  choose JU θU hθU hUi using hU
  have hsm : ∀ i, ContDiff ℝ ∞ (z i) := fun i => (hMS i).isEquivariantFiniteDefectSolution.contDiff
  have hnear : ∀ i, ∃ u, framedDistSeedOrbit (complexEmbedding u) (z i u).snd ≤ δS := fun i => exists_framedDistSeedOrbit_le hT (hMS i) hδc0 hδcS
  obtain ⟨J₀, hJ₀⟩ := hSC I z hsm hML.eq_of_gaugeEquivalent hnear
  obtain ⟨MJ, hMJ⟩ := exists_forall_le_of_finite (fun i => max (JL i) (JU i))
  obtain ⟨J, hJd⟩ : ∃ t : ℝ, t = max (max MJ J₀) (Rc + 2) := ⟨_, rfl⟩
  have hJL : ∀ i, J ≥ JL i := fun i => by
    rw [hJd]; exact (le_max_left _ _).trans ((hMJ i).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hJU : ∀ i, J ≥ JU i := fun i => by
    rw [hJd]; exact (le_max_right _ _).trans ((hMJ i).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hJc : Rc + 2 ≤ J := by rw [hJd]; exact le_max_right _ _
  have hJ0 : J ≥ J₀ := by rw [hJd]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨r, hr, hsep⟩ := hJ₀ J hJ0
  obtain ⟨mθ, hmθ, hmθi⟩ := exists_pos_forall_le_of_finite (fun i => min (θL i) (θU i)) fun i => lt_min (hθL i) (hθU i)
  obtain ⟨θ', hθ'd⟩ : ∃ t : ℝ, t = min mθ (r / 2) := ⟨_, rfl⟩
  have hθ' : 0 < θ' := by rw [hθ'd]; exact lt_min hmθ (by linarith)
  have hθ'r : θ' ≤ r / 2 := by rw [hθ'd]; exact min_le_right _ _
  have hθ'L : ∀ i, θ' ≤ θL i := fun i => by
    rw [hθ'd]; exact (min_le_left _ _).trans ((hmθi i).trans (min_le_left _ _))
  have hθ'U : ∀ i, θ' ≤ θU i := fun i => by
    rw [hθ'd]; exact (min_le_left _ _).trans ((hmθi i).trans (min_le_right _ _))
  obtain ⟨θ₁L, hθ₁L, ρ₀, hZL'⟩ := hZL R₁ R₂ e δ₂ δc Rc I y z c' hδ₂ hδc7 hML2 inferInstance K J θ' hJc hθ'
  have hcut := fun i => hZC R₁ R₂ e (y i) δc Rc (z i) (c' i) hδc6 (hMS i) (hML.isNormalizedModelSolution i).2.1 (hML.isNormalizedModelSolution i).2.2.1
    (hML.isNormalizedModelSolution i).2.2.2 θe hθe
  choose r₀ hr₀ using hcut
  obtain ⟨Mr, hMr⟩ := exists_forall_le_of_finite r₀
  obtain ⟨ρ₁, hρ₁d⟩ : ∃ t : ℝ, t = max (max Mr (ρ₀ + 1)) (max (J + 1) (max Rc (R₁ + 2))) := ⟨_, rfl⟩
  have hρ₁0 : ∀ i, ρ₁ ≥ r₀ i := fun i => by
    rw [hρ₁d]; exact (hMr i).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hρ₁1 : J + 1 ≤ ρ₁ := by rw [hρ₁d]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hρ₁2 : ρ₀ + 1 ≤ ρ₁ := by rw [hρ₁d]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hρ₁3 : Rc ≤ ρ₁ := by
    rw [hρ₁d]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hρ₁4 : R₁ + 2 ≤ ρ₁ := by
    rw [hρ₁d]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hZw := fun i => hr₀ i ρ₁ (hρ₁0 i)
  choose Z w hZw using hZw
  obtain ⟨θ₁, hθ₁d⟩ : ∃ t : ℝ, t = min (min θ₁Z θ₁L) (min θ' (1 / (ρ₁ + 1))) := ⟨_, rfl⟩
  have hθ₁ : 0 < θ₁ := by
    rw [hθ₁d]; exact lt_min (lt_min hθ₁Z hθ₁L) (lt_min hθ' (by apply div_pos one_pos; linarith))
  have hθ₁Z' : θ₁ ≤ θ₁Z := by rw [hθ₁d]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hθ₁L' : θ₁ ≤ θ₁L := by rw [hθ₁d]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hθ₁' : θ₁ ≤ θ' := by rw [hθ₁d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hθ₁ρ : θ₁ ≤ 1 / (ρ₁ + 1) := by rw [hθ₁d]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hM : ModelGluingData δ₀ n θ₀ δ₂ δc K R₁ R₂ e θe Rc I y z c' J r θ' ρ₀ ρ₁ θ₁ Z w :=
    { orbit_tube := hT
      tolerance_pos_le_half := ⟨hθ₀, hθ₀h⟩
      closeness_width_pos := hδ₂
      near_radius_pos_le_tolerance := ⟨hδc, hδcθ⟩
      radii_ordered := ⟨hR1, hR12, hR2c⟩
      model_solution_enumeration := hML2
      nonempty_index := ⟨i₀⟩
      perturbation_size_bounds := ⟨hθe.le, hθe0, hθe4, hθeV'⟩
      cutoff_jetBoundedBy := hbde
      cutoff_admissible := ((Fact.out : RightHandSideProperties).2.2.1 R₁ R₂ e hR1 (hMS i₀).perturbation_admissible).1
      model_cutoff := hZw
      cutRadius_add_two_le_boxRadius := hJc
      closeness_radii_pos := ⟨hr, hθ', hθ'r⟩
      tube_length_bounds := ⟨hρ₁1, hρ₁2, hρ₁3, hρ₁4⟩
      mesh_bound_pos := ⟨hθ₁, hθ₁', hθ₁ρ⟩
      index_eq_of_isGaugeNearModel := hsep
      irreducible_regular_of_isGluedSolution := fun i X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hconn hind lam Xp H c₀ z₁ hG =>
        hLi i J (hJL i) X 𝒜 B S Ω L ρ T hconn hind lam Xp H c₀ z₁ (isGluedSolution_mono hG hθ₀L' (hθ'L i))
      isGaugeEquivalent_of_isGluedSolution := fun i X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hconn lam Xp H c₀ z₁ hG c hs hUn hJet =>
        hUi i J (hJU i) X 𝒜 B S Ω L ρ T hconn lam Xp H c₀ z₁ (isGluedSolution_mono hG hθ₀U' (hθ'U i)) c hs
          (isUnitaryGaugeOver_mono hUn (hδcθ.trans hθ₀U')) (jetNormLeOn_mono hJet (hθ'U i))
      isBoundedTubeZero_of_isPerturbedSolution := fun X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T lam δ θ₀' θ hδ hθ hR hE =>
        hZO' R₁ hR₁Z X 𝒜 B S Ω L ρ T lam δ θ₀' θ hδ (hθ.trans hθ₁Z') hR hE
      exists_model_near_of_isBoundedTubeZero := fun X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hstd hsc hmesh hρ c N' hcfg hN' hZer hNear =>
        hZL' X 𝒜 B S Ω L ρ T hstd hsc (hmesh.trans hθ₁L') hρ c N' δc hδc7 hcfg hN' hZer hNear
      isCompactModuliFamily_of_hasAprioriEstimates := fun X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T lam δ K' RN θ₀' θ hδ hE =>
        hCO δ₂ hδ₂ hδ₂C δ (hδ.trans hδcC) X 𝒜 B S Ω L ρ T lam K' RN θ₀' θ hE
      closeness_invariant_of_unitary_gauge := fun R Φ hR hcont hd J' g hJ' hg hcls =>
        (hCR δ₂ hδ₂ hδ₂R R R 1 Φ hR le_rfl (Or.inl rfl) hcont fun u h1 h2 => by
          rw [hd u (le_antisymm h2 h1)]
          exact div_pos hδ₂ (by linarith)).2.2.2.2.2.2.1 J' g hJ' hg hcls }
  refine ⟨θ₁, hθ₁, fun δ hδ hδ8 θ hθ X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T lam hE => ?_⟩
  obtain ⟨Xe, Xw, Re, hK⟩ := exists_localSolutionFamilies_of_hasAprioriEstimates hM hE hδ hδ8 hθ
  exact ⟨Xe, δ₂, J, r, I, hI, z, Xw, Re, hK⟩

instance instFactExistenceFromModelData
    [Fact ExistsModelSolutionList] [Fact ModelSolutionCutoffExists] [Fact ExistsPushforwardPerturbation] [Fact TubeChartPushforwardExists] [Fact SolutionsAreBoundedTubeZeros] [Fact ZerosNearRealizableModels]
    [Fact PositiveClassCompactness] [Fact GluedSolutionExists] [Fact GluedSolutionRegular] [Fact GluedSolutionUnique] [Fact ModelSolutionsSeparated] [Fact RealizationExistsAndSymmetric] [Fact RotatingSeedClassPositive] [Fact WindingClassProperties]
    [Fact PinnedPerturbationAdmissible] [Fact RightHandSideProperties] [Fact TubeChartPullbackOperatorProperties] [Fact RotatingSeedProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact HasGaugeActionLaws] [Fact GaugeInvarianceProperties]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact ExistsCountingData := ⟨exists_solutionCountHypotheses⟩

end MonopoleEquations
