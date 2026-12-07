import MonopoleEquations.ThinTubeGluing.OrbitProjectionInFrame
import MonopoleEquations.ThinTubeGluing.UnitaryDeviationRemoval
import MonopoleEquations.ThinTubeGluing.GaugeTransformConjugation
import MonopoleEquations.BubblingCompactness.FieldStrengthPullbackNaturality
import MonopoleEquations.ThinTubeGluing.QuaternionTorusExponential
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitaryDeviationRemoval
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice}
  {ρ : ℝ}

theorem isSmoothConfigurationOn_univ {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) : S.metric.IsSmoothConfigurationOn univ c :=
  ⟨fun a => (hc.isConnection.smooth a).mono inter_subset_left, fun a => (hc.isSmoothSection.1 a).mono inter_subset_left,
    fun a b x hx => ⟨hc.isConnection.eq_transitionPotential a b x hx.1, hc.isSmoothSection.2 a b x hx.1⟩⟩

theorem isSmoothConfigurationOn_mono {c : Configuration 𝒜 2 2 RepresentationSpace} {Y Y' : Set X} (h : S.metric.IsSmoothConfigurationOn Y c) (hs : Y' ⊆ Y) : S.metric.IsSmoothConfigurationOn Y' c :=
  ⟨fun a => (h.contDiffOn_potential a).mono (chartTargetOver_mono hs a), fun a => (h.contDiffOn_matterField a).mono (chartTargetOver_mono hs a),
    fun a b x hx => h.eq_transition_on_overlap a b x ⟨hx.1, chartTargetOver_mono hs a hx.2⟩⟩

theorem mem_chartTargetOver_of_mem {O : Set X} {a : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hp : p ∈ O) :
    𝒜.chart a p ∈ 𝒜.chartTargetOver O a :=
  ⟨(𝒜.chart a).map_source ha, by show (𝒜.chart a).symm (𝒜.chart a p) ∈ O; rw [(𝒜.chart a).left_inv ha]; exact hp⟩

theorem pullbackConfig_farZone_of_isLocallySeedEquivalent [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartPullbackOperatorProperties] [Fact SeedCompatibleOnTube] [Fact TubeChartRadiusProperties] [Fact FrameChangeActionProperties]
    {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (T : TubeCoveringChart S.metric Ω L ρ) (hStd : T.IsAdapted) {R' : ℝ} (hR' : 1 ≤ R')
    {c c₀ : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) (hfar : S.IsLocallySeedEquivalent (T.farZone R') c₀)
    (hpr : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone R') a, c₀.matterField a x = orbitProjection δ₀ (c.matterField a x)) {δc : ℝ} (hδc : δc ≤ δ₀)
    (hN : S.IsNearSeedOrbit c (T.farZone R') δc) :
    ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube ρ) ∧ IsDeckEquivariantField L ρ screwMotionLift (T.pullbackConfig c) ∧
    (∀ x ∈ tube ρ, R' < threeHalvesRadius x → framedDistSeedOrbit x (T.pullbackConfig c x).snd < δc) ∧
    (∀ x ∈ tube ρ, R' < threeHalvesRadius x → (T.pullbackConfig c₀ x).snd = orbitProjectionInFrame δ₀ x (T.pullbackConfig c x).snd) ∧
    (∀ x ∈ tube ρ, R' < threeHalvesRadius x → T.pullbackConfig c₀ x = fieldSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (T.pullbackConfig c₀ (L.screwMotion x)) ∧ T.pullbackConfig c₀ x = T.pullbackConfig c₀ (L.translation x)) := by
  have hD := hStd.admissible.hasDiagonalTransitions
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hD
  have hOps := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hD
  have hSp := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hD
  have hSd := (Fact.out : SeedCompatibleOnTube) δ₀ n hT X 𝒜 B S Ω L ρ T hStd.admissible hStd.locallyConstant_and_cutoff_eq_zero
  have hOo : IsOpen (T.farZone R') := isOpen_lt continuous_const hTop.2.2.1
  have hmem : ∀ x ∈ tube ρ, R' < threeHalvesRadius x → T.coveringMap x ∈ T.farZone R' := fun x hx hs => by
    show R' < T.radius (T.coveringMap x); rw [hTop.1 x hx]; exact hs
  obtain ⟨-, -, -, -, hY, -⟩ := hOps
  have hU := hY univ isOpen_univ
  have hU' := hY (T.farZone R') hOo
  dsimp only at hU hU'
  have h1 := hU.2.2.2 c (isSmoothConfigurationOn_univ hc)
  have h2 := hU'.2.2.2 c₀ hfar.isConfigurationOver
  refine ⟨h1.1.mono fun x hx => ⟨hx, mem_univ _⟩, fun x hx => ⟨(h1.2.1 x ⟨hx, mem_univ _⟩).1, (h1.2.1 x ⟨hx, mem_univ _⟩).2.1⟩,
    fun x hx hs => ?_, fun x hx hs => ?_, fun x hx hs => ?_⟩
  · obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source (T.coveringMap x)
    rw [((hSd.2.2.2 x hx (by linarith) a ha).2.2 c hc).2]
    exact hN a _ (mem_chartTargetOver_of_mem ha (hmem x hx hs))
  · obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source (T.coveringMap x)
    obtain ⟨k, W, hL, hxW⟩ := hSp.1 a x ⟨hx, ha⟩
    have hS := (hSp.2 a W k hL).2 x hxW (T.farZone R') hOo (hmem x hx hs)
    have e0 := hS.1 c₀ hfar.isConfigurationOver
    have e1 := hS.1 c (isSmoothConfigurationOn_mono (isSmoothConfigurationOn_univ hc) (subset_univ _))
    have hyO := mem_chartTargetOver_of_mem ha (hmem x hx hs)
    have hNI := (hS.2.2.2.2.2.2 (by linarith) hStd.admissible.normalizesImagIOn).1
    rw [e0, e1]
    show bifundamentalDoubletFirstRep.positiveAction (k x) (c₀.matterField a _) = orbitProjectionInFrame δ₀ x (bifundamentalDoubletFirstRep.positiveAction (k x) (c.matterField a _))
    rw [hpr a _ hyO, orbitProjectionInFrame_positiveAction hT x (hL.transition.mem_unitary x hxW) hNI ((hN a _ hyO).trans_le hδc)]
  · exact ⟨(h2.2.1 x ⟨hx, hmem x hx hs⟩).1, (h2.2.1 x ⟨hx, hmem x hx hs⟩).2.1⟩
end

theorem gaugeTransform_congr (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} {P P' : GaugePotential 2 2} {x : RealFourSpace} (hg : g' =ᶠ[𝓝 x] g)
    (hP : P' x = P x) : gaugeTransform e g' P' x = gaugeTransform e g P x := by
  simp only [gaugeTransform, Frame.directionalDeriv, hg.fderiv_eq, hg.eq_of_nhds, hP]

theorem fieldGaugeTransform_eq (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    fieldGaugeTransform e g c x = WithLp.toLp 2 (gaugeTransform e g (potentialPart c) x, bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd) := rfl

theorem fieldGaugeTransform_congr_of_apply_eq (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {c c' : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : c x = c' x) :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g c' x := by
  simp only [fieldGaugeTransform, gaugeTransform, potentialPart, h]

theorem potential_fieldGaugeTransform (e : Frame) (S : RealFourSpace → FieldSpace) (G : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) :
    potentialPart (fieldGaugeTransform e G S) x = gaugeTransform e G (potentialPart S) x := rfl

theorem fieldGaugeTransform_fieldGaugeTransform_of_mul_eq (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) (he : e.IsSmoothOn U) {S : RealFourSpace → FieldSpace}
    (hS : ContDiffOn ℝ ∞ S U) {G u t : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsSmoothUnitaryOn G U) (hu : IsSmoothUnitaryOn u U)
    (ht : ∀ z ∈ U, u z * G z = t z) {x : RealFourSpace} (hx : x ∈ U) :
    fieldGaugeTransform e u (fieldGaugeTransform e G S) x = fieldGaugeTransform e t S x := by
  have hA : ContDiffOn ℝ ∞ (potentialPart S) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hS
  have gc := (Fact.out : CurvatureGaugeCovariant) 2 2 e U (potentialPart S) G he hA hG
  have h1 := gc.2.2.2.1 u hu hx
  have hev : (fun z => u z * G z) =ᶠ[𝓝 x] t := by
    filter_upwards [hU.mem_nhds hx] with z hz using ht z hz
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · show gaugeTransform e u (gaugeTransform e G (potentialPart S)) x = gaugeTransform e t (potentialPart S) x
    rw [h1]
    exact gaugeTransform_congr e hev rfl
  · show bifundamentalDoubletFirstRep.groupAction (u x) (bifundamentalDoubletFirstRep.groupAction (G x) (S x).snd) = bifundamentalDoubletFirstRep.groupAction (t x) (S x).snd
    rw [← groupAction_mul_apply, ht x hx]

theorem transitionPotential_apply_congr (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2) {A₁ A₂ : GaugePotential 2 2} {x : RealFourSpace} (h : A₁ (ψ x) = A₂ (ψ x)) :
    transitionPotential e ψ k A₁ x = transitionPotential e ψ k A₂ x := by
  simp only [transitionPotential, gaugeTransform, pullbackPotential, h]

theorem baseType_mem_positiveClassTypes : baseType ∈ positiveClassTypes := by
  refine ⟨Or.inl ⟨Or.inl (by simp [baseType]), 0, 0, by simp [baseType], by simp [baseType]⟩, Or.inl (by simp [baseType])⟩

theorem torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.1 y θ

theorem eq_fieldGaugeTransform_of_isTransition {e : Frame} {ψ' : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} {W' U' : Set RealFourSpace} (hTr : IsTransition branchedCoverMetric.orthonormalFrame W' e U' ψ' k)
    {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hgU : IsSmoothUnitaryOn g U') (A₀ A₁ : GaugePotential 2 2) (Φ₀ : RealFourSpace → MatterSpace) {P0 Ps : RealFourSpace → FieldSpace} {z : RealFourSpace}
    (hz : z ∈ W') (h0 : P0 z = WithLp.toLp 2 (transitionPotential branchedCoverMetric.orthonormalFrame ψ' k A₀ z, bifundamentalDoubletFirstRep.positiveAction (k z) (Φ₀ (ψ' z))))
    (hs : Ps z = WithLp.toLp 2 (transitionPotential branchedCoverMetric.orthonormalFrame ψ' k A₁ z, bifundamentalDoubletFirstRep.positiveAction (k z) firstRepBasePointAtOne))
    (hA : A₀ (ψ' z) = gaugeTransform e (fun w => star (g w)) A₁ (ψ' z))
    (hΦ : Φ₀ (ψ' z) = bifundamentalDoubletFirstRep.groupAction (star (g (ψ' z))) firstRepBasePointAtOne) :
    P0 z = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun z => (k z).2.2 * star (g (ψ' z)) * star (k z).2.2) Ps z := by
  rw [h0, fieldGaugeTransform_eq]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> dsimp only
  · have hfst : potentialPart Ps z = transitionPotential branchedCoverMetric.orthonormalFrame ψ' k A₁ z := by show (Ps z).fst = _; rw [hs]; rfl
    rw [gaugeTransform_congr branchedCoverMetric.orthonormalFrame EventuallyEq.rfl hfst,
      ← TransitionSymmetryActions.transitionPotential_gaugeTransform (G := fun z => (k z).2.2 * star (g (ψ' z)) * star (k z).2.2) hTr
        (TransitionSymmetryActions.contDiff_star.comp_contDiffOn hgU.contDiffOn)
        (fun w hw => Unitary.star_mem (hgU.mem_unitary w hw)) (fun w _ => rfl) _ hz]
    exact transitionPotential_apply_congr _ _ _ hA
  · rw [hs, hΦ]
    exact (TransitionSymmetryActions.groupAction_conj_positiveAction (hTr.mem_unitary z hz) _ _).symm

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice}
  {ρ : ℝ}

set_option maxHeartbeats 1600000 in
theorem exists_local_fieldGaugeTransform_eq_seed_of_farZone [Fact TubeChartPullbackViaAnyLift] [Fact SeedCompatibleOnTube] [Fact TubeChartRadiusProperties] [Fact RotatingSeedProperties] [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties]
    {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (T : TubeCoveringChart S.metric Ω L ρ) (hStd : T.IsAdapted) {y : Fin 4 → ℝ}
    (hy : y ∈ positiveClassTypes) {R' : ℝ} (hR' : 1 ≤ R') {c₀ : Configuration 𝒜 2 2 RepresentationSpace} (hfar : S.IsLocallySeedEquivalent (T.farZone R') c₀) :
    ∀ p ∈ tube ρ, R' < threeHalvesRadius p → ∃ (W : Set RealFourSpace) (u : RealFourSpace → GaugeAmbientAlgebra 2 2), IsOpen W ∧ p ∈ W ∧ W ⊆ tube ρ ∧ IsSmoothUnitaryOn u W ∧
      ∀ z ∈ W, fieldGaugeTransform branchedCoverMetric.orthonormalFrame u (T.pullbackConfig c₀) z = pullback (toBranchedFrame y hyperbolicProductSeed) z := by
  intro p hp hs
  have hD := hStd.admissible.hasDiagonalTransitions
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hD
  have hTs : ∀ x ∈ tube ρ, T.radius (T.coveringMap x) = threeHalvesRadius x := hTop.1
  have hTc : Continuous T.radius := hTop.2.2.1
  clear hTop
  have hSp := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hD
  have hSd := (Fact.out : SeedCompatibleOnTube) δ₀ n hT X 𝒜 B S Ω L ρ T hStd.admissible hStd.locallyConstant_and_cutoff_eq_zero
  have hSd1 := hSd.1
  have hSd2 := hSd.2.1
  clear hSd
  have hCv := (Fact.out : CoverCoordinateDeckProperties)
  have hwf : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := hCv.1
  have hsRc : Continuous threeHalvesRadius := hCv.2.2.2.1
  have hsR : ∀ x, threeHalvesRadius x = ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) := fun x => (hCv.2.2.2.2.2.1 x).1
  have hpzs : ContDiff ℝ ∞ planeComplexCoord := hCv.2.2.2.2.2.2.2.2.1
  clear hCv
  have hOo : IsOpen (T.farZone R') := isOpen_lt continuous_const hTc
  have hmem : ∀ x ∈ tube ρ, R' < threeHalvesRadius x → T.coveringMap x ∈ T.farZone R' := fun x hx hs => by
    show R' < T.radius (T.coveringMap x); rw [hTs x hx]; exact hs
  obtain ⟨b, hb⟩ := 𝒜.exists_mem_chart_source (T.coveringMap p)
  obtain ⟨k, W₁, hL, hpW₁⟩ := hSp.1 b p ⟨hp, hb⟩
  have hSp2 := (hSp.2 b W₁ k hL)
  clear hSp
  have hW₁o : IsOpen W₁ := hSp2.1
  have hy₀ : (𝒜.chart b ∘ T.coveringMap) p ∈ 𝒜.chartTargetOver (T.farZone R') b := mem_chartTargetOver_of_mem hb (hmem p hp hs)
  obtain ⟨r, hr, g, hball, hgU, hg⟩ := hfar.locallyGaugeEquivalent_seed b _ hy₀
  simp only [LocalConfiguration.applyGaugeTransform, LocalConfiguration.restrict, CompatibleMetric.localConfiguration] at hg
  have hpz : planeComplexCoord p ≠ 0 := by
    intro h0
    have e := hsR p
    rw [h0, norm_zero, Real.zero_rpow (by norm_num)] at e
    linarith
  obtain ⟨W₂, θ, hW₂o, hpW₂, hθs, hθ, hSY⟩ := ((Fact.out : RotatingSeedProperties) y hy).2.2.2.2 p hpz
  obtain ⟨W', hW'⟩ : ∃ W' : Set RealFourSpace, W' = W₁ ∩ (𝒜.chart b ∘ T.coveringMap) ⁻¹' ball ((𝒜.chart b ∘ T.coveringMap) p) r := ⟨_, rfl⟩
  have hψc : ContinuousOn (𝒜.chart b ∘ T.coveringMap) W₁ := hL.transition.isLocalIsometry.contDiffOn.continuousOn
  have hW'o : IsOpen W' := by rw [hW']; exact hψc.isOpen_inter_preimage hW₁o isOpen_ball
  obtain ⟨W, hW⟩ : ∃ W : Set RealFourSpace, W = W' ∩ W₂ ∩ {x | R' < threeHalvesRadius x} := ⟨_, rfl⟩
  have hWo : IsOpen W := by rw [hW]; exact (hW'o.inter hW₂o).inter (isOpen_lt continuous_const hsRc)
  have hWW' : ∀ z ∈ W, z ∈ W' := fun z hz => by rw [hW] at hz; exact hz.1.1
  have hWW₂ : ∀ z ∈ W, z ∈ W₂ := fun z hz => by rw [hW] at hz; exact hz.1.2
  have hWs : ∀ z ∈ W, R' < threeHalvesRadius z := fun z hz => by rw [hW] at hz; exact hz.2
  have hW'1 : ∀ z ∈ W', z ∈ W₁ := fun z hz => by rw [hW'] at hz; exact hz.1
  have hW'b : ∀ z ∈ W', (𝒜.chart b ∘ T.coveringMap) z ∈ ball ((𝒜.chart b ∘ T.coveringMap) p) r := fun z hz => by rw [hW'] at hz; exact hz.2
  have hTr : IsTransition branchedCoverMetric.orthonormalFrame W' (S.metric.frame b) (ball ((𝒜.chart b ∘ T.coveringMap) p) r) (𝒜.chart b ∘ T.coveringMap) k :=
    TransitionSymmetryActions.isTransition_restrict hL.transition hW'o hW'1 isOpen_ball (hball.trans inter_subset_left) hW'b
  obtain ⟨G, hGdef⟩ : ∃ G : RealFourSpace → GaugeAmbientAlgebra 2 2, G = fun z => (k z).2.2 * star (g ((𝒜.chart b ∘ T.coveringMap) z)) * star (k z).2.2 :=
    ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : RealFourSpace → GaugeAmbientAlgebra 2 2, t = fun z => torusExp (-(3 / 2 : ℝ) • (y - baseType)) (θ z) := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : RealFourSpace → GaugeAmbientAlgebra 2 2, u = fun z => t z * star (G z) := ⟨_, rfl⟩
  have hk3 : ∀ z ∈ W', (k z).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := fun z hz => snd_snd_mem_unitary_of_mem_unitary (hTr.mem_unitary z hz)
  have hk3s : ContDiffOn ℝ ∞ (fun z => (k z).2.2) W' :=
    (ContinuousLinearMap.snd ℝ ℍ (GaugeAmbientAlgebra 2 2)).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.snd ℝ ℍ (ℍ × GaugeAmbientAlgebra 2 2)).contDiff.comp_contDiffOn hTr.contDiffOn)
  have hGU : IsSmoothUnitaryOn G W' := by
    rw [hGdef]
    refine ⟨(hk3s.mul ((TransitionSymmetryActions.contDiff_star.comp_contDiffOn
      (hgU.contDiffOn.comp hTr.isLocalIsometry.contDiffOn hTr.isLocalIsometry.mapsTo)))).mul
        (TransitionSymmetryActions.contDiff_star.comp_contDiffOn hk3s), fun z hz => ?_⟩
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hk3 z hz)
      (Unitary.star_mem (hgU.mem_unitary _ (hTr.isLocalIsometry.mapsTo hz)))) (Unitary.star_mem (hk3 z hz))
  have hGUW : IsSmoothUnitaryOn G W := ⟨hGU.contDiffOn.mono hWW', fun z hz => hGU.mem_unitary z (hWW' z hz)⟩
  have htU : IsSmoothUnitaryOn t W := by
    rw [htdef]
    exact ⟨(MomentMapSlice.contDiff_torusExp _).comp_contDiffOn (hθs.mono hWW₂), fun z _ => torusExp_mem_unitary _ _⟩
  have huU : IsSmoothUnitaryOn u W := by
    rw [hudef]
    exact ⟨htU.contDiffOn.mul (TransitionSymmetryActions.contDiff_star.comp_contDiffOn hGUW.contDiffOn),
      fun z hz => Submonoid.mul_mem _ (htU.mem_unitary z hz) (Unitary.star_mem (hGUW.mem_unitary z hz))⟩
  have hut : ∀ z ∈ W, u z * G z = t z := fun z hz => by
    rw [hudef]; simp only [mul_assoc, Unitary.star_mul_self_of_mem (hGUW.mem_unitary z hz), mul_one]
  have hS0 : ContDiffOn ℝ ∞ (pullback (toBranchedFrame baseType hyperbolicProductSeed)) W := by
    have h := ((Fact.out : RotatingSeedProperties) baseType baseType_mem_positiveClassTypes).1
    exact h.comp hpzs.contDiffOn fun z hz => (hθ z (hWW₂ z hz)).1
  have gc := (Fact.out : CurvatureGaugeCovariant) 2 2 (S.metric.frame b) (ball ((𝒜.chart b ∘ T.coveringMap) p) r) (c₀.potential b) g
    (TransitionSymmetryActions.isSmoothOn_mono (S.metric.frame_isSmoothOn b) isOpen_ball (hball.trans inter_subset_left))
    ((hfar.isConfigurationOver.contDiffOn_potential b).mono hball) hgU
  have gc4 := gc.2.2.2.2.1
  clear gc
  have keyA : ∀ z ∈ W, T.pullbackConfig c₀ z = fieldGaugeTransform branchedCoverMetric.orthonormalFrame G (pullback (toBranchedFrame baseType hyperbolicProductSeed)) z := by
    intro z hz
    have hz' := hWW' z hz
    have hz₁ := hW'1 z hz'
    have hzT : z ∈ tube ρ := (hL.subset hz₁).1
    have hz1 : 1 < threeHalvesRadius z := by linarith [hWs z hz]
    have hs1 := (hSp2.2 z hz₁ (T.farZone R') hOo (hmem z hzT (hWs z hz))).1 c₀ hfar.isConfigurationOver
    have hs2 := (hSp2.2 z hz₁ Ω hStd.admissible.isOpen (T.mem_of_one_lt_threeHalvesRadius z hzT hz1)).1 _ hSd1
    have hs3 := hSd2 z hzT hz1
    have hwb := hW'b z hz'
    rw [hGdef, fieldGaugeTransform_congr_of_apply_eq branchedCoverMetric.orthonormalFrame _ (c' := T.pullbackConfig ⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩)
      (show pullback (toBranchedFrame baseType hyperbolicProductSeed) z = _ from hs3.symm)]
    refine eq_fieldGaugeTransform_of_isTransition hTr hgU (c₀.potential b) (seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b)) (c₀.matterField b) hz' hs1 hs2 ?_ ?_
    · rw [← gc4 hwb]
      exact gaugeTransform_congr _ EventuallyEq.rfl (hg _ hwb).1
    · exact (groupAction_star_groupAction (hgU.mem_unitary _ hwb) _).symm.trans (congrArg _ (hg _ hwb).2)
  have hpW : p ∈ W := by
    rw [hW]; refine ⟨⟨?_, hpW₂⟩, hs⟩; rw [hW']; exact ⟨hpW₁, Set.mem_preimage.2 (mem_ball_self hr)⟩
  refine ⟨W, u, hWo, hpW, fun z hz => (hL.subset (hW'1 z (hWW' z hz))).1,
    huU, fun z hz => ?_⟩
  rw [fieldGaugeTransform_congr_of_apply_eq branchedCoverMetric.orthonormalFrame u (keyA z hz), fieldGaugeTransform_fieldGaugeTransform_of_mul_eq branchedCoverMetric.orthonormalFrame hWo (TransitionSymmetryActions.isSmoothOn_mono hwf hWo (subset_univ _)) hS0 hGUW
    huU hut hz, hSY y hy z (hWW₂ z hz), htdef]

theorem pullbackConfig_nearSeedOrbit_of_farZone [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartPullbackOperatorProperties] [Fact SeedCompatibleOnTube] [Fact TubeChartRadiusProperties] [Fact RotatingSeedProperties] [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties]
    {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (T : TubeCoveringChart S.metric Ω L ρ) (hStd : T.IsAdapted) {y : Fin 4 → ℝ}
    (hy : y ∈ positiveClassTypes) {R' : ℝ} (hR' : 1 ≤ R')
    {c c₀ : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) (hfar : S.IsLocallySeedEquivalent (T.farZone R') c₀)
    (hpr : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone R') a, c₀.matterField a x = orbitProjection δ₀ (c.matterField a x)) {δc : ℝ} (hδc : δc ≤ δ₀)
    (hN : S.IsNearSeedOrbit c (T.farZone R') δc) :
    ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube ρ) ∧ IsDeckEquivariantField L ρ screwMotionLift (T.pullbackConfig c) ∧
    (∀ x ∈ tube ρ, R' < threeHalvesRadius x → framedDistSeedOrbit x (T.pullbackConfig c x).snd < δc) ∧
    (∀ x ∈ tube ρ, R' < threeHalvesRadius x → (T.pullbackConfig c₀ x).snd = orbitProjectionInFrame δ₀ x (T.pullbackConfig c x).snd) ∧
    (∀ x ∈ tube ρ, R' < threeHalvesRadius x → T.pullbackConfig c₀ x = fieldSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (T.pullbackConfig c₀ (L.screwMotion x)) ∧ T.pullbackConfig c₀ x = T.pullbackConfig c₀ (L.translation x)) ∧
    (∀ p ∈ tube ρ, R' < threeHalvesRadius p → ∃ (W : Set RealFourSpace) (u : RealFourSpace → GaugeAmbientAlgebra 2 2), IsOpen W ∧ p ∈ W ∧ W ⊆ tube ρ ∧ IsSmoothUnitaryOn u W ∧
      ∀ z ∈ W, fieldGaugeTransform branchedCoverMetric.orthonormalFrame u (T.pullbackConfig c₀) z = pullback (toBranchedFrame y hyperbolicProductSeed) z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pullbackConfig_farZone_of_isLocallySeedEquivalent hT T hStd hR' hc hfar hpr hδc hN
  exact ⟨h1, h2, h3, h4, h5, exists_local_fieldGaugeTransform_eq_seed_of_farZone hT T hStd hy hR' hfar⟩
end

end UnitaryDeviationRemoval
end MonopoleEquations
