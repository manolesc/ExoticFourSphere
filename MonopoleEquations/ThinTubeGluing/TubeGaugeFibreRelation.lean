import MonopoleEquations.ThinTubeGluing.GaugeTransitionTransport
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

def tubeGaugeMap (H H' : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 := H' x * star (H x)

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)

theorem isOpen_farZone [Fact TubeChartRadiusProperties] (hd : B.HasDiagonalTransitions) (R : ℝ) : IsOpen (T.farZone R) :=
  isOpen_lt continuous_const ((Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd).2.2.1

theorem carriesMatterField_conj_tubeGaugeMap [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] (hd : B.HasDiagonalTransitions) {R : ℝ} {yy : Fin 4 → ℝ} {H H' : RealFourSpace → GaugeAmbientAlgebra 2 2}
    {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace} (hr : T.IsRealization yy R H c₀) (hr' : T.IsRealization yy R H' c₀') {x : RealFourSpace} (hx : x ∈ tube ρ)
    (hq : T.coveringMap x ∈ T.farZone R) {b : Fin 𝒜.numCharts} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (hk : T.DiagonalLift b W k) (hxW : x ∈ W) :
    CarriesMatterField c₀ c₀' b (T.coveringMap x) (star (k x).2.2 * tubeGaugeMap H H' x * (k x).2.2) := by
  have top := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd
  have hs : T.radius (T.coveringMap x) = threeHalvesRadius x := top.1 x hx
  have hR : R < threeHalvesRadius x := by rw [← hs]; exact hq
  obtain ⟨_, hsp⟩ := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hd).2 b W k hk
  have h1 := (hsp x hxW (T.farZone R) (isOpen_farZone T hd R) hq).1 c₀ hr.seed_on_farZone.isConfigurationOver
  have h1' := (hsp x hxW (T.farZone R) (isOpen_farZone T hd R) hq).1 c₀' hr'.seed_on_farZone.isConfigurationOver
  rw [hr.pullbackConfig_eq x hx hR] at h1
  rw [hr'.pullbackConfig_eq x hx hR] at h1'
  have e1 := congrArg WithLp.snd h1
  have e1' := congrArg WithLp.snd h1'
  simp only [fieldGaugeTransform, WithLp.toLp_snd] at e1 e1'
  rw [positiveAction_apply] at e1 e1'
  have hku := mem_unitary_components_of_mem_unitary (hk.transition.mem_unitary x hxW)
  have hH := hr.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx
  set K := (k x).2.2
  set Φ := c₀.matterField b (𝒜.chart b (T.coveringMap x))
  set Φ' := c₀'.matterField b (𝒜.chart b (T.coveringMap x))
  set w := (pullback (toBranchedFrame yy hyperbolicProductSeed) x).snd
  unfold CarriesMatterField
  apply quaternionMul_injective_of_mem_unitary hku.1
  rw [← groupAction_quaternionMul_comm]
  calc bifundamentalDoubletFirstRep.groupAction (star K * tubeGaugeMap H H' x * K) (bifundamentalDoubletFirstRep.quaternionMul (k x).1 Φ)
      = bifundamentalDoubletFirstRep.groupAction (star K * H' x) (bifundamentalDoubletFirstRep.groupAction (star (H x)) (bifundamentalDoubletFirstRep.quaternionMul (k x).1 (bifundamentalDoubletFirstRep.groupAction K Φ))) := by
        rw [groupAction_quaternionMul_comm, groupAction_quaternionMul_comm, groupAction_quaternionMul_comm, ← groupAction_mul_apply, ← groupAction_mul_apply, tubeGaugeMap]; simp only [mul_assoc]
    _ = bifundamentalDoubletFirstRep.groupAction (star K * H' x) w := by rw [← e1, groupAction_star_apply_of_eq hH rfl]
    _ = bifundamentalDoubletFirstRep.quaternionMul (k x).1 Φ' := by
        rw [groupAction_mul_apply, e1', groupAction_quaternionMul_comm, ← groupAction_mul_apply, unitary_star_mul_self hku.2, groupAction_one_apply]

theorem isSmoothSectionOn_adjointCocycle_adjointAction (b₂ : Fin 𝒜.numCharts) (ζ : InfinitesimalGaugeAlgebra 2 2) :
    B.adjointCocycle.IsSmoothSectionOn (𝒜.chart b₂).source (fun a y => InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b₂ y).2.2 ζ) := by
  refine ⟨fun a => ?_, fun a c y hy => ?_⟩
  · have hK : ContDiffOn ℝ ∞ (fun y => (B.liftedTransition a b₂ y).2.2) (𝒜.overlap a b₂) :=
      (contDiff_snd.comp contDiff_snd).comp_contDiffOn (B.contDiffOn_liftedTransition a b₂)
    have hsub : 𝒜.chartTargetOver (𝒜.chart b₂).source a ⊆ 𝒜.overlap a b₂ := fun y hy => hy
    have h3 : ContDiffOn ℝ ∞ (fun y => (B.liftedTransition a b₂ y).2.2 * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (B.liftedTransition a b₂ y).2.2) (𝒜.overlap a b₂) :=
      (hK.mul contDiffOn_const).mul (contDiffOn_star hK)
    exact (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn h3).mono hsub
  · have hy2 : y ∈ 𝒜.overlap a b₂ := hy.2
    obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a c b₂ y ⟨hy.1, hy2⟩
    have e1 := congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) hev.self_of_nhds
    simp only [Prod.snd_mul] at e1
    have hzu := mem_unitary_components_of_mem_unitary hz.1
    have hzc : ∀ g, z.2.2 * g = g * z.2.2 := fun g => by
      simpa using congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) (hz.2.1 (1, 1, g))
    show InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b₂ y).2.2 ζ = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a c) y) (InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition c b₂ (𝒜.transition a c y)).2.2 ζ)
    rw [SpinGaugeMonoid.gaugePart, ← adjointAction_mul_apply, e1, adjointAction_mul_apply, adjointAction_apply_of_central hzu.2 hzc]

variable (H H' : RealFourSpace → GaugeAmbientAlgebra 2 2)

def FibreRelated (x₁ x₂ : RealFourSpace) : Prop :=
  x₁ ∈ tube ρ ∧ x₂ ∈ tube ρ ∧ T.coveringMap x₁ = T.coveringMap x₂ ∧ ∃ M ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ c ∈ ineffectiveKernel,
    tubeGaugeMap H H' x₂ = c * star M * tubeGaugeMap H H' x₁ * M ∧ ∀ (Y : Set X) (ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra 2 2)), IsOpen Y → T.coveringMap x₁ ∈ Y →
      B.adjointCocycle.IsSmoothSectionOn Y ξ → T.pullbackGaugeAlgebra ξ x₂ = InfinitesimalGaugeAlgebra.adjointAction (star M) (T.pullbackGaugeAlgebra ξ x₁)

variable {T H H'}

theorem fibreRelated_refl [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (hx : x ∈ tube ρ) : FibreRelated T H H' x x :=
  ⟨hx, hx, rfl, 1, one_mem _, 1, one_mem_ineffectiveKernel, by simp, fun _ _ _ _ _ => by rw [star_one, adjointAction_one_apply]⟩

theorem fibreRelated_symm [Fact CoverCoordinateDeckProperties] {x₁ x₂ : RealFourSpace} (h : FibreRelated T H H' x₁ x₂) : FibreRelated T H H' x₂ x₁ := by
  obtain ⟨h1, h2, hψ, M, hM, c, hc, hG, hL⟩ := h
  refine ⟨h2, h1, hψ.symm, star M, star_mem_unitary hM, star c, star_mem_ineffectiveKernel hc, ?_, fun Y ξ hY hy hξ => ?_⟩
  · rw [hG, star_star]
    symm
    calc star c * M * (c * star M * tubeGaugeMap H H' x₁ * M) * star M
        = star c * (M * c) * star M * tubeGaugeMap H H' x₁ * (M * star M) := by simp only [mul_assoc]
      _ = star c * (c * M) * star M * tubeGaugeMap H H' x₁ * (M * star M) := by rw [← mul_comm_of_mem_ineffectiveKernel hc M]
      _ = (star c * c) * (M * star M) * tubeGaugeMap H H' x₁ * (M * star M) := by simp only [mul_assoc]
      _ = tubeGaugeMap H H' x₁ := by rw [unitary_star_mul_self (mem_unitary_of_mem_ineffectiveKernel hc), unitary_mul_star_self hM]; simp
  · rw [hL Y ξ hY (hψ ▸ hy) hξ, star_star, ← adjointAction_mul_apply, unitary_mul_star_self hM, adjointAction_one_apply]

theorem fibreRelated_trans [Fact CoverCoordinateDeckProperties] {x₁ x₂ x₃ : RealFourSpace} (h : FibreRelated T H H' x₁ x₂) (h' : FibreRelated T H H' x₂ x₃) :
    FibreRelated T H H' x₁ x₃ := by
  obtain ⟨h1, h2, hψ, M, hM, c, hc, hG, hL⟩ := h
  obtain ⟨-, h3, hψ', M', hM', c', hc', hG', hL'⟩ := h'
  refine ⟨h1, h3, hψ.trans hψ', M * M', unitary_mul_mem hM hM', c' * c, mul_mem_ineffectiveKernel hc' hc, ?_, fun Y ξ hY hy hξ => ?_⟩
  · rw [hG', hG, star_mul]
    calc c' * star M' * (c * star M * tubeGaugeMap H H' x₁ * M) * M'
        = c' * (c * (star M' * star M * tubeGaugeMap H H' x₁ * M * M')) := by
          simp only [mul_assoc]; rw [← mul_assoc (star M') c, ← mul_comm_of_mem_ineffectiveKernel hc (star M')]; simp only [mul_assoc]
      _ = c' * c * (star M' * star M) * tubeGaugeMap H H' x₁ * (M * M') := by simp only [mul_assoc]
  · rw [hL' Y ξ hY (hψ ▸ hy) hξ, hL Y ξ hY hy hξ, ← adjointAction_mul_apply, star_mul]

end
end RealizationUniqueness
end MonopoleEquations
