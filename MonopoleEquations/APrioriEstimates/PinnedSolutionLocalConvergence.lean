import MonopoleEquations.APrioriEstimates.PinnedSolutionWeightedIntegralBound
import MonopoleEquations.APrioriEstimates.PinnedSolutionRestriction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PinnedSolutionLocalEstimates

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem eventually_integral_antiSelfDualFieldStrength_ball_le [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    [Fact ScalarsCurrentsChartIndependent] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {ε₀ δ δH j : ℝ} (hj : 0 < j)
    (hHE : ∀ K ρ₀ : ℝ, 0 < ρ₀ → ∃ r > 0, r ≤ ρ₀ ∧ ∀ e f lam a φ (x : RealFourSpace), IsUnitaryGaugeSolution e (ball x ρ₀) f lam a φ →
      FrameBoundedOn e (ball x ρ₀) 4 K → IteratedFDerivBoundedOn f (ball x ρ₀) 4 K → (∀ y ∈ ball x ρ₀, lam y ≤ K ∧ ‖φ y‖ ≤ δH) →
      (∫ y in ball x r, ‖antiSelfDualFieldStrength e (fun z => seedPotential e f z + a z) y‖ ^ 2 * e.volumeDensity y) ≤ ε₀)
    (hδH : δ ≤ δH) (hδ0 : δ ≤ δ₀)
    {S : ℝ → ConformalStructureData B} {Ω : Set X} {lam : ℝ → X → ℝ} (hSP : IsSmoothStructureFamily S) (hSadm : ∀ s, (S s).Admissible Ω)
    (hlsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => lam z.1 z.2))
    (hl1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, 1 ≤ lam s p)
    {w : ℕ → ℝ × Configuration 𝒜 2 2 RepresentationSpace} {t₀ : ℝ} (hw : ∀ k, (w k).1 ∈ Icc (0 : ℝ) 1)
    (ht : Tendsto (fun k => (w k).1) atTop (𝓝 t₀)) (hdom : ∀ k, (w k).2 ∈ (S (w k).1).nearSeedDomain δ)
    (hsol : ∀ k, (S (w k).1).IsPinnedSolutionOn n 1 (lam (w k).1) {p | 0 < (S (w k).1).depth p} (w k).2)
    (hI : ∀ k, (S (w k).1).weightedIntegral (fun p => stepCutoff j ((S (w k).1).depth p)) ((S (w k).1).antiSelfDualFieldStrengthSq (w k).2) ≤ ε₀) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ ρ > 0, closedBall x ρ ⊆ 𝒜.chartTarget a ∧ ∀ᶠ k in atTop,
      (∫ y in ball x ρ, ‖antiSelfDualFieldStrength ((S (w k).1).metric.frame a) ((w k).2.potential a) y‖ ^ 2 * ((S (w k).1).metric.frame a).volumeDensity y) ≤ ε₀ := by
  intro a x hx
  have hAtl : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hU := hAtl.isOpen_chartTarget a
  have hTc := (contDiffOn_localize_prod (𝒜 := 𝒜) (F := fun s => (S s).depth) hSP.2.2.2 a).continuousOn
  set T : ℝ × RealFourSpace → ℝ := fun z => 𝒜.localize ((fun s => (S s).depth) z.1) a z.2 with hTdef
  rcases lt_or_ge (T (t₀, x)) j with hlt | hge
  · obtain ⟨ρ, hρ, hρU, hev⟩ := exists_closedBall_eventually_lt hU hTc hx hlt
    refine ⟨ρ, hρ, hρU, ?_⟩
    filter_upwards [ht.eventually hev] with k hk
    refine (integral_ball_le_weightedIntegral hT (S (w k).1) (hSadm _) (hdom k).1
      (χ := fun p => stepCutoff j ((S (w k).1).depth p))
      (Real.smoothTransition.continuous.comp (continuous_const.sub (hSadm _).contMDiff_depth.continuous))
      (fun p => Real.smoothTransition.nonneg _) (ball_subset_closedBall.trans hρU)
      (fun y hy => ?_)).trans (hI k)
    have := hk y (ball_subset_closedBall hy)
    exact Real.smoothTransition.one_of_one_le (by simp only [hTdef, FiniteAtlas.localize, Function.comp] at this; linarith)
  · obtain ⟨ρ₀, hρ₀, hρ₀U, hev⟩ := exists_closedBall_eventually_gt hU hTc hx (c := 0) (by linarith)
    obtain ⟨K1, hK1⟩ := exists_uniform_bound_iteratedFDeriv_slice hU (hSP.1 a) hρ₀U 4
    obtain ⟨K2, hK2⟩ := exists_bound_norm_inverse (F := fun z => (S z.1).metric.frame a z.2) (hSP.1 a).continuousOn
      (fun s y hy => ((S s).metric.frame_isSmoothOn a).isInvertible y hy) hρ₀U
    obtain ⟨K3, hK3⟩ := exists_uniform_bound_iteratedFDeriv_slice hU (contDiffOn_localize_prod (𝒜 := 𝒜) (F := fun s => (S s).conformalFactor) hSP.2.1 a) hρ₀U 4
    obtain ⟨K4, hK4⟩ := exists_uniform_bound_iteratedFDeriv_slice hU (contDiffOn_localize_prod (𝒜 := 𝒜) (F := lam) hlsm a) hρ₀U 0
    set K := max (max K1 K2) (max K3 K4) with hK
    have hK1' : K1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have hK2' : K2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have hK3' : K3 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hK4' : K4 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨r, hr, hrρ, hHr⟩ := hHE K ρ₀ hρ₀
    refine ⟨r, hr, (closedBall_subset_closedBall hrρ).trans hρ₀U, ?_⟩
    filter_upwards [ht.eventually hev] with k hk
    have hs := hw k
    have hpos : ∀ y ∈ ball x ρ₀, 0 < 𝒜.localize (S (w k).1).depth a y := fun y hy => hk y (ball_subset_closedBall hy)
    have hyU : ∀ y ∈ ball x ρ₀, y ∈ 𝒜.chartTarget a := fun y hy => hρ₀U (ball_subset_closedBall hy)
    obtain ⟨α, φ, hsolU, hφ, hfM⟩ := exists_isUnitaryGaugeSolution_norm_fieldStrength_eq hT (hSadm (w k).1) (hdom k).1 (hsol k) (a := a) (x := x)
      (ρ₀ := ρ₀) (δ := δ) (fun y hy => ⟨hyU y hy, hpos y hy⟩) (fun y hy => by linarith [hpos y hy])
      (fun y hy => hl1 _ hs _) (fun y hy => (hdom k).2 a y ⟨hyU y hy, (hpos y hy).le⟩) hδ0
    have hbound := hHr ((S (w k).1).metric.frame a) (𝒜.localize (S (w k).1).conformalFactor a) (𝒜.localize (lam (w k).1) a) α φ x hsolU
      (fun y hy => ⟨(hK2 _ hs y (ball_subset_closedBall hy)).trans hK2',
        fun i hi => (hK1 _ hs y hy i hi).trans hK1'⟩)
      (fun y hy i hi => (hK3 _ hs y hy i hi).trans hK3')
      (fun y hy => ⟨?_, (hφ y hy).le.trans hδH⟩)
    · calc _ = ∫ y in ball x r, ‖antiSelfDualFieldStrength ((S (w k).1).metric.frame a)
            (fun z => seedPotential ((S (w k).1).metric.frame a) (𝒜.localize (S (w k).1).conformalFactor a) z + α z) y‖ ^ 2 *
              ((S (w k).1).metric.frame a).volumeDensity y :=
            setIntegral_congr_fun measurableSet_ball fun y hy => by
              simp only [hfM y (ball_subset_ball hrρ hy)]
        _ ≤ ε₀ := hbound
    · have h4 := hK4 _ hs y hy 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at h4
      exact (le_abs_self _).trans (h4.trans hK4')

theorem near_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {S : ℝ → ConformalStructureData B}
    (hSP : IsSmoothStructureFamily S) {w : ℕ → ℝ × Configuration 𝒜 2 2 RepresentationSpace} {t₀ δ : ℝ} (hδ : 0 < δ)
    (ht : Tendsto (fun k => (w k).1) atTop (𝓝 t₀)) {g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)} (hg : ∀ k, B.IsGaugeTransformation (g k))
    {c₀ : Configuration 𝒜 2 2 RepresentationSpace}
    (hconv : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => ((S (w k).1).metric.applyGauge (g k) (w k).2).matterField a) (c₀.matterField a))
    (hd : ∀ k, ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | -1 ≤ (S (w k).1).depth p} a, distSeedOrbit ((w k).2.matterField a x) ≤ δ / 2) :
    (S t₀).IsNearSeedOrbit c₀ {p | 0 ≤ (S t₀).depth p} δ := by
  intro a x hx
  have hSC : TendstoSmoothLocallyProperties := Fact.out
  have hpt := ((hSC ℕ RealFourSpace RepresentationSpace (𝒜.chartTarget a) _ _).1 atTop (hconv a)).2.2.1 x hx.1
  have hτc : Continuous (fun s => (S s).depth ((𝒜.chart a).symm x)) :=
    hSP.2.2.2.continuous.comp (continuous_id.prodMk continuous_const)
  have hx2 : (0 : ℝ) ≤ (S t₀).depth ((𝒜.chart a).symm x) := hx.2
  have hev : ∀ᶠ k in atTop, -1 < (S (w k).1).depth ((𝒜.chart a).symm x) :=
    ((hτc.tendsto t₀).comp ht).eventually (lt_mem_nhds (by linarith))
  have hle : ∀ᶠ k in atTop, distSeedOrbit (((S (w k).1).metric.applyGauge (g k) (w k).2).matterField a x) ≤ δ / 2 := by
    filter_upwards [hev] with k hk
    show distSeedOrbit (bifundamentalDoubletFirstRep.groupAction (g k a x) ((w k).2.matterField a x)) ≤ δ / 2
    rw [(hT.distSeedOrbit_invariant _).1 _ ((hg k).mem_unitary a x hx.1)]
    exact hd k a x ⟨hx.1, hk.le⟩
  have hdc : Continuous distSeedOrbit := by unfold distSeedOrbit; exact continuous_infDist_pt _
  have := le_of_tendsto ((hdc.tendsto _).comp hpt) hle
  show distSeedOrbit (c₀.matterField a x) < δ
  linarith
end

end PinnedSolutionLocalEstimates
end MonopoleEquations
