import MonopoleEquations.APrioriEstimates.SeedOrbitDistanceShallowDepth
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace APrioriDepthEstimates

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem distSeedOrbit_le_half_of_depth_le_bound [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent] [Fact AtlasPropertiesHold]
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (ht : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω Y : Set X} {ζ lam : X → ℝ}
    {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} {C j R K₁ W ε v η : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hP : S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v η) (hj : 2 ≤ j) (hcfg : S.metric.IsSmoothConfiguration c)
    (hsol : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c) {K δ ηM : ℝ} (hK : 0 < K)
    (hNear : S.IsNearSeedOrbit c {p | 0 ≤ S.depth p} δ)
    (hI3 : S.weightedIntegral (fun p => smoothStepUp 1 (S.depth p)) (fun a x => distSeedOrbit (c.matterField a x) ^ 2) ≤ K * (v + ε))
    (hM : ∀ (D : LocalConfiguration 2 2 RepresentationSpace) (f lam : RealFourSpace → ℝ), D.domain = ball 0 1 → D.IsPinnedSolution n f (fun _ => 1) lam →
      FrameBoundedOn D.frame D.domain 12 C → IteratedFDerivBoundedOn f D.domain 12 C → (∀ y ∈ D.domain, 1 ≤ lam y ∧ distSeedOrbit (D.spinor y) < δ) →
      (∀ ρ < 1, (∫ y in ball 0 ρ, distSeedOrbit (D.spinor y) ^ 2 * D.frame.volumeDensity y) ≤ ηM) → distSeedOrbit (D.spinor 0) ≤ δ / 2)
    (hKη : K * η ≤ ηM) :
    ∀ p, 3 / 2 ≤ S.depth p → S.depth p ≤ R → ∀ a, p ∈ (𝒜.chart a).source → distSeedOrbit (c.matterField a (𝒜.chart a p)) ≤ δ / 2 := by
  intro p hp1 hp2 a hpa
  have hA := hP.quantitativeControl
  have hok := hA.qualitative
  have hR := hP.add_ten_le
  obtain ⟨hv, hη0, hεη, hvεη⟩ := nonneg_and_add_le_mul_of_aPrioriHypotheses hP
  have hadm : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hpY : p ∈ Y := hA.sublevel_subset p hp2
  obtain ⟨Q, hQB, hQ⟩ := hA.exists_boundedChart p hpY
  obtain ⟨hmult, hQτ⟩ := hQ (by linarith)
  have hr : ∀ x ∈ ball (0 : RealFourSpace) 1, 1 ≤ S.depth (Q.map x) := by
    intro x hx
    have h := (le_and_le_of_abs_min_sub_min_le (hQτ x hx)).1
    have hm : min (S.depth p) R = S.depth p := min_eq_left hp2
    rw [hm] at h
    linarith
  have hO : IsOpen {q | 0 < S.depth q} := isOpen_lt continuous_const hok.contMDiff_depth.continuous
  have hlΩ := DepthCutoffSupport.mem_of_apply_ne_one S hok hj hP.isCouplingBoost
  have hSol := DepthCutoffSupport.isPinnedSolutionOn_of_isPerturbedSolution S ht hok hP.isCouplingBoost.contMDiff hlΩ hP.isInteriorPerturbation hsol hO
    (fun q hq => le_of_lt (by have : 0 < S.depth q := hq; linarith))
  obtain ⟨D, hDU, hframe, -, -, hpin, hdict⟩ := (@Fact.out QuasiChartPullbackExists _) δ₀ n ht X 𝒜 B S Ω hok p Q c hcfg
  have hpin1 := hpin 1 lam {q | 0 < S.depth q} (ball 0 1) isOpen_ball
    (fun x hx => ⟨hx, show 0 < S.depth (Q.map x) by linarith [hr x hx]⟩) hP.isCouplingBoost.contMDiff hlΩ hSol
  have hpin2 : (D.restrict (ball 0 1)).IsPinnedSolution n (S.conformalFactor ∘ Q.map) (fun _ => (1 : ℝ)) (lam ∘ Q.map) :=
    isPinnedSolution_congr hpin1
      (fun x hx => by
        rw [one_mul]; exact (DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := Q.map x) (by linarith [hr x hx])).1)
      (fun x _ => rfl) contDiffOn_const hpin1.contDiffOn_lam
  have hpt : ∀ y ∈ ball (0 : RealFourSpace) 1, 1 ≤ (lam ∘ Q.map) y ∧ distSeedOrbit (D.spinor y) < δ := by
    intro y hy
    have hb : Q.map y ∈ (𝒜.chart (𝒜.chartIndex (Q.map y))).source := hadm.mem_chart_chartIndex_source _
    obtain ⟨-, -, -, h4⟩ := hdict y hy (𝒜.chartIndex (Q.map y)) hb
    obtain ⟨-, hΩ, -, -⟩ := DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := Q.map y) (by linarith [hr y hy])
    refine ⟨hP.isCouplingBoost.one_le _, ?_⟩
    rw [(h4 hΩ).1]
    refine hNear _ _ ⟨(𝒜.chart _).map_source hb, ?_⟩
    show 0 ≤ S.depth ((𝒜.chart (𝒜.chartIndex (Q.map y))).symm (𝒜.chart (𝒜.chartIndex (Q.map y)) (Q.map y)))
    rw [(𝒜.chart _).left_inv hb]; linarith [hr y hy]
  have hτc := hok.contMDiff_depth.continuous
  have hucont : Continuous (fun q => smoothStepUp 1 (S.depth q)) :=
    Real.smoothTransition.continuous.comp ((continuous_const.mul (hτc.sub continuous_const)).add
      continuous_const)
  have husupp : tsupport (fun q => smoothStepUp 1 (S.depth q)) ⊆ Ω := by
    refine DepthCutoffSupport.tsupport_subset_of_le_depth S hok (a := 3 / 4) (by norm_num) fun q hq => ?_
    by_contra h; push Not at h; exact hq (smoothStepUp_eq_zero_of_le_sub (by linarith))
  have hCur := ((@Fact.out ScalarsCurrentsChartIndependent _) δ₀ n ht X 𝒜 B S Ω hok).1 c hcfg
  have hF := (hCur.2.2 _ hucont husupp).2.2.1
  have hF0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      0 ≤ 𝒜.localize (fun q => smoothStepUp 1 (S.depth q)) a x * distSeedOrbit (c.matterField a x) ^ 2 := fun a x _ =>
    mul_nonneg (smoothStepUp_nonneg _ _) (sq_nonneg _)
  have hint := setIntegral_ball_mul_volumeDensity_le Q hP.pos_and_le_one.1 hmult (frameBoundedOn_zero hQB.1) hF hF0
    (g := fun x => distSeedOrbit (D.spinor x) ^ 2) (fun x hx => by
      have hb : Q.map x ∈ (𝒜.chart (𝒜.chartIndex (Q.map x))).source := hadm.mem_chart_chartIndex_source _
      obtain ⟨-, -, -, h4⟩ := hdict x hx (𝒜.chartIndex (Q.map x)) hb
      obtain ⟨-, hΩ, -, -⟩ := DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := Q.map x) (by linarith [hr x hx])
      show _ = 𝒜.localize (fun q => smoothStepUp 1 (S.depth q)) (𝒜.chartIndex (Q.map x))
        (𝒜.chart (𝒜.chartIndex (Q.map x)) (Q.map x)) * distSeedOrbit (c.matterField (𝒜.chartIndex (Q.map x)) (𝒜.chart (𝒜.chartIndex (Q.map x)) (Q.map x))) ^ 2
      have hl : 𝒜.localize (fun q => smoothStepUp 1 (S.depth q)) (𝒜.chartIndex (Q.map x)) (𝒜.chart (𝒜.chartIndex (Q.map x)) (Q.map x)) = 1 := by
        show smoothStepUp 1 (S.depth ((𝒜.chart _).symm (𝒜.chart _ (Q.map x)))) = 1
        rw [(𝒜.chart _).left_inv hb]; exact smoothStepUp_eq_one_of_le (hr x hx)
      rw [hl, one_mul, (h4 hΩ).1])
  have hIF : S.metric.frameGeometry.integral (fun a x => 𝒜.localize (fun q => smoothStepUp 1 (S.depth q)) a x * distSeedOrbit (c.matterField a x) ^ 2)
      ≤ K * (v + ε) := hI3
  have hvol : D.frame.volumeDensity = Q.frame.volumeDensity := by rw [hframe]
  have hfin := hM (D.restrict (ball 0 1)) (S.conformalFactor ∘ Q.map) (lam ∘ Q.map) rfl hpin2
    (by show FrameBoundedOn D.frame (ball 0 1) 12 C; rw [hframe]; exact hQB.1)
    hQB.2.1 (fun y hy => hpt y hy) (fun ρ hρ => by
      show (∫ y in ball 0 ρ, distSeedOrbit (D.spinor y) ^ 2 * D.frame.volumeDensity y) ≤ ηM
      rw [hvol]
      refine (hint ρ hρ).trans ?_
      rw [div_le_iff₀ hP.pos_and_le_one.1]
      calc _ ≤ K * (v + ε) := hIF
        _ ≤ K * (η * W) := mul_le_mul_of_nonneg_left hvεη hK.le
        _ = (K * η) * W := by ring
        _ ≤ ηM * W := mul_le_mul_of_nonneg_right hKη hP.pos_and_le_one.1.le)
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  obtain ⟨-, -, -, h4⟩ := hdict 0 h0 a (by rw [Q.map_zero]; exact hpa)
  have hpΩ := (DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := p) (by linarith)).2.1
  have e0 := (h4 (by rw [Q.map_zero]; exact hpΩ)).1
  rw [Q.map_zero] at e0
  rw [← e0]
  exact hfin

end APrioriDepthEstimates
end MonopoleEquations
