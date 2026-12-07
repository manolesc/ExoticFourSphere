import MonopoleEquations.APrioriEstimates.DepthCutoffSupport
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace APrioriDepthEstimates

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem frameBoundedOn_zero {e : Frame} {S : Set RealFourSpace} {k : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K) : FrameBoundedOn e S 0 K :=
  fun x hx => ⟨(h x hx).1, fun j hj => (h x hx).2 j (by omega)⟩

theorem nonneg_and_add_le_mul_of_aPrioriHypotheses {Ω Y : Set X} {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} {S : ConformalStructureData B}
    {C j R K₁ W ε v η : ℝ} (hP : S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v η) :
    0 ≤ v ∧ 0 ≤ η ∧ ε ≤ η ∧ (v + ε) ≤ η * W := by
  have hv : 0 ≤ v := le_trans ENNReal.toReal_nonneg hP.quantitativeControl.volume_cutoff_ne_one_le
  have h1 := hP.nonneg_and_add_le_mul; have h2 := hP.pos_and_le_one
  have hη : 0 ≤ η := by
    by_contra h; push Not at h; nlinarith [mul_neg_of_neg_of_pos h h2.1]
  refine ⟨hv, hη, ?_, by linarith⟩
  nlinarith [mul_le_of_le_one_right hη h2.2]

theorem distSeedOrbit_lt_half_of_depth_le_three_halves [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact DoubletFirstMomentNormSqDecomp]
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (ht : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω Y : Set X} {ζ lam : X → ℝ}
    {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} {C j R K₁ W ε v η : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hP : S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v η) (hj : 2 ≤ j) (hcfg : S.metric.IsSmoothConfiguration c)
    (hsol : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c) {K δ ηE : ℝ} (hK : 0 < K)
    (hC0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K)
    (hDef : S.cutoffDefectEnergy ζ (fun p => stepCutoff j (S.depth p)) c ≤ K * (v + ε))
    (hE : ∀ (D : LocalConfiguration 2 2 RepresentationSpace) (f : RealFourSpace → ℝ), D.domain = ball 0 1 → D.IsPinnedSolution n f (fun _ => 1) (fun _ => 1) →
      FrameBoundedOn D.frame D.domain 12 (max C K) → IteratedFDerivBoundedOn f D.domain 12 (max C K) →
      (∀ y ∈ D.domain, ‖D.spinor y‖ ≤ max C K ∧ D.frame.IsApproxParallelComplexStructureAt f ηE y) →
      (∀ ρ < 1, (∫ y in ball 0 ρ, defectDensity D.frame f D.potential D.spinor y * D.frame.volumeDensity y) ≤ ηE) → distSeedOrbit (D.spinor 0) < δ / 2)
    (hηE : η ≤ ηE) (hKη : K * η ≤ ηE) :
    ∀ p, -1 ≤ S.depth p → S.depth p ≤ 3 / 2 → ∀ a, p ∈ (𝒜.chart a).source → distSeedOrbit (c.matterField a (𝒜.chart a p)) < δ / 2 := by
  intro p hp1 hp2 a hpa
  have hA := hP.quantitativeControl
  have hok := hA.qualitative
  have hR := hP.add_ten_le
  obtain ⟨hv, hη0, hεη, hvεη⟩ := nonneg_and_add_le_mul_of_aPrioriHypotheses hP
  have hadm : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hpY : p ∈ Y := hA.sublevel_subset p (by linarith)
  obtain ⟨Q, hQB, hQ⟩ := hA.exists_boundedChart p hpY
  obtain ⟨hmult, hQτ⟩ := hQ (by linarith)
  have hr : ∀ x ∈ ball (0 : RealFourSpace) 1, -3 / 2 ≤ S.depth (Q.map x) ∧ S.depth (Q.map x) ≤ 2 := by
    intro x hx
    have h := le_and_le_of_abs_min_sub_min_le (hQτ x hx)
    have hm : min (S.depth p) R = S.depth p := min_eq_left (by linarith)
    rw [hm] at h
    exact ⟨by linarith [h.1], by linarith [h.2 (by linarith)]⟩
  have hO : IsOpen {q | -2 < S.depth q} := isOpen_lt continuous_const hok.contMDiff_depth.continuous
  have hlΩ := DepthCutoffSupport.mem_of_apply_ne_one S hok hj hP.isCouplingBoost
  have hSol := DepthCutoffSupport.isPinnedSolutionOn_of_isPerturbedSolution S ht hok hP.isCouplingBoost.contMDiff hlΩ hP.isInteriorPerturbation hsol hO
    (fun q hq => le_of_lt (by have : -2 < S.depth q := hq; linarith))
  obtain ⟨D, hDU, hframe, -, -, hpin, hdict⟩ := (@Fact.out QuasiChartPullbackExists _) δ₀ n ht X 𝒜 B S Ω hok p Q c hcfg
  have hpin1 := hpin 1 lam {q | -2 < S.depth q} (ball 0 1) isOpen_ball
    (fun x hx => ⟨hx, show -2 < S.depth (Q.map x) by linarith [(hr x hx).1]⟩) hP.isCouplingBoost.contMDiff hlΩ hSol
  have hpin2 : (D.restrict (ball 0 1)).IsPinnedSolution n (S.conformalFactor ∘ Q.map) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) :=
    isPinnedSolution_congr hpin1
      (fun x hx => by
        rw [one_mul]; exact (DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := Q.map x) (by linarith [(hr x hx).1])).1)
      (fun x hx => hP.isCouplingBoost.eq_one_of_depth_le (Q.map x) (by linarith [(hr x hx).2])) contDiffOn_const contDiffOn_const
  have hpt : ∀ y ∈ ball (0 : RealFourSpace) 1, ‖D.spinor y‖ ≤ max C K ∧ D.frame.IsApproxParallelComplexStructureAt (S.conformalFactor ∘ Q.map) ηE y := by
    intro y hy
    have hb : Q.map y ∈ (𝒜.chart (𝒜.chartIndex (Q.map y))).source := hadm.mem_chart_chartIndex_source _
    obtain ⟨h1, -, -, h4⟩ := hdict y hy (𝒜.chartIndex (Q.map y)) hb
    obtain ⟨-, hΩ, hts, -⟩ := DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := Q.map y) (by linarith [(hr y hy).1])
    have hyY : Q.map y ∈ Y := hA.sublevel_subset _ (by linarith [(hr y hy).2])
    refine ⟨?_, ?_⟩
    · rw [h1]; exact (hC0 _ _ ((𝒜.chart _).map_source hb)).trans (le_max_right _ _)
    · have hkv := hA.approx_logPotential_on_support (𝒜.chartIndex (Q.map y)) (𝒜.chart (𝒜.chartIndex (Q.map y)) (Q.map y))
        ⟨(𝒜.chart _).map_source hb, by
          show (𝒜.chart (𝒜.chartIndex (Q.map y))).symm (𝒜.chart (𝒜.chartIndex (Q.map y)) (Q.map y)) ∈ tsupport ζ ∩ Y
          rw [(𝒜.chart _).left_inv hb]; exact ⟨hts, hyY⟩⟩
      exact isApproxParallelComplexStructureAt_mono ((h4 hΩ).2.2.2.2.2 ε hkv) (hεη.trans hηE)
  have hτc := hok.contMDiff_depth.continuous
  have hζc := hA.contMDiff_cutoff.continuous
  have hucont : Continuous (fun q => stepCutoff j (S.depth q) * ζ q ^ 2) :=
    (Real.smoothTransition.continuous.comp (continuous_const.sub hτc)).mul (hζc.pow 2)
  have husupp : tsupport (fun q => stepCutoff j (S.depth q) * ζ q ^ 2) ⊆ Ω := by
    refine (closure_mono (fun q hq => ?_)).trans (DepthCutoffSupport.tsupport_subset_of_quantitativeControl S hA)
    rw [Function.mem_support] at hq ⊢
    intro h; apply hq; simp [h]
  have hCur := ((@Fact.out ScalarsCurrentsChartIndependent _) δ₀ n ht X 𝒜 B S Ω hok).1 c hcfg
  have hF := (hCur.2.2 _ hucont husupp).1
  have hF0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      0 ≤ 𝒜.localize (fun q => stepCutoff j (S.depth q) * ζ q ^ 2) a x * S.localDefectDensity c a x := fun a x _ =>
    mul_nonneg (mul_nonneg (stepCutoff_nonneg _ _) (sq_nonneg _)) (defect_nonneg _ _ _ _ _)
  have hint := setIntegral_ball_mul_volumeDensity_le Q hP.pos_and_le_one.1 hmult (frameBoundedOn_zero hQB.1) hF hF0
    (g := fun x => defectDensity D.frame (S.conformalFactor ∘ Q.map) D.potential D.spinor x) (fun x hx => by
      have hb : Q.map x ∈ (𝒜.chart (𝒜.chartIndex (Q.map x))).source := hadm.mem_chart_chartIndex_source _
      obtain ⟨-, hfM, -, h4⟩ := hdict x hx (𝒜.chartIndex (Q.map x)) hb
      obtain ⟨-, hΩ, -, hz⟩ := DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := Q.map x) (by linarith [(hr x hx).1])
      obtain ⟨-, hpol, hcov, -⟩ := h4 hΩ
      show _ = 𝒜.localize (fun q => stepCutoff j (S.depth q) * ζ q ^ 2) (𝒜.chartIndex (Q.map x))
        (𝒜.chart (𝒜.chartIndex (Q.map x)) (Q.map x)) * S.localDefectDensity c (𝒜.chartIndex (Q.map x)) (𝒜.chart (𝒜.chartIndex (Q.map x)) (Q.map x))
      have hl : 𝒜.localize (fun q => stepCutoff j (S.depth q) * ζ q ^ 2) (𝒜.chartIndex (Q.map x))
          (𝒜.chart (𝒜.chartIndex (Q.map x)) (Q.map x)) = 1 := by
        show stepCutoff j (S.depth ((𝒜.chart _).symm (𝒜.chart _ (Q.map x)))) * ζ ((𝒜.chart _).symm (𝒜.chart _ (Q.map x))) ^ 2 = 1
        rw [(𝒜.chart _).left_inv hb, hz, stepCutoff_eq_one_of_le (by linarith [(hr x hx).2])]; norm_num
      rw [hl, one_mul]
      simp only [ConformalStructureData.localDefectDensity, defectDensity]
      rw [hpol, hcov, hfM])
  have hmeas := (@Fact.out IntegralPropertiesHold _) S.metric.frameGeometry
  have hfm : 0 ≤ S.weightedIntegral (fun p => stepCutoff j (S.depth p)) (S.antiSelfDualFieldStrengthSq c) :=
    hmeas.integral_nonneg fun a x _ => mul_nonneg (stepCutoff_nonneg _ _) (sq_nonneg _)
  have hIF : S.metric.frameGeometry.integral (fun a x => 𝒜.localize (fun q => stepCutoff j (S.depth q) * ζ q ^ 2) a x * S.localDefectDensity c a x)
      ≤ K * (v + ε) := by
    simp only [ConformalStructureData.cutoffDefectEnergy] at hDef
    have e1 : S.weightedIntegral (fun p => stepCutoff j (S.depth p) * ζ p ^ 2) (S.localDefectDensity c) = S.metric.frameGeometry.integral
      (fun a x => 𝒜.localize (fun q => stepCutoff j (S.depth q) * ζ q ^ 2) a x * S.localDefectDensity c a x) := rfl
    linarith
  have hvol : D.frame.volumeDensity = Q.frame.volumeDensity := by rw [hframe]
  have hfin := hE (D.restrict (ball 0 1)) (S.conformalFactor ∘ Q.map) rfl hpin2
    (by show FrameBoundedOn D.frame (ball 0 1) 12 (max C K); rw [hframe]; exact frameBoundedOn_mono hQB.1 (le_max_left _ _))
    (functionBoundedOn_mono hQB.2.1 (le_max_left _ _)) (fun y hy => hpt y hy) (fun ρ hρ => by
      show (∫ y in ball 0 ρ, defectDensity D.frame (S.conformalFactor ∘ Q.map) D.potential D.spinor y * D.frame.volumeDensity y) ≤ ηE
      rw [hvol]
      refine (hint ρ hρ).trans ?_
      rw [div_le_iff₀ hP.pos_and_le_one.1]
      calc _ ≤ K * (v + ε) := hIF
        _ ≤ K * (η * W) := mul_le_mul_of_nonneg_left hvεη hK.le
        _ = (K * η) * W := by ring
        _ ≤ ηE * W := mul_le_mul_of_nonneg_right hKη hP.pos_and_le_one.1.le)
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  obtain ⟨-, -, -, h4⟩ := hdict 0 h0 a (by rw [Q.map_zero]; exact hpa)
  have hpΩ := (DepthCutoffSupport.cutoff_eq_one_and_mem_of_neg_two_le_depth S hA (p := p) (by linarith)).2.1
  have e0 := (h4 (by rw [Q.map_zero]; exact hpΩ)).1
  rw [Q.map_zero] at e0
  rw [← e0]
  exact hfin

end APrioriDepthEstimates
end MonopoleEquations
