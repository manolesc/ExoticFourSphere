import MonopoleEquations.ControlledCharts.FaceChartData
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection
section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus]

theorem exists_faceChartData (k : Parameters) (D : TubeFace) (s1 : ℝ) {w0 : ℂ} (hw0 : w0 ≠ 0) (hw1 : w0 ≠ 1)
    (hTC : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → TubeCoordChangeNormalizedAt k D w) (R : ComplexTwoSpace → ℝ)
    (hR : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear R (0, w) ∧ R (0, w) = 0 ∧
      ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → R p = tubeLogDensityRatio k D p) (uh : ComplexTwoSpace → ℝ)
    (hF : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear uh (0, w) ∧ complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (0, w)) ∈ posDefComplexLinearOperators ∧
      ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → complexSecondDeriv (logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p))
    (hgam : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection s1 D) w) :
    ∃ (Ps : ComplexTwoSpace → ComplexTwoSpace) (ρ g U : RealFourSpace → ℝ) (δ η C cp : ℝ), FaceChartData k D s1 w0 Ps ρ g U δ η C cp := by
  obtain ⟨hM, -, hM1, hW1, hld, hev⟩ := hTC w0 hw0 hw1
  have htau0 : tubeCoordChange k D (0, w0) = (0, w0) := tubeCoordChange_zero_fst_eq hM1 hW1
  set Ψ := hld.localInverse with hΨ
  have h0S : ((0, w0) : ComplexTwoSpace) ∈ Ψ.source := by
    have := hld.localInverse_mem_source; rwa [htau0] at this
  have h0T : ((0, w0) : ComplexTwoSpace) ∈ Ψ.target := hld.localInverse_mem_target
  have hS : IsOpen Ψ.source := Ψ.open_source
  have hT : IsOpen Ψ.target := Ψ.open_target
  have hPs0 : Ψ (0, w0) = (0, w0) := by
    have := hld.localInverse_left_inv h0T; rwa [htau0] at this
  have hPsC : ContDiffOn ℝ ∞ Ψ Ψ.source := contMDiffOn_iff_contDiffOn.1 hld.localInverse_contMDiffOn
  have hright : ∀ q ∈ Ψ.source, tubeCoordChange k D (Ψ q) = q := fun q hq => hld.localInverse_right_inv hq
  have hleft : ∀ p ∈ Ψ.target, Ψ (tubeCoordChange k D p) = p := fun p hp => hld.localInverse_left_inv hp
  have hmaps : ∀ q ∈ Ψ.source, Ψ q ∈ Ψ.target := fun q hq => Ψ.toPartialEquiv.map_source hq
  let G : Set ComplexTwoSpace := {p | p ∈ Ψ.target ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ ContDiffAt ℝ ∞ R p ∧
    ContDiffAt ℝ ∞ (tubeCoordChangeFactor k D) p ∧ tubeCoordChangeFactor k D p ≠ 0 ∧ ContDiffAt ℝ ∞ (rampedDepthCorrection s1 D) p.2 ∧ ContDiffAt ℝ ∞ uh p ∧
    (p.1 ≠ 0 → (rawFaceChart D p ∈ genericLocus ∧ IsHolomorphicWithSignAt (faceChart D) 1 p ∧ p ∈ tubeDomain k D ∧ tubeChart k D p = faceChart D (tubeCoordChange k D p)) ∧
      R p = tubeLogDensityRatio k D p ∧ complexSecondDeriv (logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p))}
  have hG : G ∈ 𝓝 ((0, w0) : ComplexTwoSpace) := by
    have c2 : ContinuousAt (fun p : ComplexTwoSpace => p.2) ((0, w0) : ComplexTwoSpace) := continuous_snd.continuousAt
    have cM : ContinuousAt (tubeCoordChangeFactor k D) ((0, w0) : ComplexTwoSpace) := hM.self_of_nhds.continuousAt
    have eg : ∀ᶠ p in 𝓝 ((0, w0) : ComplexTwoSpace), ContDiffAt ℝ ∞ (rampedDepthCorrection s1 D) p.2 :=
      (continuous_snd.tendsto ((0 : ℂ), w0)).eventually (hgam w0 hw0 hw1)
    filter_upwards [hT.mem_nhds h0T, c2.eventually_ne hw0, c2.eventually_ne hw1, (hR w0 hw0 hw1).1, hM,
      cM.eventually_ne (by rw [hM1]; exact one_ne_zero), eg, (hF w0 hw0 hw1).1, hev, (hR w0 hw0 hw1).2.2,
      (hF w0 hw0 hw1).2.2] with p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun h => ⟨a9 h, a10 h, a11 h⟩⟩
  obtain ⟨ε0, hε0, hG0⟩ := Metric.mem_nhds_iff.1 hG
  have hPc : ContinuousAt Ψ ((0, w0) : ComplexTwoSpace) := (hPsC.continuousOn.continuousAt (hS.mem_nhds h0S))
  have h1n : Ψ.source ∩ Ψ ⁻¹' (ball ((0, w0) : ComplexTwoSpace) ε0) ∩ ball ((0, w0) : ComplexTwoSpace) ε0 ∈ 𝓝 ((0, w0) : ComplexTwoSpace) := by
    refine Filter.inter_mem (Filter.inter_mem (hS.mem_nhds h0S) ?_) (ball_mem_nhds _ hε0)
    exact hPc.preimage_mem_nhds (by rw [hPs0]; exact ball_mem_nhds _ hε0)
  obtain ⟨ε1, hε1, hG1⟩ := Metric.mem_nhds_iff.1 h1n
  set ys : RealFourSpace := complexPairToRealFourSpace ((0, w0) : ComplexTwoSpace) with hysd
  have hys : realFourSpaceToComplexPair ys = (0, w0) := realFourSpaceToComplexPair_complexPairToRealFourSpace _
  have hys1 : (realFourSpaceToComplexPair ys).1 = 0 := by rw [hys]
  obtain ⟨r1, hr1, hr1e, hr11⟩ : ∃ r1 : ℝ, 0 < r1 ∧ r1 ≤ ε1 ∧ r1 ≤ 1 := ⟨min ε1 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  have key : ∀ x ∈ ball ys r1, realFourSpaceToComplexPair x ∈ Ψ.source ∧ Ψ (realFourSpaceToComplexPair x) ∈ G ∧ realFourSpaceToComplexPair x ∈ G := by
    intro x hx
    have hq : realFourSpaceToComplexPair x ∈ ball ((0, w0) : ComplexTwoSpace) ε1 := by
      have := realFourSpaceToComplexPair_mem_ball hx; rw [hys] at this; exact ball_subset_ball hr1e this
    obtain ⟨⟨a, b⟩, c⟩ := hG1 hq
    exact ⟨a, hG0 b, hG0 c⟩
  let ρ : RealFourSpace → ℝ := fun x => R (Ψ (realFourSpaceToComplexPair x))
  let g : RealFourSpace → ℝ := fun x => faceMultiplicity D * (logNorm (tubeCoordChangeFactor k D (Ψ (realFourSpaceToComplexPair x))) + rampedDepthCorrection s1 D (Ψ (realFourSpaceToComplexPair x)).2)
  let U : RealFourSpace → ℝ := uh ∘ realFourSpaceToComplexPair
  have cPs : ∀ x ∈ ball ys r1, ContDiffAt ℝ ∞ (fun x => Ψ (realFourSpaceToComplexPair x)) x := fun x hx =>
    contDiffAt_comp_realFourSpaceToComplexPair (hPsC.contDiffAt (hS.mem_nhds (key x hx).1))
  have sρ : ∀ x ∈ ball ys r1, ContDiffAt ℝ ∞ ρ x := fun x hx =>
    (key x hx).2.1.2.2.2.1.comp x (cPs x hx)
  have sg : ∀ x ∈ ball ys r1, ContDiffAt ℝ ∞ g x := by
    intro x hx
    obtain ⟨-, -, -, -, hMc, hM0, hgc, -⟩ := (key x hx).2.1
    have h1 : ContDiffAt ℝ ∞ ((tubeCoordChangeFactor k D) ∘ (fun x => Ψ (realFourSpaceToComplexPair x))) x := hMc.comp x (cPs x hx)
    have h2 : ContDiffAt ℝ ∞ (logNorm ∘ ((tubeCoordChangeFactor k D) ∘ (fun x => Ψ (realFourSpaceToComplexPair x)))) x := by
      have : ContDiffAt ℝ ∞ logNorm (tubeCoordChangeFactor k D (Ψ (realFourSpaceToComplexPair x))) :=
        (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hM0)).comp _ (contDiffAt_norm ℝ hM0)
      exact this.comp x h1
    have h3 : ContDiffAt ℝ ∞ ((rampedDepthCorrection s1 D) ∘ Prod.snd ∘ (fun x => Ψ (realFourSpaceToComplexPair x))) x :=
      hgc.comp x (contDiffAt_snd.comp x (cPs x hx))
    exact contDiffAt_const.mul (h2.add h3)
  have sU : ∀ x ∈ ball ys r1, ContDiffAt ℝ ∞ U x := fun x hx =>
    contDiffAt_comp_realFourSpaceToComplexPair (key x hx).2.2.2.2.2.2.2.2.2.1
  obtain ⟨Cρ, hCρ, bρ⟩ := exists_bound_iterated_fderiv_three_on_ball_half sρ
  obtain ⟨Cg, hCg, bg⟩ := exists_bound_iterated_fderiv_three_on_ball_half sg
  have hUs : IsSmoothNear U ys := by
    filter_upwards [ball_mem_nhds ys hr1] with x hx using sU x hx
  have hlev : complexSecondDeriv U ys ∈ posDefComplexLinearOperators := by
    have := (hF w0 hw0 hw1).2.1; exact this
  obtain ⟨cp, hcp, r2, hr2, hpos⟩ := exists_uniform_sq_norm_le_inner_near_of_continuousAt ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv hUs).self_of_nhds.continuousAt hlev.1
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r1 / 2 ∧ δ ≤ r2 :=
    ⟨min (r1 / 2) r2, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hsub : ∀ x ∈ ball ys δ, x ∈ ball ys r1 ∧ x ∈ ball ys (r1 / 2) ∧ x ∈ ball ys r2 := by
    intro x hx
    exact ⟨ball_subset_ball (by linarith) hx, ball_subset_ball hδa hx, ball_subset_ball hδb hx⟩
  have hτc : ContinuousAt (tubeCoordChange k D) ((0, w0) : ComplexTwoSpace) := by
    obtain ⟨Φ, hx, heq⟩ := hld
    have h1 : ContMDiffAt modelComplexTwoSpace modelComplexTwoSpace ∞ Φ ((0, w0) : ComplexTwoSpace) := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)
    have h2 : tubeCoordChange k D =ᶠ[𝓝 ((0, w0) : ComplexTwoSpace)] Φ := Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) heq
    exact h1.continuousAt.congr h2.symm
  have hηn : Ψ.target ∩ G ∩ tubeCoordChange k D ⁻¹' ball ((0, w0) : ComplexTwoSpace) (δ / 2) ∈ 𝓝 ((0, w0) : ComplexTwoSpace) := by
    refine Filter.inter_mem (Filter.inter_mem (hT.mem_nhds h0T) hG) ?_
    exact hτc.preimage_mem_nhds (by rw [htau0]; exact ball_mem_nhds _ (by positivity))
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.1 hηn
  refine ⟨Ψ, ρ, g, U, δ, η, max Cρ Cg, cp, ?_⟩
  exact
  { radius_pos := hδ
    radius_le_one := by linarith
    eta_pos := hη
    bound_nonneg := le_max_of_le_left hCρ
    coercivity_pos := hcp
    contDiffAt_densityRatio := fun x hx => sρ x (hsub x hx).1
    contDiffAt_remainder := fun x hx => sg x (hsub x hx).1
    densityRatio_eq_zero_of_fst_eq_zero := by
      intro x hx hx1
      obtain ⟨-, hG2, hGq⟩ := key x (hsub x hx).1
      have e : realFourSpaceToComplexPair x = (0, (realFourSpaceToComplexPair x).2) := Prod.ext hx1 rfl
      obtain ⟨hqT, hq0, hq1, -⟩ := hGq
      obtain ⟨-, -, hm1, hw1', -, -⟩ := hTC (realFourSpaceToComplexPair x).2 hq0 hq1
      have ht : tubeCoordChange k D (realFourSpaceToComplexPair x) = realFourSpaceToComplexPair x := by rw [e, tubeCoordChange_zero_fst_eq hm1 hw1']
      have hP : Ψ (realFourSpaceToComplexPair x) = realFourSpaceToComplexPair x := by have := hleft _ hqT; rwa [ht] at this
      show R (Ψ (realFourSpaceToComplexPair x)) = 0
      rw [hP, e]; exact (hR _ hq0 hq1).2.1
    norm_fderiv_densityRatio_le := fun x hx => by
      obtain ⟨-, a, b, c⟩ := bρ x (hsub x hx).2.1
      exact ⟨le_trans a (le_max_left _ _), le_trans b (le_max_left _ _), le_trans c (le_max_left _ _)⟩
    norm_fderiv_remainder_le := fun x hx => by
      obtain ⟨a, b, c, -⟩ := bg x (hsub x hx).2.1
      exact ⟨le_trans a (le_max_right _ _), le_trans b (le_max_right _ _), le_trans c (le_max_right _ _)⟩
    inner_complexSecondDeriv_ge := fun x hx v => hpos x (hsub x hx).2.2 v
    continuousAt_comp := fun x hx => (cPs x (hsub x hx).1).continuousAt
    faceChart_compat_of_fst_ne_zero := by
      intro x hx hx1
      obtain ⟨hqS, hGp, hGq⟩ := key x (hsub x hx).1
      have hr := hright _ hqS
      have hp1 : (Ψ (realFourSpaceToComplexPair x)).1 ≠ 0 := by
        intro h; apply hx1; rw [← hr, tubeCoordChange_fst, h, zero_mul]
      obtain ⟨-, -, -, -, -, hM0, -, -, hGp'⟩ := hGp
      obtain ⟨⟨-, -, hdom, htub⟩, hRT, -⟩ := hGp' hp1
      obtain ⟨-, -, -, -, -, -, -, -, hGq'⟩ := hGq
      obtain ⟨⟨-, hhol, -, -⟩, -, hlevq⟩ := hGq' hx1
      refine ⟨hhol, by rw [htub, hr], hdom, hRT.symm, ?_, ?_⟩
      · rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hlevq; exact hlevq
      · have e1 : logNorm (realFourSpaceToComplexPair x).1 = logNorm (Ψ (realFourSpaceToComplexPair x)).1 + logNorm (tubeCoordChangeFactor k D (Ψ (realFourSpaceToComplexPair x))) := by
          conv_lhs => rw [← hr, tubeCoordChange_fst]
          exact logNorm_mul hp1 hM0
        show faceMultiplicity D * (-logNorm (Ψ (realFourSpaceToComplexPair x)).1 + rampedDepthCorrection s1 D (Ψ (realFourSpaceToComplexPair x)).2) = _
        rw [e1]; ring
    tubeCoordChange_mem_ball := by
      intro p hp1 hp2 hp0
      have hp : p ∈ ball ((0, w0) : ComplexTwoSpace) η := mem_ball_zero_pair_of_norm_lt hp1 hp2
      obtain ⟨⟨hpT, hpG⟩, hpB⟩ := hηs hp
      refine ⟨complexPairToRealFourSpace_mem_ball_of_mem_ball_half hpB, hleft p hpT, ?_⟩
      rw [tubeCoordChange_fst]; exact mul_ne_zero hp0 hpG.2.2.2.2.2.1 }
end
end MonopoleEquations.FaceOverlapCorrection
