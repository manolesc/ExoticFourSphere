import MonopoleEquations.ThinTubeGluing.BallPerturbedSolutionEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions PeriodicEquationJetBounds

theorem PeriodicEquationJetBounds.frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S' k K)
    (hS : S ⊆ S') (hk : k' ≤ k) (hK : K ≤ K') : FrameBoundedOn e S k' K' := fun x hx =>
  ⟨(h x (hS hx)).1.trans hK, fun j hj => ((h x (hS hx)).2 j (hj.trans hk)).trans hK⟩

theorem uniformJetsOfEnergyBound_holds [Fact SmallAntiSelfDualEnergyRegularity] [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorDeckEquivariance]
    [Fact FrameChangeActionProperties] : UniformJetsOfEnergyBound := by
  intro ι l F N₀ K hadm hK J d
  obtain ⟨ε₀, hε₀, hS⟩ := (Fact.out : SmallAntiSelfDualEnergyRegularity) 2 2 MatterSpace bifundamentalDoubletFirstRep firstRepCouplings MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  obtain ⟨Cf8, hCf8, hf8⟩ := exists_frameBoundedOn_tube 8 (sqMaxOneAddOne J)
  obtain ⟨Cn8, hCn8, hn8⟩ := exists_eventually_norm_iteratedFDeriv_le hadm 8 (sqMaxOneAddOne J)
  set K₃ := max (max Cf8 Cn8) (2 * |K|) + 1 with hK₃
  obtain ⟨ρ₀, hρ₀, hρ₀1, hρ₀ε⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 16 * ρ₀ ^ 2 * (|K| + 1) ≤ ε₀ := by
    have hq : 0 < ε₀ / (16 * (|K| + 1)) := by positivity
    refine ⟨min 1 (√(ε₀ / (16 * (|K| + 1)))), lt_min one_pos (Real.sqrt_pos.2 hq), min_le_left _ _, ?_⟩
    have h1 : (min 1 (√(ε₀ / (16 * (|K| + 1))))) ^ 2 ≤ ε₀ / (16 * (|K| + 1)) := by
      have h0 : 0 ≤ min 1 (√(ε₀ / (16 * (|K| + 1)))) := le_min zero_le_one (Real.sqrt_nonneg _)
      calc (min 1 (√(ε₀ / (16 * (|K| + 1))))) ^ 2 ≤ (√(ε₀ / (16 * (|K| + 1)))) ^ 2 :=
            pow_le_pow_left₀ h0 (min_le_right _ _) 2
        _ = _ := Real.sq_sqrt hq.le
    have h2 : 0 < 16 * (|K| + 1) := by positivity
    calc 16 * (min 1 (√(ε₀ / (16 * (|K| + 1))))) ^ 2 * (|K| + 1)
        = (min 1 (√(ε₀ / (16 * (|K| + 1))))) ^ 2 * (16 * (|K| + 1)) := by ring
      _ ≤ ε₀ / (16 * (|K| + 1)) * (16 * (|K| + 1)) := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ε₀ := div_mul_cancel₀ _ h2.ne'
  obtain ⟨r₀, hr₀, -, hk⟩ := hS K₃ ρ₀ hρ₀
  obtain ⟨Cfd, hCfd, hfd⟩ := exists_frameBoundedOn_tube (d + 3) (sqMaxOneAddOne J)
  obtain ⟨Cnd, hCnd, hnd⟩ := exists_eventually_norm_iteratedFDeriv_le hadm (d + 3) (sqMaxOneAddOne J)
  set K' := max (max Cfd Cnd) K₃ with hK'
  obtain ⟨t, ht⟩ := hk d K'
  refine ⟨t, ?_⟩
  have hρ : ∀ᶠ n in l, sqMaxOneAddOne J < F.radius n := hadm.tendsto_radius.eventually (eventually_gt_atTop _)
  have hcl : ∀ᶠ n in l, IsCloseToModel 0 ρ₀ 0 N₀ (F.lattice n) branchedCoverMetric.orthonormalFrame (F.nonlinearity n) := hadm.eventually_isCloseToModel 0 ρ₀ 0 hρ₀
  filter_upwards [hadm.eventually_isTubeBackground_and_solvesOn, hK, hn8, hnd, hρ, hcl] with n hbg hKn hn8n hndn hρn hcln
  obtain ⟨hB, hh, hX, hSol⟩ := hbg
  intro x hx
  have hsubJ : ball x ρ₀ ⊆ tube (sqMaxOneAddOne J) := fun y hy => threeHalvesRadius_lt_sqMaxOneAddOne_of_mem_ball hx (ball_subset_ball hρ₀1 hy)
  have hsub : ball x ρ₀ ⊆ tube (F.radius n) := fun y hy => lt_trans (hsubJ hy) hρn
  have hΦ : ∀ y ∈ ball x ρ₀, ‖(F.field n y).snd‖ ≤ |K| := fun y hy =>
    (hKn.1 y (hsub hy)).trans (le_abs_self K)
  have hK3 : |K| ≤ K₃ := by
    have := le_max_right (max Cf8 Cn8) (2 * |K|); have := abs_nonneg K; linarith
  have hP8 : (ballLocalConfiguration x ρ₀ (F.field n)).IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings (gaugeEquationComponent (F.nonlinearity n)) (matterEquationComponent (F.nonlinearity n)) 8 K₃ := by
    refine isPerturbedSolution_ballLocalConfiguration hB hSol hρ₀ hsub ?_ ?_ ?_
    · exact frameBoundedOn_mono hf8 hsubJ le_rfl (by
        have := le_max_left Cf8 Cn8; have := le_max_left (max Cf8 Cn8) (2 * |K|); linarith)
    · intro y hy v j hj
      refine (hn8n y (hsubJ hy) v j hj).trans ?_
      have := le_max_right Cf8 Cn8; have := le_max_left (max Cf8 Cn8) (2 * |K|); linarith
    · exact fun y hy => (hΦ y hy).trans hK3
  have hP' : K₃ ≤ K' := le_max_right _ _
  have hPd : (ballLocalConfiguration x ρ₀ (F.field n)).IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings (gaugeEquationComponent (F.nonlinearity n)) (matterEquationComponent (F.nonlinearity n)) (d + 3) K' := by
    refine isPerturbedSolution_ballLocalConfiguration hB hSol hρ₀ hsub ?_ ?_ ?_
    · exact frameBoundedOn_mono hfd hsubJ le_rfl (by
        have := le_max_left Cfd Cnd; have := le_max_left (max Cfd Cnd) K₃; linarith)
    · intro y hy v j hj
      refine (hndn y (hsubJ hy) v j hj).trans ?_
      have := le_max_right Cfd Cnd; have := le_max_left (max Cfd Cnd) K₃; linarith
    · exact fun y hy => (hΦ y hy).trans (hK3.trans hP')
  have hE : ∀ ρ < ρ₀, (∫ y in ball x ρ, ‖antiSelfDualFieldStrength (ballLocalConfiguration x ρ₀ (F.field n)).frame (ballLocalConfiguration x ρ₀ (F.field n)).potential y‖ ^ 2 *
      (ballLocalConfiguration x ρ₀ (F.field n)).frame.volumeDensity y) ≤ ε₀ := by
    intro ρ hρ
    have h1 := integral_ball_norm_antiSelfDualFieldStrength_sq_le hB hh hX hSol hρn hρ₀ hρ₀1 (hKn.2 _ hρn) hx hρ.le
    have hm0 : 0 ≤ (F.lattice n).mesh := le_max_of_le_left (abs_nonneg _)
    have hm : (F.lattice n).mesh ≤ ρ₀ := hcln.mesh_le
    have h3 : (ρ₀ + (F.lattice n).mesh) ^ 2 ≤ (2 * ρ₀) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : 4 * (ρ₀ + (F.lattice n).mesh) ^ 2 * K ≤ 4 * (2 * ρ₀) ^ 2 * |K| := by
      have h5 : 0 ≤ (ρ₀ + (F.lattice n).mesh) ^ 2 := sq_nonneg _
      have h6 := le_abs_self K
      have h7 := abs_nonneg K
      nlinarith
    have h8 : 4 * (2 * ρ₀) ^ 2 * |K| ≤ 16 * ρ₀ ^ 2 * (|K| + 1) := by nlinarith [sq_nonneg ρ₀]
    exact h1.trans (h4.trans (h8.trans hρ₀ε))
  have h2 : ∀ y ∈ (ballLocalConfiguration x ρ₀ (F.field n)).domain, 2 * ‖(ballLocalConfiguration x ρ₀ (F.field n)).spinor y‖ ≤ K₃ := by
    intro y hy
    have h1 := hΦ y hy
    have := le_max_right (max Cf8 Cn8) (2 * |K|)
    show 2 * ‖(F.field n y).snd‖ ≤ K₃
    linarith
  have hJ := ht (ballLocalConfiguration x ρ₀ (F.field n)) (gaugeEquationComponent (F.nonlinearity n)) (matterEquationComponent (F.nonlinearity n)) x rfl hP8 hPd (le_max_right _ _) h2 hE x
    (mem_ball_self hr₀)
  exact ⟨hJ.fieldStrength_jetLe, hJ.spinor_jetLe⟩

instance instFactCoveringJetBound
    [Fact SmallAntiSelfDualEnergyRegularity] [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorDeckEquivariance] [Fact FrameChangeActionProperties] :
    Fact UniformJetsOfEnergyBound := ⟨uniformJetsOfEnergyBound_holds⟩

end MonopoleEquations
