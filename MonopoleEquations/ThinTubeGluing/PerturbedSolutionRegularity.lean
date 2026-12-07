import MonopoleEquations.ThinTubeGluing.TubeKernelScalarMultiplication
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions PeriodicTubeKernelCompactness

theorem perturbedSolutionRegularity_of_interiorEstimates [Fact RegularityOfApproximateSolutionLimits] [Fact PerturbedInteriorEstimate] [Fact DeformationOperatorContinuousInBackground] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact PlaneLiftCompatibility]
    [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] : ApproxKernelMassSmallNearAxis := by
  intro R₁ R₂ e h z hR₁ hpe h3 hUS hUR R'' η hη
  by_contra hcon
  push Not at hcon
  have hC : CoverCoordinateDeckProperties := Fact.out
  have hP : NormalizedIntegralProperties := Fact.out
  have hO : DeformationOperatorCalculus := Fact.out
  have hQ : RightHandSideProperties := Fact.out
  have hUp : PlaneLiftCompatibility := Fact.out
  have hTD : DeformationOperatorContinuousInBackground := Fact.out
  set R₀ := max R'' 1 with hR₀
  set N₀ := rhsFromZetaFrame (fibreCutoffPolynomial e) with hN₀def
  have hZP : AnnularEquivariantPerturbation R₁ R₂ (fibreCutoffPolynomial e) := (hQ.2.2.1 R₁ R₂ e hR₁ hpe).1
  have hq := hQ.1 R₁ R₂ (fibreCutoffPolynomial e) (by linarith) hZP
  have hN₀s : ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2 := hq.1
  have hZ : ContDiff ℝ ∞ (pullback z) := (hUp z hUS.contDiff).1
  have hZe : ∀ L ρ, IsDeckEquivariantField L ρ h (pullback z) := ((hUp z hUS.contDiff).2.2.1 h).1 hUS.isThreefoldEquivariant
  set Jn : ℕ → ℝ := fun n => max R₀ n with hJn
  set θ' : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hθ'
  choose θT hθT hTf using fun n : ℕ => hTD 0 (Jn n) (θ' n) N₀ (pullback z) (by positivity) hN₀s hZ
  set θ : ℕ → ℝ := fun n => min (θ' n) (θT n) with hθ
  have hθp : ∀ n, 0 < θ n := fun n => lt_min (by positivity) (hθT n)
  have hJR : ∀ n, R'' ≤ Jn n := fun n => (le_max_left _ _).trans (le_max_left _ _)
  have hR₀J : ∀ n, R₀ ≤ Jn n := fun n => le_max_left _ _
  choose L ρ N c v S hyp using fun n => hcon (Jn n) (hJR n) (θ n) (hθp n)
  have hTn : ∀ n, ∃ (a : RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget) (b : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget),
      ContDiffOn ℝ ∞ a (tube (ρ n)) ∧ ContDiffOn ℝ ∞ b (tube (ρ n)) ∧
      (∀ x ∈ box 4 (Jn n), jetNormSq 0 a x ≤ θ' n ∧ jetNormSq 0 b x ≤ θ' n) ∧
      ∀ v, ∀ x ∈ tube (ρ n), DifferentiableAt ℝ v x →
        deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) v x = deformationOperator branchedCoverMetric.orthonormalFrame N₀ (pullback z) v x - firstOrderOp a b v x := by
    intro n
    obtain ⟨hJρ, hbg, hcl, hcs, -, hjl, -⟩ := hyp n
    refine hTf n (L n) (ρ n) branchedCoverMetric.orthonormalFrame (N n) (c n) hJρ hbg ?_ hcs ?_
    · exact { mesh_le := hcl.mesh_le.trans (min_le_right _ _)
              norm_iteratedFDeriv_frame_sub_le := fun x hx j hj => (hcl.norm_iteratedFDeriv_frame_sub_le x hx j (by omega)).trans (min_le_right _ _)
              norm_iteratedFDeriv_rhs_sub_le := fun x hx u j hj => (hcl.norm_iteratedFDeriv_rhs_sub_le x hx u j (by omega)).trans (min_le_right _ _) }
    · exact fun x hx j hj => (hjl x hx j (by omega)).trans (min_le_right _ _)
  choose a b hab using hTn
  have hcv : ∀ n, ContinuousOn (fun x => ‖v n x‖ ^ 2) (tube (ρ n)) :=
    fun n => (hyp n).2.2.2.2.2.2.1.continuousOn.norm.pow 2
  have hS : ∀ n, 0 < S n := by
    intro n
    obtain ⟨hJρ, -, -, -, -, -, -, -, hI, -, hbig⟩ := hyp n
    have hR''ρ : R'' < ρ n := lt_of_le_of_lt (hJR n) hJρ
    have h0 := (hP (L n) (ρ n) _ (hcv n) (fun x _ => by positivity) 0 R'' hR''ρ).1
    have h1 := normalizedIntegral_le_of_le hP (hcv n) (fun x _ => by positivity) (hJR n) hJρ (L := L n)
    have hS0 : 0 ≤ S n := by linarith
    have := mul_nonneg hη.le hS0
    linarith
  set s : ℕ → ℝ := fun n => (Real.sqrt (S n))⁻¹ with hs
  have hs2 : ∀ n, s n ^ 2 * S n = 1 := fun n => by
    simp only [hs, inv_pow, Real.sq_sqrt (hS n).le]; exact inv_mul_cancel₀ (hS n).ne'
  have hs2p : ∀ n, 0 ≤ s n ^ 2 := fun n => by positivity
  set w : ℕ → RealFourSpace → FieldSpace := fun n y => s n • v n y with hw
  have hws : ∀ n, ContDiffOn ℝ ∞ (w n) (tube (ρ n)) := fun n => (hyp n).2.2.2.2.2.2.1.const_smul (s n)
  have hwn : ∀ n, (fun x => ‖w n x‖ ^ 2) = fun x => s n ^ 2 * ‖v n x‖ ^ 2 :=
    fun n => funext fun x => norm_smul_sq _ _
  have hopen : ∀ n, IsOpen (tube (ρ n)) := fun n => (hC.2.2.2.2.2.2.2.2.2.2.1 _).1
  have hdiff : ∀ n (f : RealFourSpace → FieldSpace), ContDiffOn ℝ ∞ f (tube (ρ n)) → ∀ x ∈ tube (ρ n), DifferentiableAt ℝ f x :=
    fun n f hf x hx => (hf.differentiableOn (by simp)).differentiableAt ((hopen n).mem_nhds hx)
  have hTw : ∀ n, ∀ x ∈ tube (ρ n), deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (w n) x = s n • deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (v n) x := by
    intro n x hx
    obtain ⟨-, hbg, -, hcs, -, -, hvs, -⟩ := hyp n
    obtain ⟨b', -, hb'⟩ := (hO.2 branchedCoverMetric.orthonormalFrame (tube (ρ n)) (N n) (c n) (orthonormalFrame_isSmoothOn_tube hC _) hbg.contDiffOn_rhs hcs hbg.map_groupAction).1
    rw [hb' (w n) x hx (hdiff n _ (hws n) x hx), hb' (v n) x hx (hdiff n _ hvs x hx)]
    exact symbolFrameOperator_smul _ _ _ _ _ (hdiff n _ hvs x hx) _
  have hcT : ∀ n (f : RealFourSpace → FieldSpace), ContDiffOn ℝ ∞ f (tube (ρ n)) →
      ContinuousOn (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) f x‖ ^ 2) (tube (ρ n)) := by
    intro n f hf
    obtain ⟨-, hbg, -, hcs, -⟩ := hyp n
    exact (((hO.2 branchedCoverMetric.orthonormalFrame (tube (ρ n)) (N n) (c n) (orthonormalFrame_isSmoothOn_tube hC _) hbg.contDiffOn_rhs hcs hbg.map_groupAction).2.2.2.1 f hf).1
      ).continuousOn.norm.pow 2
  have bq : ∀ n, IsTubeBackground (L n) (ρ n) branchedCoverMetric.orthonormalFrame N₀ := fun n => by
    have := hq.2.2.2.1 (L n) (ρ n) branchedCoverMetric.orthonormalFrame 0 (isTubeBackground_zero (hyp n).2.1)
    rwa [zero_add] at this
  have H : ApproxKernelCounterexampleSeq N₀ (pullback z) h R₀ η Jn θ θ' ρ L N c w a b :=
    { twist_mem_unitary := hUS.unitary_mem
      contDiff_limitRhs := hN₀s
      limitRhs_equivariant := fun x g hg u => by
        obtain ⟨n, hn⟩ := exists_nat_gt (threeHalvesRadius x)
        have : threeHalvesRadius x < ρ n := lt_trans (lt_of_lt_of_le hn (le_max_right _ _)) (hyp n).1
        exact (bq n).map_groupAction x this g hg u
      contDiff_limitConfig := hZ
      limitConfig_deckEquivariant := fun n => hZe _ _
      isTubeBackground_limitRhs := bq
      natCast_le_radius := fun n => le_max_right _ _
      innerRadius_le_radius := hR₀J
      one_le_innerRadius := le_max_right _ _
      radius_lt_tubeRadius := fun n => (hyp n).1
      tendsto_errorBound_zero := squeeze_zero (fun n => (hθp n).le) (fun n => min_le_left _ _)
        tendsto_one_div_add_atTop_nhds_zero_nat
      tendsto_perturbationBound_zero := tendsto_one_div_add_atTop_nhds_zero_nat
      perturbationBound_nonneg := fun n => by positivity
      isTubeBackground := fun n => (hyp n).2.1
      mesh_le_errorBound := fun n => (hyp n).2.2.1.mesh_le
      contDiffOn_config := fun n => (hyp n).2.2.2.1
      config_deckEquivariant := fun n => (hyp n).2.2.2.2.1
      contDiffOn_approxKernel := hws
      approxKernel_deckEquivariant := fun n => isDeckEquivariantField_smul (hyp n).2.2.2.2.2.2.2.1 (s n)
      normalizedIntegral_sq_le_one := fun n => by
        obtain ⟨hJρ, -, -, -, -, -, -, -, hI, -⟩ := hyp n
        rw [hwn n, normalizedIntegral_const_mul hP (hcv n) (fun x _ => by positivity) _ hJρ]
        calc s n ^ 2 * (L n).normalizedIntegral 0 (Jn n) (fun x => ‖v n x‖ ^ 2) ≤ s n ^ 2 * S n :=
              mul_le_mul_of_nonneg_left hI (hs2p n)
          _ = 1 := hs2 n
      normalizedIntegral_operator_sq_le_errorBound := fun n => by
        obtain ⟨hJρ, -, -, -, -, -, hvs, -, -, hTI, -⟩ := hyp n
        have hcv' : ContinuousOn (fun x => s n ^ 2 * ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (v n) x‖ ^ 2) (tube (ρ n)) :=
          continuousOn_const.mul (hcT n _ hvs)
        rw [normalizedIntegral_congr hP (hcT n _ (hws n)) (fun x _ => by positivity) hcv' (fun x _ => by positivity)
          (fun x hx => by rw [hTw n x hx, norm_smul_sq]) hJρ,
          normalizedIntegral_const_mul hP (hcT n _ hvs) (fun x _ => by positivity) _ hJρ]
        calc s n ^ 2 * (L n).normalizedIntegral 0 (Jn n) (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame (N n) (c n) (v n) x‖ ^ 2) ≤
            s n ^ 2 * (θ n * S n) := mul_le_mul_of_nonneg_left hTI (hs2p n)
          _ = θ n := by rw [mul_left_comm, hs2 n, mul_one]
      lt_normalizedIntegral_innerRadius := fun n => by
        obtain ⟨hJρ, -, -, -, -, -, -, -, -, -, hbig⟩ := hyp n
        have hcw : ContinuousOn (fun x => ‖w n x‖ ^ 2) (tube (ρ n)) := (hws n).continuousOn.norm.pow 2
        refine lt_of_lt_of_le ?_ (normalizedIntegral_le_of_le hP hcw (fun x _ => by positivity) (le_max_left R'' 1)
          (lt_of_le_of_lt (hR₀J n) hJρ))
        rw [hwn n, normalizedIntegral_const_mul hP (hcv n) (fun x _ => by positivity) _ (lt_of_le_of_lt (hJR n) hJρ)]
        have := mul_lt_mul_of_pos_left hbig (by have := hS n; positivity : 0 < s n ^ 2)
        calc η = s n ^ 2 * (η * S n) := by rw [mul_left_comm, hs2 n, mul_one]
          _ < _ := this
      contDiffOn_firstOrderCoeff := fun n => (hab n).1
      contDiffOn_zeroOrderCoeff := fun n => (hab n).2.1
      coeff_jet_le_perturbationBound := fun n => (hab n).2.2.1
      operator_eq_limit_sub_perturbation := fun n x hx hd => (hab n).2.2.2 (w n) x hx hd }
  exact H.false_of_isEquivariantFiniteDefectSolution hC hP hO Fact.out Fact.out localJetEstimates_holds Fact.out Fact.out hUp hR₁ hpe h3 hUS hUR hη

instance instFactApproxKernelMassSmallNearAxis
    [Fact RegularityOfApproximateSolutionLimits] [Fact PerturbedInteriorEstimate] [Fact DeformationOperatorContinuousInBackground] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact PlaneLiftCompatibility]
    [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] : Fact ApproxKernelMassSmallNearAxis := ⟨perturbedSolutionRegularity_of_interiorEstimates⟩

end MonopoleEquations
