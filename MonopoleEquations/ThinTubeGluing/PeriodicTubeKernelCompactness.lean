import MonopoleEquations.ThinTubeGluing.CounterexampleSubsequenceBoxBounds
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

variable {h : GaugeAmbientAlgebra 2 2} {R₀ η : ℝ} {J θ θ' ρ : ℕ → ℝ}
  {L : ℕ → DeckLattice} {N : ℕ → RealFourSpace → MatterSpace → EquationSpace} {c w : ℕ → RealFourSpace → FieldSpace}
  {a : ℕ → RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget} {b : ℕ → RealFourSpace → FieldSpace →L[ℝ] DeformationTarget}

theorem ApproxKernelCounterexampleSeq.false_of_isEquivariantFiniteDefectSolution (hC : CoverCoordinateDeckProperties) (hP : NormalizedIntegralProperties) (hO : DeformationOperatorCalculus) (hE : DeformationOperatorDeckEquivariance) (hF : PerturbedInteriorEstimate) (hJC : LocalJetEstimates)
    (hW : RegularityOfApproximateSolutionLimits) (hA : FrameChangeActionProperties) (hUp : PlaneLiftCompatibility) {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} {z : ℂ → FieldSpace} (hR₁ : 2 ≤ R₁)
    (hpe : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (h3 : ∀ v, fieldSymmetryAction (rotationLift thirdTurnAngle h ^ 3) v = v)
    (hUS : IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) h z) (hUR : HasTrivialEquivariantKernel 1 3 (polynomialToBranchedFrame e) h z) (hη : 0 < η)
    (H : ApproxKernelCounterexampleSeq (rhsFromZetaFrame (fibreCutoffPolynomial e)) (pullback z) h R₀ η J θ θ' ρ L N c w a b) : False := by
  have hsc : Continuous threeHalvesRadius := hC.2.2.2.1
  have hptc : ∀ u δ μ, planeComplexCoord (ofCoords u δ μ) = u ∧ ofCoords u δ μ 1 = δ ∧ ofCoords u δ μ 3 = μ := hC.2.2.2.2.2.2.1
  have hop := hO.2 branchedCoverMetric.orthonormalFrame univ (rhsFromZetaFrame (fibreCutoffPolynomial e)) (pullback z) hC.1 H.contDiff_limitRhs.contDiffOn H.contDiff_limitConfig.contDiffOn
    (fun x _ => H.limitRhs_equivariant x)
  obtain ⟨binf, hbs, hbT'⟩ := hop.1
  have hbT : ∀ v x, DifferentiableAt ℝ v x →
      deformationOperator branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame (fibreCutoffPolynomial e)) (pullback z) v x = symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol binf v x :=
    fun v x hx => hbT' v x (mem_univ _) hx
  obtain ⟨φ, g, hφ, hg, hg0, hconv⟩ := hW FieldSpace DeformationTarget univ branchedCoverMetric.orthonormalFrame deformationSymbol binf w hC.1 hbs hO.1 (fun K hK _ => by
    obtain ⟨C, hCb⟩ := H.exists_eventually_integralJetNormSq_field_le hC hP hO hE hK
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hsc.continuousOn
    have hKR : K ⊆ tube (R + 1) := fun x hx =>
      lt_of_le_of_lt ((Real.le_norm_self _).trans (hR x hx)) (by linarith)
    refine ⟨tube (R + 1), C, (hC.2.2.2.2.2.2.2.2.2.2.1 _).1, hKR, subset_univ _, ?_, ?_⟩
    · filter_upwards [hCb, H.tendsto_tubeRadius_atTop.eventually_gt_atTop (R + 1)] with n h1 h2
      exact ⟨(H.contDiffOn_approxKernel n).mono fun x hx => lt_trans hx h2, h1⟩
    · refine (H.tendsto_integralJetNormSq_deformationOperator_zero hC hP hO hE hF hJC binf hbs hbT hK).congr' ?_
      filter_upwards [H.tendsto_tubeRadius_atTop.eventually_gt_atTop (R + 1)] with n h2
      exact integralJetNormSq_zero_congr_norm hK.measurableSet _ _ fun x hx => by
        rw [hbT (w n) x (H.differentiableAt_field hC n (lt_trans (hKR hx) h2))])
  have hgs : ContDiff ℝ ∞ g := contDiffOn_univ.1 hg
  have hgc : Continuous g := hgs.continuous
  have hconv' : ∀ K, IsCompact K → Tendsto (fun n => integralJetNormSq K 0 (w (φ n) - g)) atTop (𝓝 0) :=
    fun K hK => hconv K hK (subset_univ K)
  have H' := H.comp_strictMono hφ
  obtain ⟨hlift, hEq3⟩ := limit_invariant_and_isThreefoldEquivariant hC hA H.twist_mem_unitary h3 _ _ H'.tendsto_tubeRadius_atTop (H'.tendsto_mesh_zero hC) _
    (fun n => H'.continuousOn_field n) (fun n => H'.approxKernel_deckEquivariant n) g hgc hconv'
  set v₀ : ℂ → FieldSpace := fun u => g (ofCoords u 0 0) with hv₀
  have hp0 : ContDiff ℝ ∞ fun u : ℂ => ofCoords u 0 0 := by
    exact (hC.2.2.2.2.2.2.2.2.2.1).comp (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), (0 : ℝ)))))
  have hv₀s : ContDiff ℝ ∞ v₀ := hgs.comp hp0
  have hgu : g = pullback v₀ := funext fun x => hlift x
  have hT0 : ∀ x, deformationOperator branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame (fibreCutoffPolynomial e)) (pullback z) g x = 0 := fun x => by
    rw [hbT g x ((hgs.differentiable (by simp)) x)]; exact hg0 x (mem_univ _)
  have hsplit := fun x => ((hop.2.2.2.1 g hg).2.2.2 x (mem_univ _)).1
  have hbd : ∀ u, R₁ ≤ ‖threeHalvesPow u‖ → ‖(z u).snd‖ ≤ 2 := fun u hu => hUS.norm_snd_le_two u (by
    rw [norm_threeHalvesPow hC] at hu
    have h1 := Real.rpow_le_rpow (by linarith) hu (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (norm_nonneg _), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one] at h1)
  have hdict := ((hUp z hUS.contDiff).2.2.2.2.2.2.2 R₁ R₂ e hR₁ hpe hbd).2 v₀ hv₀s
  have htU : firstRepCouplings = doubletCouplings 1 3 := rfl
  have hsol : ∀ u, perturbedLinearization (doubletCouplings 1 3) branchedCoverMetric (polynomialToBranchedFrame e) z v₀ u = 0 ∧ gaugeFixingCondition (doubletCouplings 1 3) branchedCoverMetric z v₀ u = 0 := by
    intro u
    have hx := hdict (ofCoords u 0 0)
    rw [(hptc u 0 0).1, htU] at hx
    have hs := hsplit (ofCoords u 0 0)
    rw [hT0, hgu, hx.1, hx.2, norm_zero] at hs
    have hA : (0 : ℝ) ≤ ‖gaugeFixingCondition (doubletCouplings 1 3) branchedCoverMetric z v₀ u‖ ^ 2 := by positivity
    have hB : (0 : ℝ) ≤ ‖perturbedLinearization (doubletCouplings 1 3) branchedCoverMetric (polynomialToBranchedFrame e) z v₀ u‖ ^ 2 := by positivity
    have h1 : ‖gaugeFixingCondition (doubletCouplings 1 3) branchedCoverMetric z v₀ u‖ ^ 2 = 0 := by linarith
    have h2 : ‖perturbedLinearization (doubletCouplings 1 3) branchedCoverMetric (polynomialToBranchedFrame e) z v₀ u‖ ^ 2 = 0 := by linarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero] at h1 h2
    exact ⟨h2, h1⟩
  have hR3 : rotationLift (2 * Real.pi / 3) h ∈ unitary (SpinGaugeMonoid 2 2) := hA.2.2.2.2.1 _ h H.twist_mem_unitary
  have hiso : ∀ u, ‖v₀ (cubeRootOfUnity * u)‖ = ‖v₀ u‖ := fun u => by
    rw [hEq3 u, (hA.1 _ _ hR3 hR3).2.2.2.1]
  have hDg : ∀ (L' : DeckLattice) (ρ' : ℝ), IsDeckInvariant L' ρ' (fun x => ‖g x‖ ^ 2) := fun L' ρ' x _ => by
    simp only [hgu, pullback, DeckLattice.screwMotion, DeckLattice.translation, deckTransform_eq_ofCoords, (hptc _ _ _).1, zpow_one, zpow_zero, one_mul, hiso]
    exact ⟨trivial, trivial⟩
  have hvc : Continuous fun u : ℂ => branchedCoverMetric.volumeDensity u := by
    have : (fun u : ℂ => branchedCoverMetric.volumeDensity u) = fun u => branchedCoverMetric.volumeDensity (planeComplexCoord (ofCoords u 0 0)) :=
      funext fun u => by rw [(hptc u 0 0).1]
    rw [this]; exact hC.2.2.1.comp hp0.continuous
  have hvpos : ∀ u : ℂ, 0 < branchedCoverMetric.volumeDensity u := fun u => by
    have := (hC.2.1 (ofCoords u 0 0)).2; rwa [(hptc u 0 0).1] at this
  have cbox : ∀ R, IsCompact (box 1 R) := fun R => (hC.2.2.2.2.2.2.2.2.2.2.2.1 1 R).1
  have hIg : ∀ R, (∫ x in box 1 R, ‖g x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ 200 := by
    intro R
    obtain ⟨M, hM, hev⟩ := H'.exists_setIntegral_normSq_box_bounds hC hP hO hE g hgc R
    have ht : Tendsto (fun n => 200 + 2 * M * integralJetNormSq (box 1 R) 0 (w (φ n) - g)) atTop (𝓝 200) := by
      simpa using ((hconv' _ (cbox R)).const_mul (2 * M)).const_add 200
    exact ge_of_tendsto ht (hev.mono fun n hn => hn.1)
  have hint : Integrable fun u => ‖v₀ u‖ ^ 2 * branchedCoverMetric.volumeDensity u := by
    refine integrable_of_setIntegral_le hC _ ((hv₀s.continuous.norm.pow 2).mul hvc)
      (fun u => mul_nonneg (by positivity) (hvpos u).le) 200 fun R hR => ?_
    obtain ⟨n, hJn, hmn⟩ := ((H'.tendsto_integrationRadius_atTop.eventually_ge_atTop R).and
      ((H'.tendsto_mesh_zero hC).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))).exists
    have hρ : R < ρ (φ n) := lt_of_le_of_lt hJn (H'.radius_lt_tubeRadius n)
    have cg : ContinuousOn (fun x => ‖g x‖ ^ 2) (tube (ρ (φ n))) := (hgc.norm.pow 2).continuousOn
    have hPB := hP (L (φ n)) (ρ (φ n)) _ cg (fun x _ => by positivity) 0 R hρ
    have h6 := hPB.2.2.2.2.2.1 (fun u => ‖v₀ u‖ ^ 2) (fun x _ => by simp only [hgu, pullback])
    have h7 := (hPB.2.2.2.2.2.2.1 (hDg _ _) hmn.le 1 le_rfl (by norm_num)).1
    rw [annularBox_zero_eq_box hC] at h7
    rw [← h6]; exact h7.trans (hIg R)
  have hv0 : v₀ = 0 := hUR v₀ hv₀s hEq3 hint hsol
  have hg0' : g = 0 := by rw [hgu, hv0]; rfl
  obtain ⟨M, hM, hev⟩ := H'.exists_setIntegral_normSq_box_bounds hC hP hO hE g hgc R₀
  have ht : Tendsto (fun n => 2 * (∫ x in box 1 R₀, ‖g x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) +
      2 * M * integralJetNormSq (box 1 R₀) 0 (w (φ n) - g)) atTop
      (𝓝 (2 * ∫ x in box 1 R₀, ‖g x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x))) := by
    simpa using ((hconv' _ (cbox R₀)).const_mul (2 * M)).const_add _
  have hle := ge_of_tendsto ht (hev.mono fun n hn => ((H'.lt_normalizedIntegral_innerRadius n).le.trans hn.2))
  rw [hg0'] at hle
  simp at hle
  linarith

end PeriodicTubeKernelCompactness
end MonopoleEquations
