import MonopoleEquations.ThinTubeGluing.DiagonalSubsequenceLimit
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace MollifierEllipticRegularity
open JetNormCompactness

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def principalPart (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (x : RealFourSpace) : (RealFourSpace →L[ℝ] W) →L[ℝ] W' :=
  ∑ i, (γ i).comp (ContinuousLinearMap.apply ℝ W (e.basisVector i x))

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem symbolFrameOperator_eq_firstOrderOp (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (g : RealFourSpace → W) :
    symbolFrameOperator e γ b g = firstOrderOp (principalPart e γ) b g := by
  funext x
  simp [symbolFrameOperator, firstOrderOp, principalPart, Frame.directionalDeriv]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem contDiffOn_principalPart {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (γ : Fin 4 → W →L[ℝ] W') :
    ContDiffOn ℝ ∞ (principalPart e γ) U :=
  ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp
    ((ContinuousLinearMap.apply ℝ W).contDiff.comp_contDiffOn (FirstOrderOperatorEstimate.contDiffOn_basisVector he.contDiffOn i))

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem firstOrderOp_eventuallyEq (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') {f g : RealFourSpace → W} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) : firstOrderOp a b f =ᶠ[𝓝 x] firstOrderOp a b g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [firstOrderOp, hy.fderiv_eq, hy.eq_of_nhds]

end MollifierEllipticRegularity
open MollifierEllipticRegularity JetNormCompactness

theorem regularityOfApproximateSolutionLimits : RegularityOfApproximateSolutionLimits := by
  intro W _ _ _ W' _ _ _ U e γ b f he hb hγ H
  simp only [symbolFrameOperator_eq_firstOrderOp] at H ⊢
  obtain ⟨E, hc, hU, hm, -, hK⟩ := exists_compact_exhaustion he.isOpen
  choose V C oV sV _ hev _ using fun j => H (E j) (hc j) (hU j)
  obtain ⟨φ, hφ, hs⟩ := extraction_forall_of_eventually hev
  choose F hF _ hFe using fun j => exists_contDiff_hasCompactSupport_eventuallyEq (hc j) (oV j) (sV j) (hs j).1
  have ev : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ n in atTop, ∀ x ∈ K, F n =ᶠ[𝓝 x] f (φ n) := by
    intro K cK sK
    obtain ⟨i, hi⟩ := hK K cK sK
    filter_upwards [eventually_ge_atTop i] with n hn x hx
    exact hFe n x (hm hn (hi hx))
  have S : EllipticApproxSequence U (principalPart e γ) b F := by
    refine ⟨he.isOpen, contDiffOn_principalPart he γ, hb, fun K K' k N => ?_, hF, fun K cK sK => ?_, fun K cK sK => ?_⟩
    · obtain ⟨C, h⟩ := interiorEllipticEstimate W W' K K' U k e γ b N he hb hγ
      refine ⟨_, le_max_right C 0, fun g hg => FirstOrderOperatorEstimate.le_max_zero_mul_of_le_mul ?_
        (add_nonneg (integralJetNormSq_nonneg _ _ _) (integralJetNormSq_nonneg _ _ _))⟩
      rw [← symbolFrameOperator_eq_firstOrderOp]
      exact h g hg.contDiffOn
    · obtain ⟨_, C, -, -, -, h, -⟩ := H K cK sK
      refine exists_forall_le_of_eventually_le (C := C) ?_
      filter_upwards [ev K cK sK, hφ.tendsto_atTop.eventually h] with n h1 h2
      rw [integralJetNormSq_congr cK h1]; exact h2.2
    · obtain ⟨_, _, -, -, -, -, h⟩ := H K cK sK
      refine (h.comp hφ.tendsto_atTop).congr' ?_
      filter_upwards [ev K cK sK] with n h1
      exact (integralJetNormSq_congr cK fun x hx => firstOrderOp_eventuallyEq _ _ (h1 x hx)).symm
  obtain ⟨ψ, hψ, hC⟩ := S.exists_subseq_jetNormDiffTendstoZero
  have S' := S.comp_strictMono hψ
  obtain ⟨g, hg, ht⟩ := S'.exists_contDiffOn_limit hC
  refine ⟨fun n => φ (ψ n), g, hφ.comp hψ, hg, fun x hx => S'.firstOrderOp_eq_zero_of_tendsto hg ht hx, fun K cK sK => ?_⟩
  refine (ht K cK sK).congr' ?_
  filter_upwards [hψ.tendsto_atTop.eventually (ev K cK sK)] with n h1
  exact integralJetNormSq_congr cK fun x hx => (h1 x hx).sub EventuallyEq.rfl

instance instFactWeakRegularity : Fact RegularityOfApproximateSolutionLimits := ⟨regularityOfApproximateSolutionLimits⟩

end MonopoleEquations
