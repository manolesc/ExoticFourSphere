import MonopoleEquations.BubblingCompactness.RadialGaugeCorrection
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeCorrection
variable {r s : ℕ}

def radialPrimitive (f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : RealFourSpace) : InfinitesimalGaugeAlgebra r s := ∫ t in (0:ℝ)..1, contract w (f (t • w))

theorem contDiff_radialPrimitive {f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radialPrimitive f) := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × RealFourSpace => contract p.2 (f (p.1 • p.2))) :=
    contDiff_contract contDiff_snd (hf.comp (contDiff_fst.smul contDiff_snd))
  exact contDiffOn_univ.1 (RadialHomotopyIntegral.contDiffOn_integral_unitInterval isOpen_univ isOpen_univ hF.contDiffOn
    (subset_univ _))

theorem radialPrimitive_zero (f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) : radialPrimitive f 0 = 0 := by
  simp [radialPrimitive, contract_zero_left]

theorem contract_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : ℝ) (w : RealFourSpace)
    (v : CotangentTensor W) : contract (c • w) v = c • contract w v := by
  simp [contract, Finset.smul_sum, smul_smul]

theorem radialPrimitive_smul_eq_integral (f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (c : ℝ) (w : RealFourSpace) :
    radialPrimitive f (c • w) = ∫ u in (0:ℝ)..c, contract w (f (u • w)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → InfinitesimalGaugeAlgebra r s, g = fun u => contract w (f (u • w)) := ⟨_, rfl⟩
  have h1 : radialPrimitive f (c • w) = ∫ t in (0:ℝ)..1, c • g (t * c) := by
    rw [hg]; simp only [radialPrimitive, contract_smul, smul_smul]
  rw [h1, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_right, zero_mul,
    one_mul, hg]

theorem fderiv_radialPrimitive_apply_self {f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hf : ContDiff ℝ ∞ f) (w : RealFourSpace) :
    fderiv ℝ (radialPrimitive f) w w = contract w (f w) := by
  have hg : Continuous fun u : ℝ => contract w (f (u • w)) :=
    (contDiff_contract contDiff_const (hf.comp (contDiff_id.smul contDiff_const))).continuous
  have h1 : HasDerivAt (fun c : ℝ => radialPrimitive f (c • w)) (contract w (f ((1:ℝ) • w))) 1 := by
    have := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 1)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c => radialPrimitive_smul_eq_integral f c w)
  have h2 : HasDerivAt (fun c : ℝ => radialPrimitive f (c • w)) (fderiv ℝ (radialPrimitive f) w w) 1 := by
    have hd : HasFDerivAt (radialPrimitive f) (fderiv ℝ (radialPrimitive f) ((1:ℝ) • w)) ((1:ℝ) • w) :=
      ((contDiff_radialPrimitive hf).differentiable (by simp) _).hasFDerivAt
    have := hd.comp_hasDerivAt (1:ℝ) ((hasDerivAt_id (1:ℝ)).smul_const w)
    rw [one_smul] at this
    exact this
  rw [one_smul] at h1
  exact h2.unique h1

theorem existsGaugeRemovingRadialComponent_of_gaugeCovariance [Fact CurvatureGaugeCovariant] [Fact RadialGaugeExistsUnique] : ExistsGaugeRemovingRadialComponent := by
  intro r s A a hA ha
  obtain ⟨hU, hrad, -, -⟩ := (Fact.out : RadialGaugeExistsUnique) r s A hA
  have hhs : ContDiff ℝ ∞ (fun w => segmentParallelTransport A w 0) := contDiffOn_univ.1 hU.contDiffOn
  have hun : ∀ y, segmentParallelTransport A y 0 ∈ unitary (GaugeAmbientAlgebra r s) := fun y => hU.mem_unitary y trivial
  set h : RealFourSpace → GaugeAmbientAlgebra r s := fun w => segmentParallelTransport A w 0 with hh_def
  set A' := gaugeTransform Frame.flat h A with hA'_def
  let a' : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) := fun y => WithLp.toLp 2 fun m => InfinitesimalGaugeAlgebra.adjointAction (h y) (a y m)
  have ha' : ContDiff ℝ ∞ a' := by
    rw [contDiff_piLp]
    intro m
    have hm : ContDiff ℝ ∞ fun y => a y m := (piLpProj (InfinitesimalGaugeAlgebra r s) m).contDiff.comp ha
    exact contDiff_adjointAction hhs hm
  let β : ContDiffBump (0 : RealFourSpace) := ⟨1, 2, by norm_num, by norm_num⟩
  let ζ : RealFourSpace → InfinitesimalGaugeAlgebra r s := fun y => β y • radialPrimitive a' y
  have hζ : ContDiff ℝ ∞ ζ := β.contDiff.smul (contDiff_radialPrimitive ha')
  have hss : ContDiff ℝ ∞ fun y => star (h y) := starCLM.contDiff.comp hhs
  have hu : ContDiff ℝ ∞ fun y => InfinitesimalGaugeAlgebra.adjointAction (star (h y)) (ζ y) := contDiff_adjointAction hss hζ
  refine ⟨fun y => InfinitesimalGaugeAlgebra.adjointAction (star (h y)) (ζ y), hu, ?_, ?_, ?_⟩
  · apply β.hasCompactSupport.mono
    intro y hy
    simp only [Function.mem_support] at hy ⊢
    intro h0; apply hy; simp [ζ, h0]
  · simp [ζ, radialPrimitive_zero]
  · intro w hw
    have hAd : (fun y => InfinitesimalGaugeAlgebra.adjointAction (h y) (InfinitesimalGaugeAlgebra.adjointAction (star (h y)) (ζ y))) = ζ :=
      funext fun y => adjointAction_adjointAction_star (hun y) _
    have e1 : ∀ m, InfinitesimalGaugeAlgebra.adjointAction (h w) (covariantDeriv Frame.flat (adjointConnection A) (fun y => InfinitesimalGaugeAlgebra.adjointAction (star (h y)) (ζ y)) w m) =
        covariantDeriv Frame.flat (adjointConnection A') ζ w m := by
      intro m
      change InfinitesimalGaugeAlgebra.adjointAction (h w) (covariantDerivAlong Frame.flat (adjointConnection A) m _ w) = covariantDerivAlong Frame.flat (adjointConnection A') m ζ w
      rw [← covariantDerivAlong_adjointAction_gaugeTransform hA hU hu m w, hAd]
    have key : InfinitesimalGaugeAlgebra.adjointAction (h w) (contract w (covariantDeriv Frame.flat (adjointConnection A) (fun y => InfinitesimalGaugeAlgebra.adjointAction (star (h y)) (ζ y)) w)) =
        InfinitesimalGaugeAlgebra.adjointAction (h w) (contract w (a w)) := by
      rw [map_contract, map_contract]
      simp_rw [e1]
      change contract w (covariantDeriv Frame.flat (adjointConnection A') ζ w) = contract w (a' w)
      rw [contract_covariantDeriv, hrad w, map_zero, ContinuousLinearMap.zero_apply, add_zero]
      have hev : ζ =ᶠ[𝓝 w] radialPrimitive a' := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        have : β y = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hy)
        simp [ζ, this]
      rw [hev.fderiv_eq, fderiv_radialPrimitive_apply_self ha']
    have := congrArg (InfinitesimalGaugeAlgebra.adjointAction (star (h w))) key
    rw [adjointAction_star_adjointAction (hun w), adjointAction_star_adjointAction (hun w)] at this
    rw [contract_sub, this, sub_self]

end RadialGaugeCorrection

theorem existsGaugeRemovingRadialComponent [Fact CurvatureGaugeCovariant] [Fact RadialGaugeExistsUnique] : ExistsGaugeRemovingRadialComponent := RadialGaugeCorrection.existsGaugeRemovingRadialComponent_of_gaugeCovariance

instance instFactExistsGaugeRemovingRadialComponent [Fact CurvatureGaugeCovariant] [Fact RadialGaugeExistsUnique] : Fact ExistsGaugeRemovingRadialComponent :=
  ⟨existsGaugeRemovingRadialComponent⟩

end MonopoleEquations
