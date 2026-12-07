import MonopoleEquations.BubblingCompactness.GaugeTransformLocalBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformLimit
open SmoothLocalConvergenceGaugeFields
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {P : QuaternionicRepresentation r s V} {l : Ultrafilter ι}

theorem eventually_gaugeTransform_eq_mul_star_gaugeTransform [Fact TendstoSmoothLocallyProperties] [Fact CurvatureGaugeCovariant] {D : ι → LocalConfiguration r s V} {g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    {U : Set RealFourSpace} {e' : Frame} {A₁ A₂ : GaugePotential r s} {Φ₁ Φ₂ : RealFourSpace → V}
    (G : ConvergesAfterGauge P (l : Filter ι) D g ⟨U, e', A₁, Φ₁⟩) (G' : ConvergesAfterGauge P (l : Filter ι) D g' ⟨U, e', A₂, Φ₂⟩)
    {y : RealFourSpace} (hy : y ∈ U) : ∀ᶠ n in (l : Filter ι), g n y * star (g' n y) ∈ unitary (GaugeAmbientAlgebra r s) ∧
      g' n y ∈ unitary (GaugeAmbientAlgebra r s) ∧
      ((D n).applyGaugeTransform P (g n)).potential y =
        gaugeTransform (D n).frame (fun x => g n x * star (g' n x)) ((D n).applyGaugeTransform P (g' n)).potential y := by
  obtain ⟨ρ, hρ, _, _, hev⟩ := exists_ball_restrict_isSmooth_and_unitary G G' hy
  exact hev.mono fun n h => ⟨(isSmoothUnitaryOn_mul_star h.2.1 h.2.2.1).mem_unitary y (mem_ball_self hρ),
    h.2.2.1.mem_unitary y (mem_ball_self hρ), (gaugeTransform_mul_star_gaugeTransform_eqOn h.1 h.2.1 h.2.2.1 (mem_ball_self hρ)).symm⟩

end GaugeTransformLimit

open GaugeTransformLimit SmoothLocalConvergenceGaugeFields in
theorem gaugeLimitsDifferByTransform_holds [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact GaugeTransformBoundIff] [Fact CurvatureGaugeCovariant]
    [Fact SmoothLocalCompactness] [Fact FactorwiseNormalizeIsSmoothRetraction] : GaugeLimitsDifferByTransform := by
  unfold GaugeLimitsDifferByTransform ForallRepresentation
  intro r s V _ _ _ P τ hP ι l D g g' U e' A₁ A₂ Φ₁ Φ₂ G G'
  have hU : IsOpen U := G.frame_isSmoothOn.isOpen
  obtain ⟨t, ht⟩ := (Fact.out : SmoothLocalCompactness) ι RealFourSpace (GaugeAmbientAlgebra r s) l U _ hU (locallyUniformContDiffBounded_mul_star G G')
  have hcl : IsClosed (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) := ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1.isClosed
  refine ⟨t, ⟨ht.contDiffOn, fun y hy => ?_⟩, ht, fun y hy => ?_, fun y hy => ?_⟩
  · exact hcl.mem_of_tendsto (tendsto_of_tendstoSmoothLocally ht y hy) ((eventually_gaugeTransform_eq_mul_star_gaugeTransform G G' hy).mono fun n h => h.1)
  · have hL : Tendsto (fun n => ((D n).applyGaugeTransform P (g n)).potential y) (l : Filter ι) (𝓝 (A₁ y)) :=
      tendsto_of_tendstoSmoothLocally G.tendsto_potential y hy
    have hR : Tendsto (fun n => gaugeTransform (D n).frame (fun x => g n x * star (g' n x))
        ((D n).applyGaugeTransform P (g' n)).potential y) (l : Filter ι) (𝓝 (gaugeTransform e' t A₂ y)) := by
      refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
      exact tendsto_adjointAction_sub_ofGaugeAlgebra (tendsto_of_tendstoSmoothLocally ht y hy)
        (((piLpProj (InfinitesimalGaugeAlgebra r s) i).continuous.tendsto _).comp (tendsto_of_tendstoSmoothLocally G'.tendsto_potential y hy))
        (tendsto_of_tendstoSmoothLocally (tendstoSmoothLocally_fderiv ht) y hy)
        (((ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)).continuous.tendsto _).comp
          (tendsto_of_tendstoSmoothLocally G.tendsto_frame y hy))
    exact tendsto_nhds_unique hL (hR.congr' ((eventually_gaugeTransform_eq_mul_star_gaugeTransform G G' hy).mono fun n h => h.2.2.symm))
  · have hL : Tendsto (fun n => P.groupAction (g n y) ((D n).spinor y)) (l : Filter ι) (𝓝 (Φ₁ y)) :=
      tendsto_of_tendstoSmoothLocally G.tendsto_spinor y hy
    have hR : Tendsto (fun n => P.groupAction (g n y * star (g' n y)) (P.groupAction (g' n y) ((D n).spinor y)))
        (l : Filter ι) (𝓝 (P.groupAction (t y) (Φ₂ y))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((hP.contDiff_groupAction.continuous.tendsto _).comp (tendsto_of_tendstoSmoothLocally ht y hy)).prodMk_nhds
          (tendsto_of_tendstoSmoothLocally G'.tendsto_spinor y hy))
    refine tendsto_nhds_unique hL (hR.congr' ((eventually_gaugeTransform_eq_mul_star_gaugeTransform G G' hy).mono fun n h => ?_))
    rw [← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, mul_star_mul_cancel_of_mem_unitary h.2.1]

instance instFactTransitionLimitExists
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact GaugeTransformBoundIff] [Fact CurvatureGaugeCovariant] [Fact SmoothLocalCompactness]
    [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact GaugeLimitsDifferByTransform := ⟨gaugeLimitsDifferByTransform_holds⟩

end MonopoleEquations
