import MonopoleEquations.BubblingCompactness.JetNormConvergenceAfterGauge
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeInvariantConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {ι : Type} {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V}
  {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {D' : LocalConfiguration r s V} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]

theorem convergesAfterGauge_restrict (hG : ConvergesAfterGauge P (l : Filter ι) D g D') {U : Set RealFourSpace} (hU : U ⊆ D'.domain) (ho : IsOpen U) :
    ConvergesAfterGauge P (l : Filter ι) D g (D'.restrict U) :=
  ⟨isSmoothOn_mono hG.frame_isSmoothOn hU ho, fun x hx => hG.eventuallySmoothLocally x (hU hx), fun x hx => hG.eventuallyUnitaryLocally x (hU hx),
    tendstoSmoothLocally_of_subset hG.tendsto_frame hU ho, tendstoSmoothLocally_of_subset hG.tendsto_potential hU ho, tendstoSmoothLocally_of_subset hG.tendsto_spinor hU ho⟩

theorem tendstoSmoothLocally_gaugeTransform {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame} {B : ι → GaugePotential r s} {B' : GaugePotential r s}
    {h : RealFourSpace → GaugeAmbientAlgebra r s} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    (he : TendstoSmoothLocally (l : Filter ι) U e e') (hB : TendstoSmoothLocally (l : Filter ι) U B B') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => gaugeTransform (e n) h (B n)) (gaugeTransform e' h B') := by
  have hAd := tendstoSmoothLocally_const (l := l) hU (contDiffOn_adjointAction hh)
  have hdh : ContDiffOn ℝ ∞ (fun x => fderiv ℝ h x) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hh).2
  have hdh' := tendstoSmoothLocally_const (l := l) hU hdh
  have hst := tendstoSmoothLocally_const (l := l) hU (contDiffOn_star hh)
  refine tendstoSmoothLocally_piLp hU fun i => ?_
  have t1 := tendstoSmoothLocally_bilinear (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)) hAd
    (tendstoSmoothLocally_continuousLinearMap (piLpProj (InfinitesimalGaugeAlgebra r s) i) hB)
  have t2 := tendstoSmoothLocally_continuousLinearMap (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))) he
  have t3 := tendstoSmoothLocally_bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s)) hdh' t2
  have hmul := tendstoSmoothLocally_bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) t3 hst
  have t5 := tendstoSmoothLocally_sub t1 (tendstoSmoothLocally_continuousLinearMap InfinitesimalGaugeAlgebra.ofGaugeAlgebra hmul)
  exact tendstoSmoothLocally_congr t5 (fun n x => rfl) (fun x => rfl)

theorem convergesAfterGauge_gaugeTransform [Fact CurvatureGaugeCovariant] (hP : P.IsQuaternionicUnitary) (hG : ConvergesAfterGauge P (l : Filter ι) D g D')
    (h : RealFourSpace → GaugeAmbientAlgebra r s) (hh : IsSmoothUnitaryOn h D'.domain) :
    ConvergesAfterGauge P (l : Filter ι) D (fun n x => h x * g n x) (D'.applyGaugeTransform P h) := by
  refine ⟨hG.frame_isSmoothOn, hG.eventuallySmoothLocally, ?_, hG.tendsto_frame, ?_, ?_⟩
  · intro x hx
    obtain ⟨ρ, hρ, hsub, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
    exact ⟨ρ, hρ, hev.mono fun n hn => isSmoothUnitaryOn_mul (isSmoothUnitaryOn_mono hh hsub) hn.2⟩
  · have hA' := tendstoSmoothLocally_gaugeTransform (h := h) hG.frame_isSmoothOn.isOpen hh.contDiffOn hG.tendsto_frame hG.tendsto_potential
    refine tendstoSmoothLocally_of_eventuallyEq_locally hA' fun x hx => ?_
    obtain ⟨ρ, hρ, hsub, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
    refine ⟨ρ, hρ, hev.mono fun n hn => ?_⟩
    obtain ⟨-, -, -, h4, -⟩ := (Fact.out : CurvatureGaugeCovariant) r s (D n).frame (ball x ρ) (D n).potential (g n)
      hn.1.frame_isSmoothOn hn.1.potential_contDiffOn hn.2
    exact fun y hy => (h4 h (isSmoothUnitaryOn_mono hh hsub) hy).symm
  · have := tendstoSmoothLocally_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V))
      (tendstoSmoothLocally_const (l := l) hG.frame_isSmoothOn.isOpen (hP.contDiff_groupAction.comp_contDiffOn hh.contDiffOn)) hG.tendsto_spinor
    refine tendstoSmoothLocally_congr this (fun n x => ?_) (fun x => rfl)
    show P.groupAction (h x) (P.groupAction (g n x) ((D n).spinor x)) = P.groupAction (h x * g n x) ((D n).spinor x)
    rw [hP.groupAction_mul]; rfl

theorem tendstoSmoothLocally_fieldStrength_gaugeTransform [Fact EquationsPassToSmoothLimit] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (hG : ConvergesAfterGauge P (l : Filter ι) D g D') :
    TendstoSmoothLocally (l : Filter ι) D'.domain (fun n x => fieldStrength (D n).frame ((D n).applyGaugeTransform P (g n)).potential x) (fieldStrength D'.frame D'.potential) := by
  have hL := (Fact.out : EquationsPassToSmoothLimit) r s V P τ hP ι l (fun n => (D n).applyGaugeTransform P (g n)) D' hG.frame_isSmoothOn hG.tendsto_frame hG.tendsto_potential hG.tendsto_spinor
  exact tendstoSmoothLocally_piLp hG.frame_isSmoothOn.isOpen fun i => tendstoSmoothLocally_piLp hG.frame_isSmoothOn.isOpen fun j => hL.1 i j

theorem tendstoSmoothLocally_factorNormSq_selfDualFieldStrength [Fact EquationsPassToSmoothLimit] [Fact CurvatureGaugeCovariant] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hG : ConvergesAfterGauge P (l : Filter ι) D g D') (f : GaugeFactor r s) :
    TendstoSmoothLocally (l : Filter ι) D'.domain (fun n x => factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential x))
      (fun x => factorNormSq f (selfDualFieldStrength D'.frame D'.potential x)) := by
  have h1 := tendstoSmoothLocally_factorNormSq f (tendstoSmoothLocally_continuousLinearMap (selfDualComponents (InfinitesimalGaugeAlgebra r s)) (tendstoSmoothLocally_fieldStrength_gaugeTransform τ hP hG))
  refine tendstoSmoothLocally_of_eventuallyEq_locally h1 fun x hx => ?_
  obtain ⟨ρ, hρ, -, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
  refine ⟨ρ, hρ, hev.mono fun n hn y hy => ?_⟩
  exact (factorNormSq_adjointAction f (hn.2.mem_unitary y hy) _ _ (selfDualPart_adjointAction _ _ _ ((fieldStrength_gaugeTransform_eq_adjointAction hn.1 hn.2).1 y hy))).symm

theorem tendstoSmoothLocally_factorNormSq_antiSelfDualFieldStrength [Fact EquationsPassToSmoothLimit] [Fact CurvatureGaugeCovariant] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hG : ConvergesAfterGauge P (l : Filter ι) D g D') (f : GaugeFactor r s) :
    TendstoSmoothLocally (l : Filter ι) D'.domain (fun n x => factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential x))
      (fun x => factorNormSq f (antiSelfDualFieldStrength D'.frame D'.potential x)) := by
  have h1 := tendstoSmoothLocally_factorNormSq f (tendstoSmoothLocally_continuousLinearMap (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)) (tendstoSmoothLocally_fieldStrength_gaugeTransform τ hP hG))
  refine tendstoSmoothLocally_of_eventuallyEq_locally h1 fun x hx => ?_
  obtain ⟨ρ, hρ, -, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
  refine ⟨ρ, hρ, hev.mono fun n hn y hy => ?_⟩
  exact (factorNormSq_adjointAction f (hn.2.mem_unitary y hy) _ _ (antiSelfDualPart_adjointAction _ _ _ ((fieldStrength_gaugeTransform_eq_adjointAction hn.1 hn.2).1 y hy))).symm

theorem tendstoSmoothLocally_iteratedCovariantDerivNormSq_one [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] [Fact CurvatureGaugeCovariant] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hG : ConvergesAfterGauge P (l : Filter ι) D g D') :
    TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => iteratedCovariantDerivNormSq (D n).frame (P.gaugeConnection (D n).potential) 1 (D n).spinor)
      (iteratedCovariantDerivNormSq D'.frame (P.gaugeConnection D'.potential) 1 D'.spinor) := by
  have hL := (Fact.out : EquationsPassToSmoothLimit) r s V P τ hP ι l (fun n => (D n).applyGaugeTransform P (g n)) D' hG.frame_isSmoothOn hG.tendsto_frame hG.tendsto_potential hG.tendsto_spinor
  have hU := hG.frame_isSmoothOn.isOpen
  have h1 := tendstoSmoothLocally_sub (hL.2.2.2.2.1 0) (tendstoSmoothLocally_sum Finset.univ hU fun i _ => tendstoSmoothLocally_sum Finset.univ hU fun j _ =>
    tendstoSmoothLocally_norm_sq (hL.1 i j))
  have h2 := tendstoSmoothLocally_congr h1 (fun n x => (iteratedCovariantDerivNormSq_one_eq_jetNormSq_sub P ((D n).applyGaugeTransform P (g n)) x).symm)
    (fun x => (iteratedCovariantDerivNormSq_one_eq_jetNormSq_sub P D' x).symm)
  refine tendstoSmoothLocally_of_eventuallyEq_locally h2 fun x hx => ?_
  obtain ⟨ρ, hρ, -, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
  refine ⟨ρ, hρ, hev.mono fun n hn y hy => ?_⟩
  have e1 := (gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn.1 hn.2 y hy).2.1 0
  have e2 := fieldStrength_gaugeTransform_eq_adjointAction (P := P) hn.1 hn.2
  show iteratedCovariantDerivNormSq (D n).frame (P.gaugeConnection (D n).potential) 1 (D n).spinor y =
    iteratedCovariantDerivNormSq ((D n).applyGaugeTransform P (g n)).frame (P.gaugeConnection ((D n).applyGaugeTransform P (g n)).potential) 1 ((D n).applyGaugeTransform P (g n)).spinor y
  rw [iteratedCovariantDerivNormSq_one_eq_jetNormSq_sub, iteratedCovariantDerivNormSq_one_eq_jetNormSq_sub, e1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [e2.1 y hy i j, e2.2 y hy]

theorem tendsto_norm_spinor_residuals_of_convergesAfterGauge [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] [Fact CurvatureGaugeCovariant] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hG : ConvergesAfterGauge P (l : Filter ι) D g D') : ∀ x ∈ D'.domain,
    Tendsto (fun n => ‖(D n).spinor x‖) l (𝓝 ‖D'.spinor x‖) ∧
    (∀ a, Tendsto (fun n => ‖(D n).curvatureResidual P τ a x‖) l (𝓝 ‖D'.curvatureResidual P τ a x‖)) ∧
    Tendsto (fun n => ‖P.chiralOperator (D n).frame (D n).potential (D n).spinor x‖) l (𝓝 ‖P.chiralOperator D'.frame D'.potential D'.spinor x‖) ∧
    Tendsto (fun n => ‖(D n).chiralSecondOrderResidual P x‖) l (𝓝 ‖D'.chiralSecondOrderResidual P x‖) ∧
    ∀ d t, (∀ᶠ n in (l : Filter ι), (D n).BackgroundJetBound P τ d x t) → D'.BackgroundJetBound P τ d x t := by
  intro x hx
  have hL := (Fact.out : EquationsPassToSmoothLimit) r s V P τ hP ι l (fun n => (D n).applyGaugeTransform P (g n)) D' hG.frame_isSmoothOn hG.tendsto_frame hG.tendsto_potential hG.tendsto_spinor
  obtain ⟨ρ, hρ, -, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
  have hxb : x ∈ ball x ρ := mem_ball_self hρ
  have nt : ∀ {W : Type} [NormedAddCommGroup W] {f : ι → W} {w : W},
      Tendsto f (l : Filter ι) (𝓝 w) → Tendsto (fun n => ‖f n‖) (l : Filter ι) (𝓝 ‖w‖) :=
    fun h => (continuous_norm.tendsto _).comp h
  refine ⟨?_, fun a => ?_, ?_, ?_, fun d t hb => ?_⟩
  · refine (nt (tendsto_of_tendstoSmoothLocally hG.tendsto_spinor x hx)).congr' (hev.mono fun n hn => ?_)
    exact (gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn.1 hn.2 x hxb).2.2.1
  · refine (nt (tendsto_of_tendstoSmoothLocally (hL.2.1 a) x hx)).congr' (hev.mono fun n hn => ?_)
    show ‖((D n).applyGaugeTransform P (g n)).curvatureResidual P τ a x‖ = ‖(D n).curvatureResidual P τ a x‖
    rw [(gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn.1 hn.2 x hxb).2.2.2.1 a, (fieldStrength_gaugeTransform_eq_adjointAction (P := P) hn.1 hn.2).2 x hxb]
  · refine (nt (tendsto_of_tendstoSmoothLocally hL.2.2.1 x hx)).congr' (hev.mono fun n hn => ?_)
    show ‖P.chiralOperator (D n).frame ((D n).applyGaugeTransform P (g n)).potential ((D n).applyGaugeTransform P (g n)).spinor x‖ = _
    rw [(gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn.1 hn.2 x hxb).2.2.2.2.1, norm_groupAction_of_mem_unitary hP (hn.2.mem_unitary x hxb)]
  · refine (nt (tendsto_of_tendstoSmoothLocally hL.2.2.2.1 x hx)).congr' (hev.mono fun n hn => ?_)
    show ‖((D n).applyGaugeTransform P (g n)).chiralSecondOrderResidual P x‖ = _
    rw [(gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn.1 hn.2 x hxb).2.2.2.2.2, norm_groupAction_of_mem_unitary hP (hn.2.mem_unitary x hxb)]
  · exact hL.2.2.2.2.2.2.2 x hx d t ((hb.and hev).mono fun n hn =>
      ((gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn.2.1 hn.2.2 x hxb).1 d t).2 hn.1)

end GaugeInvariantConvergence
end MonopoleEquations
